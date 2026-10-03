"""Audit saved 8_11 minimality evidence without claiming its verification.

This source inventory explicitly distinguishes target orders from the lower
orders used by the cofactor route. It never promotes mincert status strings,
self_check flags, omitted orders, or sample witnesses to a global cover.
"""
import argparse
import hashlib
import json
from pathlib import Path


def inventory(raw_path, certificate_path):
    raw_path, certificate_path = Path(raw_path), Path(certificate_path)
    cert = json.loads(certificate_path.read_text())
    if cert.get('format') != 'mincert/1' or cert.get('knot') != '8_11':
        raise ValueError('expected saved 8_11 mincert/1 evidence')
    order = cert['order']
    if type(order) is not int or order <= 0:
        raise ValueError('positive raw operator order required')
    rows = []
    for key, record in sorted(cert['orders'].items(), key=lambda row: int(row[0])):
        target_order = int(key)
        if not 0 <= target_order < order:
            raise ValueError('saved order is outside the smaller-order range')
        source = record.get('operator', 'Ahat')
        source_order = record.get('k', target_order)
        classes = record.get('classes', [])
        rows.append(dict(target_order=target_order, route=record['route'],
                         source_operator=source, source_factor_order=source_order,
                         order_drop=target_order-source_order,
                         stored_classes=len(classes),
                         stored_class_degrees=[c['d'] for c in classes],
                         verification='not_run_by_inventory'))
    supplied = {row['target_order'] for row in rows}
    return dict(format='factor-evidence-inventory/1', knot='8_11',
                raw_operator_path=str(raw_path.resolve()),
                raw_operator_sha256=hashlib.sha256(raw_path.read_bytes()).hexdigest(),
                saved_certificate_path=str(certificate_path.resolve()),
                saved_certificate_sha256=hashlib.sha256(certificate_path.read_bytes()).hexdigest(),
                raw_order=order, specialization_q=cert['g'], rows=rows,
                orders_without_explicit_records=sorted(set(range(order))-supplied),
                epsilon_admissible_orders=cert['eps']['admissible_orders'],
                minimality='not_certified',
                obligations=['bind stored Ahat to unchanged raw operator',
                    'prove specialization preserves hypothetical minimal-factor order',
                    'bind epsilon restrictions and omitted-order exclusions',
                    'prove each cofactor order-drop bridge (source order differs from target order)',
                    'bind exact edge factors, orbit windows and all class degrees to source operator',
                    'kernel-check entire-class witnesses against actual orbit matrices',
                    'prove actual nonzero residual germ, including prefix repairs',
                    'instantiate conditional pointwise minimality under explicit PF=0'])


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--raw', default='out/qholo/8_11_ahat.json')
    ap.add_argument('--certificate', default='out/mincert/8_11_g2_system.json')
    ap.add_argument('--output', required=True)
    args = ap.parse_args()
    result = inventory(args.raw, args.certificate)
    Path(args.output).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ('raw_order','specialization_q',
        'orders_without_explicit_records','minimality')}))
