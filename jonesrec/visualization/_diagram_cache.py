"""Durable diagram results, independent of rendering and optimizer versions."""
from jonesrec._cache import ArtifactCache, digest


def enhancement_binding(spec):
    return {'schema':'enhanced-diagram-v1','source_sha256':digest(spec)}


def family_binding(name):
    return {'schema':'named-diagram-family-v1','knot':name}


def named_binding(knot, side, power):
    if (knot._descriptor['type']!='name' or knot._receipt is not None or knot._supplied):
        return None
    return {'schema':'named-enhanced-diagram-v1','knot':knot.name,'side':side,'power':power}


def record(diagram):
    return {'spec':diagram.spec,'enhancement':diagram.enhancement_details}


def restore(value, *, title, database):
    from jonesrec.connectivity import ConnectivityDiagram
    diagram=ConnectivityDiagram(value['spec'],title=title,database=database)
    diagram._enhancement=value['enhancement']
    return diagram
