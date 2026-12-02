"""Built-in receipt paths relative to the repository root shared by the notebook API and legacy workers.

Keep this catalog independent of the internal computation packages: only
``jonesrec`` is installed in the notebook's Python environment.
"""
DEFAULTS = {
    '3_1': 'aj/data/stored_A_longitude_3_1_acf512d4a69afd97.json',
    '4_1': 'aj/data/stored_A_longitude_4_1_679c9022e7bb02f0.json',
    '5_1': 'aj/data/stored_A_longitude_5_1_f17b1b1b213c14f6.json',
    '5_2': 'aj/data/stored_A_longitude_5_2_a01902832dd50585.json',
    '6_1': 'aj/data/stored_A_longitude_6_1_4957483b963b61ae.json',
    '6_3': 'twobridge/data/certificates/6_3_A.json',
}
