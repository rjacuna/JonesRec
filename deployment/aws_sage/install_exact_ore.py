"""Package unmodified upstream Python modules, without optional analytic Cython extensions."""
import os
from setuptools import setup,find_packages
os.chdir('/home/sage/ore_algebra')
setup(name='ore_algebra',version='0.5',packages=find_packages('src'),package_dir={'':'src'},
      script_args=['bdist_wheel','--dist-dir','/tmp/ore-wheels'])
