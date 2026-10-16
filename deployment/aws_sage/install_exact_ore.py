"""Package unmodified upstream Python modules, without optional analytic Cython extensions."""
import os,sys
from setuptools import setup,find_packages
source=sys.argv[1] if len(sys.argv)>1 else '/home/sage/ore_algebra'
wheel_dir=os.path.abspath(sys.argv[2]) if len(sys.argv)>2 else '/tmp/ore-wheels'
os.chdir(source)
setup(name='ore_algebra',version='0.5',packages=find_packages('src'),package_dir={'':'src'},
      script_args=['bdist_wheel','--dist-dir',wheel_dir])
