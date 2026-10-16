# Official latest stable SageMath (10.10 at preparation time).
FROM sagemath/sagemath@sha256:4562582e9da21605ce1507932effb548d44888ed9e35ec768616049e6776391d
COPY ore_algebra.tar.gz /tmp/ore_algebra.tar.gz
COPY install_exact_ore.py /tmp/install_exact_ore.py
RUN mkdir -p /home/sage/ore_algebra && tar -xzf /tmp/ore_algebra.tar.gz --strip-components=1 -C /home/sage/ore_algebra && sage -python /tmp/install_exact_ore.py && sage -pip install /tmp/ore-wheels/*.whl 'snappy==3.3.2' psutil
COPY validate_environment.py /opt/jonesrec/
ENV OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONUNBUFFERED=1
RUN sage -python /opt/jonesrec/validate_environment.py
ENTRYPOINT ["sage"]
CMD ["-python", "/opt/jonesrec/validate_environment.py"]
