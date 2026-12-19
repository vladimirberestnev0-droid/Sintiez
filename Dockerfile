FROM python:3.11-slim
WORKDIR /app
COPY . /app
RUN pip install --no-cache-dir numpy scipy sympy jax jaxlib numba cma zarr matplotlib gwosc
CMD ["python", "sintiez.py", "status"]
