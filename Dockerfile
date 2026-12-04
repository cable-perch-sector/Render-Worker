FROM python:3.11-slim-bookworm

ENV PYTHONDONTWRITEBYTECODE=1 \
    PYTHONUNBUFFERED=1 \
    MALLOC_ARENA_MAX=2 \
    PLAYWRIGHT_BROWSERS_PATH=/ms-playwright

WORKDIR /app
COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt \
    && playwright install --with-deps chromium \
    && rm -rf /var/lib/apt/lists/*

COPY worker_app.py .

EXPOSE 10000
CMD ["sh", "-c", "uvicorn worker_app:app --host 0.0.0.0 --port ${PORT:-10000} --workers 1 --timeout-keep-alive 5"]
