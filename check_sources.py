import hashlib,json
from pathlib import Path
root=Path(__file__).resolve().parent
hashes=json.loads((root/"source_hashes.json").read_text(encoding="utf-8"))
for path,expected in hashes.items():
    if hashlib.sha256((root/path).read_bytes()).hexdigest()!=expected:
        raise SystemExit("SOURCE HASH MISMATCH: "+path)
print("Source and compressed certificate hashes match.")
