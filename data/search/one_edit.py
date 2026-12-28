"""Compile and run one_edit.cpp in a temporary directory."""
from pathlib import Path
from runpy import run_path
import subprocess
import tempfile

folder = Path(__file__).resolve().parent
base = run_path(str(folder.parent / "stripe81.py"))["base"]
coordinates = "".join(f"{x} {y}\n" for y, xx in base.items() for x in xx)
with tempfile.TemporaryDirectory() as tmp:
    exe = str(Path(tmp) / "test")
    subprocess.run(["c++", "-O3", "-std=c++17", str(folder/"one_edit.cpp"), "-o", exe],
                   check=True)
    subprocess.run([exe], input=coordinates, text=True, check=True)
