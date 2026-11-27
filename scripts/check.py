"""Build the PDFs and check the sources, PDF navigation and editor links."""
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    checks = [
        [sys.executable, "scripts/build.py"],
        [sys.executable, "-m", "unittest", "discover", "-s", "checks/tests"],
        [sys.executable, "checks/lean/check_axioms.py", "--manifest-only"],
        ["typstyle", "--line-width", "80", "--indent-width", "2",
         "--wrap-text=fill", "--check", "content"],
        [sys.executable, "scripts/check_pages.py"],
        [sys.executable, "scripts/check_lsp.py"],
    ]
    for cmd in checks:
        subprocess.run(cmd, cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
