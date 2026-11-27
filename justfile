set dotenv-load

build:
    python3 scripts/build.py

check:
    python3 scripts/check.py

corrections:
    python3 scripts/build.py corrections

check-lean:
    python3 checks/lean/check_axioms.py

check-sage:
    for script in checks/sage/*.py; do sage -python "$script" || exit; done

fmt:
    typstyle --line-width 80 --indent-width 2 --wrap-text=fill --inplace content
