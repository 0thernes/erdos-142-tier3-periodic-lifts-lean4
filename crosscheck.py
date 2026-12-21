"""Compare the SEVEN enumerations and test the two-strip geometry."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parent


def require(test, message):
    if not test:
        raise ValueError(message)


def compare(first, second):
    require(first.keys() == second.keys(), "different label or vertex")
    for key, value in first.items():
        require(value == second[key], "different vertex cost")


def controls(first, second):
    label, u, v = key = min(second)
    for move, message in [(False, "different vertex cost"), (True, "different label or vertex")]:
        altered = second.copy()
        if move:
            altered[label, u + 100, v] = altered.pop(key)
        else:
            altered[key] += 1
        require(len(altered) == len(first), "mutation changed count")
        try:
            compare(first, altered)
        except ValueError as err:
            if str(err) != message:
                raise
        else:
            raise ValueError("undetected equal-size mutation")


def projected(t):
    """Length of [0,t) after projection to the circle."""
    return min(F(1), max(F(0), t))


def strip_checks():
    tested = 0
    for m in range(1, 17):
        q = 8 * m
        bands = set(range(m)) | set(range(2 * m, 4 * m))
        for x in range(q):
            horizontal = {(x + i * i * m) % q for i in range(5)}
            require(not horizontal <= bands, "translated orbit inside bands")
        pairs = set()
        for a in range(q + 1):
            for b in range(q + 1):
                area = F(m * a + 2 * m * b, q * q)
                if area == F(1, 16):
                    pairs.add((a, b))
                require(area <= F(3, 8), "upper area")
                require((area == F(3, 8)) == (a == b == q), "maximizer")
                tested += 1
        require(pairs == {(2 * e, 2 * m - e) for e in range(2 * m + 1)}, "area family")
        for d in range(-1, m + 2):
            require(((4 * d, 2 * m - 2 * d) in pairs) == (0 <= d <= m), "height domain")
    area_one = projected(4) / 8 + projected(F(1, 4) - 2) / 4
    require(area_one == F(1, 8) and area_one != F(1, 16), "delta=1 counterexample")
    print(f"Two-strip cross-check passed for {tested} height pairs and 16 grids.")


def main():
    first, second = {}, {}
    run_path(str(ROOT / "verify.py"))["verify_all"](records=first)
    run_path(str(ROOT / "verify_independent.py"))["blind_verify"](records=second)
    require(len({k[0] for k in first}) == 626 and len(first) == 2144, "unexpected counts")
    compare(first, second)
    controls(first, second)
    print("All 2,144 label-vertex pairs and exact costs agree across 626 polygons.")
    print("Two equal-size mutations detected.")
    strip_checks()


if __name__ == "__main__":
    main()
