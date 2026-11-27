"""Count isomorphism classes of binary relations, including loops (II, § 10)."""
from itertools import permutations, product
from math import factorial

from sage.all import Integer


def pair_orbits(permutation):
    unseen = set(product(range(len(permutation)), repeat=2))
    count = 0
    while unseen:
        x, y = next(iter(unseen))
        while (x, y) in unseen:
            unseen.remove((x, y))
            x, y = permutation[x], permutation[y]
        count += 1
    return count


def relational_types(n):
    # Each fixed binary relation independently includes or excludes each
    # orbit of ordered pairs induced by the permutation.
    fixed = sum(Integer(2) ** pair_orbits(p) for p in permutations(range(n)))
    quotient, remainder = divmod(fixed, factorial(n))
    assert remainder == 0
    return quotient


if __name__ == "__main__":
    observed = [relational_types(n) for n in range(6)]
    assert observed == [1, 2, 10, 104, 3044, 291968]
    for n, count in enumerate(observed[2:], 2):
        assert 2 ** (n * n) < count * factorial(n)
        assert count < 2 ** (n * n)
    print("Binary relations up to relabelling for n = 0,…,5:", observed)
