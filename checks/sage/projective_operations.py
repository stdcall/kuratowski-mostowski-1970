"""Coordinate permutation, identification and projection in chapter X, § 5."""
from itertools import permutations, product


def project(relation, count):
    return {point[:count] for point in relation}


def identify(relation, first, second):
    """Restrict to equal coordinates and delete the second coordinate."""
    return {point[:second] + point[second + 1:] for point in relation
            if point[first] == point[second]}


def permute(relation, permutation):
    # Membership in the printed X_π is tested at (x_{π(1)}, …, x_{π(q)}).
    inverse = tuple(permutation.index(i) for i in range(len(permutation)))
    return {tuple(point[i] for i in inverse) for point in relation}


def check(arity):
    points = list(product((0, 1), repeat=arity))
    cases = 0
    for mask in range(1 << len(points)):
        relation = {point for index, point in enumerate(points) if mask & (1 << index)}
        for count in range(1, arity):
            projected = project(relation, count)
            for permutation in permutations(range(count)):
                extended = permutation + tuple(range(count, arity))
                assert permute(projected, permutation) == project(permute(relation, extended), count)
                cases += 1
            for second in range(1, count):
                for first in range(second):
                    assert identify(projected, first, second) == project(
                        identify(relation, first, second), count - 1)
                    cases += 1
    return cases


if __name__ == "__main__":
    total = sum(check(arity) for arity in range(2, 5))
    print(f"{total} identities for all binary-valued relations of arity 2–4")
