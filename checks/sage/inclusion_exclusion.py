"""Chapter I, §4, exercise 2. Compare increasing and ordered indices."""
from itertools import combinations, permutations, product
from sage.all import ZZ


def intersections(family, subsets):
    return sum(ZZ(len(set.intersection(*(family[i] for i in choice))))
               for choice in subsets)


def alternating_sum(family, index_sets, weight=-1):
    return sum(weight**(k - 1) * intersections(family, index_sets(range(len(family)), k))
               for k in range(1, len(family) + 1))


base = set(range(3))
subsets = [set(s) for n in range(4) for s in combinations(base, n)]
for size in range(1, 5):
    for family in product(subsets, repeat=size):
        assert alternating_sum(family, combinations) == len(set.union(*family))
        odd = {x for x in base if sum(x in member for member in family) % 2}
        assert alternating_sum(family, combinations, weight=-2) == len(odd)

witness = ({0}, {0})
assert len(set.union(*witness)) == 1
assert alternating_sum(witness, permutations) == 0
assert alternating_sum(witness, permutations, weight=-2) == -2
print("Union and symmetric difference checked for 4680 finite families.")
