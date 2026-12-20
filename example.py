"""Reproduce the first example with binomial coefficients."""
from math import comb

candidates = list(range(25))
for column, count in zip([7, 3, 4, 15, 20], [12, 8, 4, 2, 1]):
    answer = bool(comb(18, column) % 5)
    candidates = [n for n in candidates if bool(comb(n, column) % 5) == answer]
    assert len(candidates) == count
    print(column, "yes" if answer else "no", candidates)
assert candidates == [18]
