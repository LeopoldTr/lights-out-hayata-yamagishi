"""Scan of the Hayata-Yamagishi conjectures (Involve 12:4, 2019, section 4) for n <= N.

This is plain computation, not a proof: it is how the counterexamples were found, and it is the
source of every numerical bound quoted in the README. Usage: python3 scripts/scan.py [N]

A cell lit alone is solvable if and only if every kernel vector of the toggle matrix vanishes on
it (the matrix is symmetric, so its image is the orthogonal of its kernel). So A1(n) is the number
of cells outside the union of the supports of a kernel basis.
"""
import sys
from generate_data import rows, elimination, solvable_cells

def solvable_set(n):
    """(nullity, set of cells (i, j), numbered from 1, that are solvable when lit alone)."""
    _, kernel = elimination(n)
    union = [0] * (n + 2)
    for v in kernel:
        for a, r in enumerate(rows(n, v)): union[a] |= r
    cells = {(i, j) for i in range(1, n + 1) for j in range(1, n + 1) if not union[i] >> j & 1}
    return len(kernel), cells

def is_two_pow_pm_one(m):
    return any(m in (2 ** l + 1, 2 ** l - 1) for l in range(2, m.bit_length() + 1))

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    for n in range(1, 25):   # the two methods agree
        assert solvable_set(n)[1] == set(solvable_cells(n)), n
    table1 = {1: 1, 2: 4, 3: 9, 4: 0, 5: 5, 9: 1, 16: 0, 19: 1, 30: 0, 84: 128, 126: 0, 154: 240}
    null, cells = {}, {}
    for n in range(1, N + 1): null[n], cells[n] = solvable_set(n)
    A1 = {n: len(cells[n]) for n in cells}
    for n, a in table1.items():
        if n <= N: assert A1[n] == a, (n, A1[n], a)
    print("A1(n), n = 1..20:", [A1[n] for n in range(1, min(N, 20) + 1)])
    for n in (170, 204, 340):
        if n <= N: print(f"n = {n}: A1 = {A1[n]}, kernel dimension = {null[n]}")
    zero_divisors = lambda n: [d for d in range(2, n + 2) if (n + 1) % d == 0 and A1[d - 1] == 0]
    c41 = [n for n in range(1, N + 1) if A1[n] == 0 and not is_two_pow_pm_one(n + 1)]
    print(f"4.1 fails for n <= {N} at:", c41)
    c42 = [n for n in range(2, (N - 1) // 2 + 1) if (A1[n] <= 1) != (A1[2 * n + 1] <= 1)]
    print(f"4.2 fails for n <= {(N - 1) // 2} at:", c42)
    c44 = []
    for n in range(3, N + 1, 2):
        d = n + 1
        while d % 2 == 0: d //= 2
        if (A1[n] == 1) != (d > 1 and A1[d - 1] == 0): c44.append(n)
    print(f"4.4 fails for n <= {N} at:", c44)
    eq46 = {n: (null[n] > 0) == bool(zero_divisors(n)) for n in range(2, N + 1, 2)}
    print(f"4.6: the equivalence fails for even n <= {N} at:", [n for n in eq46 if not eq46[n]])
    c47 = []
    for n in range(2, N + 1, 2):
        if null[n] > 0 and eq46[n]:
            ds = zero_divisors(n)
            predicted = {(i, j) for i in range(1, n + 1) for j in range(1, n + 1)
                         if all(i % d == 0 or j % d == 0 for d in ds)}
            if predicted != cells[n]: c47.append(n)
    print(f"4.7: even n <= {N}, toggle matrix not bijective, equivalence of 4.6 true, conclusion false:", c47)
