#!/usr/bin/env python3
"""Bounded audit evidence; standard library only, not a uniform proof.

Run: python3 agents/generation/results/analytic_spread_odd_cycles/check_independent_audit.py
The small-case Jacobians, weights, and integer determinants are implemented
independently of check_tropical_construction.py. That module is imported only
in documented_structural_checks() to repeat the reported finite graph sweep.
"""

from collections import defaultdict
from math import isqrt
import sys

sys.dont_write_bytecode = True


def determinant(a):
    """Fraction-free integer elimination, with exact-division assertions."""
    a = [row[:] for row in a]
    size, previous, sign = len(a), 1, 1
    for k in range(size - 1):
        pivot = next((r for r in range(k, size) if a[r][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        value = a[k][k]
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                numerator = value * a[i][j] - a[i][k] * a[k][j]
                assert numerator % previous == 0
                a[i][j] = numerator // previous
            a[i][k] = 0
        previous = value
    return sign * a[-1][-1]


def weights(n, m):
    if n > m:
        return [list(row) for row in zip(*weights(m, n))]
    q = (m - n) // 2
    d = []
    for i in range(n):
        row = [n * int((i + j) % n == 0) - 1 for j in range(n - 1)]
        row += [value for _ in range(q)
                for value in (1 - n * int(i == 1), n * int(i == 2) - 1)]
        row += [n * int(i == 1) - 1 + q * n * (int(i == 1) - int(i == 2))]
        d.append(row)
    assert all(sum(row) == 0 and all(row) for row in d)
    assert all(sum(d[i][j] for i in range(n)) == 0 for j in range(m))
    w = [[sum(d[a][b] for a in range(i) for b in range(j))
          for j in range(m)] for i in range(n)]
    for i in range(n):
        for j in range(m):
            assert (w[i][j] + w[(i + 1) % n][(j + 1) % m]
                    - w[i][(j + 1) % m] - w[(i + 1) % n][j]) == d[i][j]
    return w


def derivative_rows(n, m):
    """Differentiate the two degree-two monomials, retaining variable IDs."""
    rows = []
    for i in range(n):
        for j in range(m):
            a, b = i * m + j, ((i + 1) % n) * m + (j + 1) % m
            c, d = i * m + (j + 1) % m, ((i + 1) % n) * m + j
            assert len({a, b, c, d}) == 4
            rows.append([(u, v, s) for s, pair in ((1, (a, b)), (-1, (c, d)))
                         for u, v in (pair, pair[::-1])])
    return rows


def small_case(n, m):
    w = [v for row in weights(n, m) for v in row]
    # A common shift changes no mixed differences and makes x=2^w integral.
    shift = -min(w)
    w = [v + shift for v in w]
    rows, size = derivative_rows(n, m), n * m
    a, initial = [[0] * size for _ in rows], [[0] * size for _ in rows]
    minimum_b = []
    for r, entries in enumerate(rows):
        minimum_b.append(min(w[col] + w[var] for col, var, _ in entries))
        for col, var, sign in entries:
            a[r][col] += sign * 2 ** w[var]
            if w[col] + w[var] == minimum_b[-1]:
                initial[r][col] += sign
        assert sum(bool(v) for v in initial[r]) == 2
    leading = determinant(initial)
    actual = determinant(a)
    assert abs(leading) == 2 and actual != 0
    print(f"({n},{m}): det(initial)={leading}; det A(2^w)={actual}; shift={shift}")
    if (n, m) == (3, 3):
        # Exhaust ALL nonzero Leibniz products of the actual 9-by-9 Jacobian.
        terms, polynomial = [], defaultdict(int)

        def visit(r, columns, exponents, coefficient):
            if r == size:
                sign = (-1) ** sum(columns[i] > columns[j]
                                   for i in range(size) for j in range(i + 1, size))
                coefficient *= sign
                monomial = tuple(exponents)
                terms.append((sum(e * v for e, v in zip(exponents, w)),
                              monomial, coefficient))
                polynomial[monomial] += coefficient
                return
            for col, var, sign in rows[r]:
                if col not in columns:
                    exponents[var] += 1
                    visit(r + 1, columns + [col], exponents, coefficient * sign)
                    exponents[var] -= 1

        visit(0, [], [0] * size, 1)
        lowest = min(term[0] for term in terms)
        low = [term for term in terms if term[0] == lowest]
        assert lowest == sum(minimum_b) - sum(w)
        assert len(low) == 2 and len({term[1] for term in low}) == 1
        assert sum(term[2] for term in low) == leading
        assert sum(coef * 2 ** sum(e * v for e, v in zip(mon, w))
                   for mon, coef in polynomial.items()) == actual
        print(f"(3,3) exhaustive: {len(terms)} permutations; "
              f"{sum(c != 0 for c in polynomial.values())} surviving monomials; "
              f"lowest weight={lowest}; 2 lowest permutations; "
              f"one lowest monomial={low[0][1]}; coefficient={leading}")


def documented_structural_checks():
    import check_tropical_construction as supplied
    prime = 1_000_003
    assert all(prime % p for p in range(2, isqrt(prime) + 1))
    checked = 0
    for n in range(3, 52, 2):
        for m in range(n, 52, 2):
            choice = supplied.choice_matrix(n, m)
            d = supplied.difference_matrix(n, m)
            w = supplied.integrated_weights(d)
            assert all(sum(row) == 0 and all(row) for row in d)
            assert all(sum(d[i][j] for i in range(n)) == 0 for j in range(m))
            assert all((d[i][j] > 0) == bool(choice[i][j])
                       and supplied.toroidal_difference(w, i, j) == d[i][j]
                       for i in range(n) for j in range(m))
            edges = supplied.selected_edges(choice)
            assert len(edges) == n * m
            assert len({tuple(sorted(edge)) for edge in edges}) == n * m
            assert supplied.graph_data(n, m, edges) == (1, False, m)
            checked += 1
    print(f"supplied construction: {checked} structural pairs through 51; "
          "no large incidence determinants; default modulus verified prime")


if __name__ == "__main__":
    assert determinant([[0, 1], [1, 0]]) == -1
    assert determinant([[1, 2], [2, 4]]) == 0
    for n in (3, 5, 7):
        for m in (3, 5, 7):
            small_case(n, m)
    documented_structural_checks()
