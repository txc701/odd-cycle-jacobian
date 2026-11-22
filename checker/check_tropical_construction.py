#!/usr/bin/env python3
"""Exact checks for the uniform tropical construction in blueprint.md.

This is a finite sanity check, not a proof of the quantified graph lemma.
It uses only integer arithmetic and a prime-field determinant computation.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict, deque


def choice_matrix(n: int, m: int) -> list[list[int]]:
    if n > m or n % 2 == 0 or m % 2 == 0 or n < 3:
        raise ValueError("require odd 3 <= n <= m")
    q = (m - n) // 2
    choice = [[0] * m for _ in range(n)]
    for j in range(n - 1):
        choice[(-j) % n][j] = 1
    for r in range(q):
        a_col = n - 1 + 2 * r
        b_col = n + 2 * r
        for i in range(n):
            choice[i][a_col] = int(i != 1)
        choice[2][b_col] = 1
    choice[1][m - 1] = 1
    return choice


def difference_matrix(n: int, m: int) -> list[list[int]]:
    q = (m - n) // 2
    diff = [[0] * m for _ in range(n)]
    for j in range(n - 1):
        for i in range(n):
            diff[i][j] = n - 1 if (i + j) % n == 0 else -1
    for r in range(q):
        a_col = n - 1 + 2 * r
        b_col = n + 2 * r
        for i in range(n):
            diff[i][a_col] = -(n - 1) if i == 1 else 1
            diff[i][b_col] = n - 1 if i == 2 else -1
    for i in range(n):
        if i == 1:
            diff[i][m - 1] = n - 1 + q * n
        elif i == 2:
            diff[i][m - 1] = -1 - q * n
        else:
            diff[i][m - 1] = -1
    return diff


def integrated_weights(diff: list[list[int]]) -> list[list[int]]:
    n, m = len(diff), len(diff[0])
    weights = [[0] * m for _ in range(n)]
    for i in range(1, n):
        for j in range(1, m):
            weights[i][j] = (
                diff[i - 1][j - 1]
                - weights[i - 1][j - 1]
                + weights[i - 1][j]
                + weights[i][j - 1]
            )
    return weights


def toroidal_difference(weights: list[list[int]], i: int, j: int) -> int:
    n, m = len(weights), len(weights[0])
    return (
        weights[i][j]
        + weights[(i + 1) % n][(j + 1) % m]
        - weights[i][(j + 1) % m]
        - weights[(i + 1) % n][j]
    )


def selected_edges(choice: list[list[int]]) -> list[tuple[tuple[int, int], tuple[int, int]]]:
    n, m = len(choice), len(choice[0])
    edges = []
    for i in range(n):
        for j in range(m):
            if choice[i][j]:
                edge = ((i, (j + 1) % m), ((i + 1) % n, j))
            else:
                edge = ((i, j), ((i + 1) % n, (j + 1) % m))
            edges.append(edge)
    return edges


def graph_data(
    n: int, m: int, edges: list[tuple[tuple[int, int], tuple[int, int]]]
) -> tuple[int, bool, int]:
    adjacency: dict[tuple[int, int], list[tuple[int, int]]] = defaultdict(list)
    for u, v in edges:
        adjacency[u].append(v)
        adjacency[v].append(u)

    vertices = [(i, j) for i in range(n) for j in range(m)]
    seen: set[tuple[int, int]] = set()
    components = 0
    bipartite = True
    for root in vertices:
        if root in seen:
            continue
        components += 1
        colors = {root: 0}
        queue = deque([root])
        seen.add(root)
        while queue:
            u = queue.popleft()
            for v in adjacency[u]:
                if v not in colors:
                    colors[v] = 1 - colors[u]
                elif colors[v] == colors[u]:
                    bipartite = False
                if v not in seen:
                    seen.add(v)
                    queue.append(v)

    degree = {v: len(adjacency[v]) for v in vertices}
    alive = set(vertices)
    leaves = deque(v for v in vertices if degree[v] <= 1)
    while leaves:
        u = leaves.popleft()
        if u not in alive:
            continue
        alive.remove(u)
        for v in adjacency[u]:
            if v in alive:
                degree[v] -= 1
                if degree[v] == 1:
                    leaves.append(v)
    return components, bipartite, len(alive)


def determinant_mod(matrix: list[list[int]], prime: int) -> int:
    a = [[entry % prime for entry in row] for row in matrix]
    size = len(a)
    determinant = 1
    for col in range(size):
        pivot = next((row for row in range(col, size) if a[row][col]), None)
        if pivot is None:
            return 0
        if pivot != col:
            a[col], a[pivot] = a[pivot], a[col]
            determinant = -determinant
        pivot_value = a[col][col]
        determinant = determinant * pivot_value % prime
        inverse = pow(pivot_value, prime - 2, prime)
        for row in range(col + 1, size):
            if not a[row][col]:
                continue
            factor = a[row][col] * inverse % prime
            for k in range(col, size):
                a[row][k] = (a[row][k] - factor * a[col][k]) % prime
    return determinant % prime


def check_pair(n: int, m: int, prime: int) -> None:
    choice = choice_matrix(n, m)
    diff = difference_matrix(n, m)
    weights = integrated_weights(diff)

    assert all(sum(row) == 0 for row in diff)
    assert all(sum(diff[i][j] for i in range(n)) == 0 for j in range(m))
    assert all((diff[i][j] > 0) == bool(choice[i][j]) for i in range(n) for j in range(m))
    assert all(toroidal_difference(weights, i, j) == diff[i][j] for i in range(n) for j in range(m))

    edges = selected_edges(choice)
    assert len(edges) == n * m
    assert all(count == 1 for count in Counter(tuple(sorted(edge)) for edge in edges).values())
    components, bipartite, core_size = graph_data(n, m, edges)
    assert components == 1
    assert not bipartite
    assert core_size == m

    index = {(i, j): i * m + j for i in range(n) for j in range(m)}
    incidence = [[0] * (n * m) for _ in edges]
    for row, (u, v) in enumerate(edges):
        incidence[row][index[u]] = 1
        incidence[row][index[v]] = 1
    determinant = determinant_mod(incidence, prime)
    assert determinant in {2, prime - 2}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-odd", type=int, default=15)
    parser.add_argument("--prime", type=int, default=1_000_003)
    args = parser.parse_args()
    checked = 0
    for n in range(3, args.max_odd + 1, 2):
        for m in range(n, args.max_odd + 1, 2):
            check_pair(n, m, args.prime)
            checked += 1
    print(f"checked {checked} odd pairs through {args.max_odd}")


if __name__ == "__main__":
    main()
