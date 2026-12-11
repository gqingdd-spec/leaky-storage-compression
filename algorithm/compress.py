"""Minimum exact representation of an initially empty symmetric storage fleet.

Usage: python compress.py example.json
Input has fields T, gamma and stores. Each store has E and rho. Use integers
or quoted rational/decimal strings to preserve exact values.
"""
import argparse
import json
from bisect import bisect_left
from fractions import Fraction
from pathlib import Path


def rational(value):
    if isinstance(value, (float, bool)):
        raise ValueError("Use an integer or a quoted fraction or decimal.")
    return Fraction(value)


def compress(T, gamma, stores):
    """Return positive minimum-order (E, rho) pairs, the knots and their weights."""
    gamma = rational(gamma)
    if type(T) is not int or T < 1 or not 0 < gamma <= Fraction(1, 2):
        raise ValueError("Require a positive integer T and 0 < gamma <= 1/2.")
    knots = [Fraction(0)]
    for _ in range(T):
        knots.append(1 + gamma * knots[-1])
    weights = [Fraction(0) for _ in knots]
    for capacity, limit in stores:
        capacity, limit = rational(capacity), rational(limit)
        if min(capacity, limit) < 0:
            raise ValueError("Capacity and port limit must be nonnegative.")
        if capacity == 0 or limit == 0:
            continue
        duration = min(capacity / limit, knots[-1])
        j = bisect_left(knots, duration, lo=1)
        share = (duration - knots[j-1]) / (knots[j] - knots[j-1])
        if j > 1:
            weights[j-1] += limit * (1-share)
        weights[j] += limit * share

    replacement = []
    j = 1
    while j <= T:
        if not weights[j]:
            j += 1
            continue
        power = weights[j]
        capacity = power * knots[j]
        if j < T and weights[j+1]:
            j += 1
            power += weights[j]
            capacity += weights[j] * knots[j]
        replacement.append((capacity, power))
        j += 1
    return replacement, knots[1:], weights[1:]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text(encoding="utf-8"), parse_float=str)
    stores = [(s["E"], s["rho"]) for s in data["stores"]]
    replacement, knots, weights = compress(data["T"], data["gamma"], stores)
    print(json.dumps({
        "original_count": len(stores), "minimum_count": len(replacement),
        "knots": list(map(str, knots)), "weights": list(map(str, weights)),
        "stores": [{"E": str(e), "rho": str(r)} for e,r in replacement]
    }, indent=2))
