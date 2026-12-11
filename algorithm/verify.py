"""Reproduce the exact small-horizon tests using only Python's standard library."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import json

from compress import compress
from basis_audit import affine_solution, critical, inequalities


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


@lru_cache(None)
def vertices(T, g, duration):
    rows = inequalities(T, g)
    points = set()
    for subset in combinations(range(len(rows)), T):
        basis = affine_solution(rows, subset, T)
        if basis is None:
            continue
        point = tuple(offset+slope*duration for offset, slope in basis)
        if all(sum(a*x for a, x in zip(row[:T], point)) <= row[-2]+row[-1]*duration
               for row in rows):
            points.add(point)
    require(bool(points), 'Empty LP vertex list')
    return points


def support(g, stores, w):
    return sum(r * max(sum(a*x for a, x in zip(w, vertex))
                       for vertex in vertices(len(w), g, e/r)) for e, r in stores)


def verify():
    checks = {}
    basis_cases = 0
    for g in map(F, ['1/5','1/3','2/5','1/2']):
        for T in range(1, 5):
            knots = [sum((g**i for i in range(j)), F()) for j in range(1,T)]
            require(critical(T, g)==set(knots), ('LP basis endpoints', T, g))
            basis_cases += 1
    checks['original_LP_basis_enumerations'] = basis_cases
    require(F(3,2) in critical(3,F(2,3)), 'Missing out-of-regime breakpoint')
    checks['outside_regime_gamma_2_over_3_T3_extra_knot'] = '3/2'

    directions = list(product(range(-2,3), repeat=3))
    total = 0
    for g in map(F, ['1/3','1/2']):
        for stores in [
            [(F(1),F(2)),(F(7,4),F(1)),(F(4),F(3)),(F(3),F(1))],
            [(F(7,5),F(1)),(F(11,7),F(1)),(F(20),F(1))],
            [(F(1,3),F(1)),(F(0),F(2))],
        ]:
            rep, _, _ = compress(3,g,stores)
            for w in directions:
                require(support(g, stores,w)==support(g, rep,w), ('support',g,w))
                total += 1
    checks['exact_support_comparisons'] = total

    data = json.loads((Path(__file__).parent/'example.json').read_text())
    fleet = [(F(i['E']), F(i['rho'])) for i in data['stores']]
    rep, _, weights = compress(4,'1/2',fleet)
    require(rep==[(F(5,2),F(2)),(F(29,8),F(2))] and weights==[1]*4,'Four-slot example')
    for subset in product((False,True), repeat=8):
        _, knots, _ = compress(8,'1/2',[])
        fleet = [(e,F(1)) for e, keep in zip(knots,subset) if keep]
        rep, _, weights = compress(8,'1/2',fleet)
        # Independent exact minimum edge/singleton cover of the occupied path.
        occupied = sum(1<<j for j,x in enumerate(weights) if x)
        pieces = [s for j in range(8) for s in (1<<j,3<<j) if s & occupied == s]
        best = {0:0}
        for s in pieces:
            for mask, cost in list(best.items()):
                best[mask|s]=min(best.get(mask|s,100),cost+1)
        require(len(rep)==best[occupied],('minimum cover',subset))
    checks['occupied_patterns_with_independent_minimum'] = 256
    require(len(compress(3,'1/2',[(F(3,2),1),(F(7,4),1)])[0])==1,'Shifted pair')
    many = [(F((i%131)+1,37),F((i%7)+1,4)) for i in range(10000)]
    rep,_,_ = compress(24,'1/2',many)
    require(len(rep)<=12,'Large fleet bound')
    checks['large_fleet'] = {'T':24,'source_units':len(many),'replacement_units':len(rep)}
    return checks


if __name__=='__main__':
    print(json.dumps(verify(),indent=2))
