"""Independently enumerate full-rank LP bases and their feasible intervals.

Work in common-denominator integer units for the two affine coefficients of
every basic state. A small, independent Fraction implementation avoids any
reliance on path-component classification in the paper proof.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb


def inequalities(T, gamma):
    rows=[]
    for t in range(T):
        state=[0]*T
        state[t]=1
        gain=state[:]
        if t:
            gain[t-1]=-gamma
        for vector, constant, slope in (
                (state,0,1), ([-x for x in state],0,0),
                (gain,1,0), ([-x for x in gain],1,0)):
            rows.append(list(map(F,vector))+[F(constant),F(slope)])
    return rows


def affine_solution(rows, indices, T):
    matrix=[rows[i][:] for i in indices]
    for i in range(T):
        pivot=next((j for j in range(i,T) if matrix[j][i]),None)
        if pivot is None:
            return None
        matrix[i],matrix[pivot]=matrix[pivot],matrix[i]
        matrix[i]=[x/matrix[i][i] for x in matrix[i]]
        for j in range(T):
            if j!=i and matrix[j][i]:
                scale=matrix[j][i]
                matrix[j]=[x-scale*y for x,y in zip(matrix[j],matrix[i])]
    return [(row[-2],row[-1]) for row in matrix]


def critical(T,gamma):
    rows=inequalities(T,gamma)
    b=sum((gamma**j for j in range(T)),F())
    found=set()
    for basis in combinations(range(len(rows)),T):
        sol=affine_solution(rows,basis,T)
        if sol is None:
            continue
        lo,hi=F(),b
        for row in rows:
            const=row[-2]-sum((a*x[0] for a,x in zip(row,sol)),F())
            slope=row[-1]-sum((a*x[1] for a,x in zip(row,sol)),F())
            if slope>0:
                lo=max(lo,-const/slope)
            elif slope<0:
                hi=min(hi,-const/slope)
            elif const<0:
                break
            if lo>hi:
                break
        else:
            found.update(k for k in (lo,hi) if 0<k<b)
    return found


if __name__=='__main__':
    for gamma in map(F,['1/5','1/3','2/5','1/2']):
        for T in range(1,5):
            actual=critical(T,gamma)
            expected={sum((gamma**j for j in range(t)),F()) for t in range(1,T)}
            assert expected==actual,(gamma,T,actual,expected)
        print(f'gamma={gamma}: all original LP bases checked for T=1,2,3,4.')
    actual=critical(3,F('2/3'))
    assert F('3/2') in actual
    print('gamma=2/3, T=3: extra knot 3/2 verified outside the theorem.')
