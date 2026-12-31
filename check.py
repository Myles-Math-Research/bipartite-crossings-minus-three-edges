"""Small independent arithmetic checks for the paper. Standard Python only."""
# SPDX-License-Identifier: MIT
from itertools import combinations, product
from functools import lru_cache
from math import gcd


# A nonzero determinant at one substitution witnesses a nonzero rational
# determinant. No finite-field arithmetic is needed. Bit i is the coefficient
# of T^i in a polynomial over F_2.
def mul(a, b):
    if a.bit_count() < b.bit_count():
        a, b = b, a
    v = 0
    while b:
        low = b & -b
        v ^= a << (low.bit_length() - 1)
        b -= low
    return v


def prod(it):
    r = 1
    for f in it:
        r = mul(r, f)
    return r


def poly_det(A):
    # Signs drop out in characteristic two.
    @lru_cache(None)
    def expand(cols):
        if not cols:
            return 1
        result = 0
        for j in cols:
            result ^= mul(A[len(cols)-1][j], expand(tuple(k for k in cols if k != j)))
        return result
    return expand(tuple(range(len(A))))


def tournament_check(nodes, a, b):
    # Multiply every barycentric weight by the full Vandermonde.
    edges = list(combinations(nodes, 2))
    w = {x: prod(u^v for u,v in edges if x not in (u,v)) for x in nodes}
    def basis(x, y, h, k):
        return [prod([x]*i+[y]*j) for i,j in product(range(h+1),range(k+1))]
    def term(x, y):
        c = prod([w[x],w[y],x^y])
        return [[prod([c,u,v]) for v in basis(x,y,b,a)]
                for u in basis(x,y,a,b)]
    contributions = [(term(x,y),term(y,x)) for x,y in edges]
    d = (a+1)*(b+1)
    for orient in product((0,1),repeat=len(edges)):
        M = [[0]*d for _ in range(d)]
        for which, pair in zip(orient,contributions):
            for i, row in enumerate(pair[which]):
                for j, value in enumerate(row):
                    M[i][j] ^= value
        assert poly_det(M), (nodes, a, b, orient)
    print(f"local test on {len(nodes)} nodes, degrees {(a,b)}: {2**len(edges)} tournaments")

def singular_example():
    # The five distinct labels 0, 1, T, T^2, T^3. Reverse the three
    # indicated arcs of the forward order. P(u,v) = u+v is in the kernel.
    nodes = [0,1,2,4,8]
    edges = list(combinations(nodes, 2))
    w = {x:prod(i^j for i,j in edges if x not in (i,j)) for x in nodes}
    assert len(set(nodes)) == 5 and all(w.values())
    moment = [0]*4
    for x,y in edges:
        if (x,y) in ((1,4),(1,8),(2,8)):
            x,y = y,x
        c = prod([w[x],w[y],x^y,x^y])
        for k,z in enumerate((1,y,x,mul(x,y))):
            moment[k] ^= mul(c,z)
    assert not any(moment)
    print("distinct but dependent nodes, kernel polynomial u+v:", moment)


# Integer affine geometry. The crossing predicate below solves two line
# equations by Cramer's rule instead of using the orientation table.
L = [(-82,-42),(42,25),(38,14),(39,18),(-29,-17)]
R = [(35,15),(47,14),(46,29),(24,6),(54,36)]
LD = [(3,1)]*3 + [(-1,0),(5,3)]
RD = [(3,1)]*3 + [(-1,0),(1,1)]


def vec(a,b):
    return b[0]-a[0], b[1]-a[1]


def det(x,y):
    return x[0]*y[1]-x[1]*y[0]


def turn(x,y,z):
    return det(vec(x,y),vec(x,z))


def intersect(a,b,c,d):
    u,v,w = vec(a,b),vec(c,d),vec(a,c)
    h = det(u,v)
    if not h:
        return None
    i,j = det(w,v),det(w,u)
    if h<0:
        h,i,j = -h,-i,-j
    if 0<i<h and 0<j<h:
        x,y = h*a[0]+i*u[0], h*a[1]+i*u[1]
        assert (x,y) == (h*c[0]+j*v[0], h*c[1]+j*v[1])
        g = gcd(x,y,h)
        return x//g,y//g,h//g
    return None


def category(a,b):
    if a==b:
        assert a>=3
        return 3
    return (a>=3)+(b>=3)


def mixed(P,Q):
    for a,b in combinations(P,2):
        assert all(turn(a,b,c) for c in Q)


def layout(r,s,U,V):
    # Uniform bounds from Section 3.1, using exact integers.
    W = max(100,10*r,10*s)
    n = 32*W*W
    M = max((n+1)*W,(2*r+1)**(2*s))
    t = 32*M*M
    def point(i,a,base,step,v):
        return tuple(t*(n*x+i*y)+z for x,y,z in zip(base[a],step[a],v))
    A = [point(i,a,L,LD,(0,i)) for i,a in enumerate(U)]
    B = [point(j,b,R,RD,(1,(2*r+1)**j)) for j,b in enumerate(V)]
    return A,B


def coordinates(r,s,missing=((0,0),(1,1),(2,2))):
    """Return the two ordered lists for any requested three-edge matching."""
    if r < 2 or s < 2 or len(missing) != 3 or any(len(edge)!=2 for edge in missing):
        raise ValueError("Use r,s >= 2 and three pairs")
    def tag_map(h,holes):
        labels = set(range(2*h+1))
        if len(set(holes)) != 3 or not set(holes) <= labels:
            raise ValueError("Use three different labels from the correct range")
        rest = sorted(labels - set(holes))
        tags = [4]*(2*h+1)
        for tag, i in enumerate(holes):
            tags[i] = tag
        for i in rest[:h-1]:
            tags[i] = 3
        return tags
    left, right = zip(*missing)
    return layout(r,s,tag_map(r,left),tag_map(s,right))


def check_drawing(r,s,U,V):
    A,B = layout(r,s,U,V)
    assert len({x for x,y in A+B}) == 2*(r+s)+2
    mixed(A,B)
    mixed(B,A)
    E = [(i,j) for i in range(len(U)) for j in range(len(V))
         if U[i]!=V[j] or U[i]>=3]
    assert len(E) == (2*r+1)*(2*s+1)-3
    points = set()
    tab = [[0]*4 for _ in range(4)]
    for (i,j),(k,l) in combinations(E,2):
        z = intersect(A[i],B[j],A[k],B[l])
        if z is not None:
            assert i!=k and j!=l and z not in points
            points.add(z)
            tab[category(U[i],U[k])][category(V[j],V[l])] += 1
    p,q = r-1,s-1
    u,v = p*(p-1),q*(q-1)
    assert tab == [[0,0,0,v],[0,6*p*q,0,3*p*v],[0]*4,[u,3*u*q,0,u*v]]
    assert len(points) == 6*p*q+u*(1+3*q)+v*r*r == (r*s-1)*(r*s-2)
    return len(points)


def disks():
    H = [(-6,8),(-10,0),(-6,-8),(6,-8),(10,0),(6,8)]
    gates = [(-8,4),(8,-4)]
    for A,B,g,target in [((-1,3),(1,-3),0,[(1,3),(2,5)]),
                         ((4,1),(-4,-1),1,[(0,5),(1,4)])]:
        E = [(A,H[i]) for i in [0,2,4]] + [(B,H[i]) for i in [1,3,5]]
        E += [(A,B),(A,gates[g]),(B,gates[1-g])]
        for x,y in E:
            assert all(turn(x,y,z) for z in [*H,A,B,*gates] if z not in (x,y))
        hits = [(i,j) for i,j in combinations(range(len(E)),2)
                if intersect(*E[i],*E[j]) is not None]
        assert hits == target
    print("hexagons: 2+2 internal crossings and 2 seam crossings")


def parameter_checks():
    def optimum(r,s,k):
        return max(i*j*((2*r-i)*(2*s-j)-k)
                   for i,j in product(range(2*r+1),range(2*s+1)))
    for r,s in product(range(2,24),repeat=2):
        assert optimum(r,s,3) == (r*s-1)*(r*s-2) - (0 if min(r,s)==2 else 2)
        for d in (-1,0,1):
            t = 2*r-d
            assert (r*s-t//2)*(r*s-(t+1)//2) == r*(s-1)*(r*(s-1)+d)
    assert optimum(2,2,4) == 5 > (4-2)**2
    print("linear bound: all 484 pairs from 2 to 23, including small-side exception")


def main():
    import sys
    if len(sys.argv) == 3:
        r,s = map(int,sys.argv[1:])
        A,B = coordinates(r,s)
        print("# Missing (0,0), (1,1), (2,2). Coordinates are signed hexadecimal.")
        for name, points in (("L",A),("R",B)):
            for i, (x,y) in enumerate(points):
                print(name, i, hex(x), hex(y))
        return
    if len(sys.argv) != 1:
        raise SystemExit("Usage: python3 -B check.py [r s]")
    if not __debug__:
        raise RuntimeError("Run without -O")
    for a,b in [(0,1),(1,0),(1,1)]:
        tournament_check([0,1,2,8,32][:a+b+3],a,b)
    singular_example()
    parameter_checks()
    disks()
    def tags(h):
        return [0,1,2]+[3]*(h-1)+[4]*(h-1)
    for r,s in product(range(2,9),repeat=2):
        U,V = tags(r),tags(s)
        assert coordinates(r,s) == layout(r,s,U,V)
        noncanonical = [(U[::-1].index(i),(V[1:]+V[:1]).index(i)) for i in range(3)]
        A,B = coordinates(r,s,noncanonical)
        assert (A,B) == layout(r,s,[3]*(r-1)+[4]*(r-1)+[2,1,0],V[1:]+V[:1])
        n = check_drawing(r,s,U,V)
        assert check_drawing(r,s,[3]*(r-1)+[4]*(r-1)+[2,1,0],V[1:]+V[:1]) == n
        if r==s:
            print(f"{2*r+1} x {2*s+1}: {n}")
    print("98 layouts across 49 sizes, each crossing counted once")


if __name__ == '__main__':
    main()
