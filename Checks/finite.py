"""Small exact controls for the signs and normalizations in the paper.

The dimensionless coupling here is log(2)/2, making e^(2K)-1 equal to 1.
This is a finite identity check away from the critical argument.
Run with Python 3.10+ and assertions enabled. Only standard modules are used.
"""
from fractions import Fraction
from itertools import product


def edges(period, width, height):
    """Free transverse rectangle. The last column marks the reversing seam."""
    size = width * height
    for layer, y, z in product(range(period), range(width), range(height)):
        site = layer * size + y * height + z
        yield site, (site + size) % (period * size), layer == period - 1
        if y + 1 < width:
            yield site, site + height, False
        if z + 1 < height:
            yield site, site + 1, False


def spins(shape):
    """Two direct spin sums after removing the same e^(-K) per edge."""
    bonds = list(edges(*shape))
    n, w, h = shape
    result = [0, 0]
    for spin in product(range(2), repeat=n*w*h):
        for twist in (0, 1):
            satisfied = sum((spin[i] ^ spin[j]) == (twist and cut)
                            for i, j, cut in bonds)
            result[twist] += 2**satisfied
    return tuple(result)


def occupation(shape):
    """Independently sum all open sets. Propagate signs from each component."""
    bonds = list(edges(*shape))
    n, w, h = shape
    totals = [0, 0]
    for active in product(range(2), repeat=len(bonds)):
        adjacency = [[] for _ in range(n*w*h)]
        for selected, (i, j, cut) in zip(active, bonds):
            if selected:
                adjacency[i].append((j, cut))
                adjacency[j].append((i, cut))
        seen = {}
        components = 0
        flat = True
        for root in range(n*w*h):
            if root in seen:
                continue
            components += 1
            seen[root] = False
            todo = [root]
            while todo:
                u = todo.pop()
                for v, cut in adjacency[u]:
                    proposed = seen[u] ^ cut
                    if v not in seen:
                        seen[v] = proposed
                        todo.append(v)
                    if proposed != seen[v]:
                        flat = False
        totals[0] += 2**components
        if flat:
            totals[1] += 2**components
    return tuple(totals)


def transfer(shape):
    """All transverse factors on the left. The two half factors are similar."""
    n, w, h = shape
    rows = list(product(range(2), repeat=w*h))
    transverse = [(i, j) for i, j, _ in edges(*shape) if i < w*h and j < w*h]
    mat = [[2**(sum(a == b for a, b in zip(u, v)) +
                 sum(u[i] == u[j] for i, j in transverse)) for v in rows] for u in rows]
    power = mat
    for _ in range(n-1):
        power = [[sum(a*b for a, b in zip(r, c)) for c in zip(*mat)] for r in power]
    z = sum(r[i] for i, r in enumerate(power))
    twisted = sum(r[-1-i] for i, r in enumerate(power))
    # Restrict to one representative of each pair related by global reversal.
    odd = sum(power[i][i] - power[i][-1-i] for i in range(len(rows)//2))
    assert z - twisted == 2*odd
    return z, twisted


def film(d, w, h):
    """Free-sided fixed ends. Check the two-terminal factor and the sign."""
    layers = list(product(range(2), repeat=w*h))
    links = [(i, j) for i, j, cut in edges(d+1, w, h) if not cut]
    sums = {}
    for first, last in product((0, 1), repeat=2):
        total = 0
        for other in product(layers, repeat=d-1):
            state = (first,)*(w*h) + sum(other, ()) + (last,)*(w*h)
            total += 2**sum(state[i] == state[j] for i, j in links)
        sums[first, last] = total
    a, b = sums[0, 0], sums[0, 1]
    assert sums[1, 1] == a and sums[1, 0] == b and a > b
    u = Fraction(sum((-1)**(i+j)*z for (i,j),z in sums.items()), sum(sums.values()))
    assert (1+u)/(1-u) == Fraction(a, b)
    if d == 1:
        assert Fraction(a, b) == 2**(w*h)
    row = sum(sums[i,j]*sums[j,1-i] for i,j in sums)
    ordinary = sum(sums[i,j]*sums[j,i] for i,j in sums)
    assert Fraction(row, ordinary) == Fraction(2*a*b, a*a+b*b)
    print(f"Film d={d}, {w}x{h}: Z++/Z+- = {Fraction(a,b)}, two-film ratio = {Fraction(row,ordinary)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled")
    for dims in [(3,1,1), (3,2,1), (4,2,1), (3,2,2), (4,2,2)]:
        pair = spins(dims)
        assert pair == transfer(dims)
        checks = "spin, transfer and odd trace"
        if dims[-1] == 1:
            assert pair == occupation(dims)
            checks += ", FK subsets"
        print(f"Tube {dims}: Q = {Fraction(pair[1],pair[0])} ({checks})")
    for depth in [1,2,3,4]:
        film(depth, 2, 2)
