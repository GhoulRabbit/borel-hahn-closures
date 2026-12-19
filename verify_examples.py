"""Finite checks of the examples in Sections 1, 3, 4 and 7. Python 3.10+.

Run with python verify_examples.py. These checks do not test infinite order types.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import prod


def require(test):
    if not test:
        raise ArithmeticError("finite check failed")


def words(letters, top):
    """True integer coefficients of the reciprocal through top, by length."""
    total = Counter()
    current = Counter({0: 1})
    while current:
        total.update(current)
        nxt = Counter()
        for a, c in current.items():
            for t in letters:
                if a + t <= top:
                    nxt[a + t] += c
        current = nxt
    return total


def reciprocals():
    # All exponents have a common denominator. Include small primes in every
    # competitor even when the target uses only the larger ones.
    primes = [2, 3, 5, 17, 19, 23, 29]
    den = prod(primes)
    x = [2*den - den//p for p in primes]
    counts = words(x, 16*den)
    seen = 0
    for p in [2, 3, 5, 7]:
        places = [p**d for d in range(4) if p**d <= 8]
        for m in range(1, len(places)+1):
            for w in combinations(places, m):
                if sum(w) > 8:
                    continue
                upper = 2*sum(w)
                targets = [a for a, q in zip(x, primes) if q > upper]
                for tup in product(targets, repeat=m):
                    e = sum(v*a for v, a in zip(w, tup))
                    require(counts[e] % p == 1)
                    seen += 1
    # A control where the usual two permutations do cancel in characteristic 2.
    require(counts[x[-1]+x[-2]] == 2)
    print("Geometric series on seven rational generators. Verified", seen,
          "assignments in characteristics 2, 3, 5, 7 and a cancellation control.")


def markers():
    # Use several digits per length but choose at most one word of each
    # terminating length at a time, exactly as in (3.2).
    def marked(bits):
        a = [0]*14
        a[0] = 1
        for j, b in enumerate(bits, 1):
            a[2*j] = b
        a[2*len(bits)+1] = -1
        return tuple(a)
    def val(bits):
        return Fraction(sum(b << (len(bits)-i) for i,b in enumerate(bits,1)), 1 << len(bits))
    strings = [bits+(1,) for k in range(6) for bits in product((0,1), repeat=k)]
    checks = 0
    for u, v in combinations(strings, 2):
        require((val(u) < val(v)) == (marked(u) < marked(v)))
        checks += 1
    # Check decoding even for a family of six mutually nested prefixes.
    a = [marked((1,)*k) for k in range(1,7)]
    decoded = 0
    for length in range(9):
        for ids in combinations_with_replacement(range(len(a)), length):
            z = tuple(sum(a[j][i] for j in ids) for i in range(14))
            require(all(-z[2*(j+1)+1] == ids.count(j) for j in range(len(a))))
            decoded += 1
    print("Decreasing classes. Verified", checks, "order comparisons and",
          decoded, "multiplicity vectors.")


def natadd(a, b):
    return tuple(x+y for x,y in zip(a,b))


def ordinal_add(a, b):
    # Coefficients are stored from low to high in Cantor normal form.
    if not any(b):
        return a
    k = max(i for i,c in enumerate(b) if c)
    return b[:k] + (a[k]+b[k],) + a[k+1:]


def mixed():
    small = list(product(range(3), repeat=3))
    strict = count = 0
    for u, v, d in product(small, repeat=3):
        lhs = ordinal_add(natadd(u,v),d)[::-1]
        rhs = natadd(u,ordinal_add(v,d))[::-1]
        require(lhs <= rhs)
        strict += int(lhs < rhs)
        count += 1
    require(strict > 0)
    print("Mixed estimate. Verified", count, "instances of (2.4),",
          strict, "of them strict.")


def binary():
    # Siblings with larger numerical labels come first in reversed KB order.
    # Relabel the smaller symbol as 0 so dictionary comparison is literal.
    words = sorted(w+(1,) for k in range(7) for w in product((0,1),repeat=k))
    count = 0
    for u, v in combinations(words, 2):
        mid = u+(1,) if v[:len(u)] != u else u+(0,)*len(v)+(1,)
        require(u < mid < v)
        count += 1
    print("Branch construction. Verified", count, "strict intermediate words.")


if __name__ == "__main__":
    reciprocals()
    markers()
    mixed()
    binary()
