"""Independent longest-path test, including the zero square allowed by FC."""
from math import isqrt


def longest(c, d):
    # Any nonterminal root x satisfies 2*x+1 <= d+c.
    last = (d+c-1)//2
    length = [1]*(last+1)
    for x in range(last, -1, -1):
        for y in range(x+1, isqrt(x*x+d+c)+1):
            if y*y-x*x >= d:
                length[x] = max(length[x], 1+(length[y] if y <= last else 1))
    return max(length)


def greedy(c):
    x, k = 0, 1
    while x < c:
        x = isqrt(x*x+c-2)+1
        k += 1
    return k


if __name__ == "__main__":
    for c in range(2, 257):
        best = max(longest(c, d) for d in range(1, c+1))
        if best != greedy(c) or best != longest(c, c-1):
            raise ValueError((c, best, greedy(c)))
    print("All 32,895 (C,d) cases passed")
    for c in (2, 10, 100, 1000, 10000, 1000000):
        print(c, greedy(c))
