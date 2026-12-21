"""Independent finite controls for signed square differences, including zero starts."""
from math import isqrt


def check(h):
    n = abs(h)
    pairs = {(p, n // p) for p in range(1, isqrt(n) + 1)
             if n % p == 0 and (p - n // p) % 2 == 0}
    # If v²-u² = ±n, then the larger root is at most (n+1)/2.
    starts = {r*r for r in range((n+1)//2 + 1)
              if r*r+h >= 0 and isqrt(r*r+h)**2 == r*r+h}
    decoded = {(p*p + q*q - 2*h)//4 for p, q in pairs}
    if decoded != starts or len(starts) != len(pairs):
        raise ValueError((h, starts, pairs))
    return len(starts)


if __name__ == "__main__":
    print(sum(check(s*n) for n in range(1, 2001) for s in (-1, 1)), "signed edges")
