import os
from math import gcd, isqrt

_PRIMES = tuple(map(int, (
    "2 3 5 7 11 13 17 19 23 29 31 37 41 43 47 53 59 61 67 71 73 79 83 89 97 "
    "101 103 107 109 113 127 131 137 139 149 151 157 163 167 173 179 181 191 "
    "193 197 199 211 223 227 229 233 239 241 251 257 263 269 271 277 281 283 "
    "293 307 311 313 317 331 337 347 349 353 359 367 373 379 383 389 397 401 "
    "409 419 421 431 433 439 443 449 457 461 463 467 479 487 491 499 503 509 "
    "521 523 541 547 557 563 569 571 577 587 593 599 601 607 613 617 619 631 "
    "641 643 647 653 659 661 673 677 683 691 701 709 719 727 733 739 743 751 "
    "757 761 769 773 787 797 809 811 821 823 827 829 839 853 857 859 863 877 "
    "881 883 887 907 911 919 929 937 941 947 953 967 971 977 983 991 997"
).split()))

# Group the primes below 1000 into chunks whose product stays under ~2^248,
# so one gcd per chunk tells whether any prime in that chunk divides x.
_CHUNKS = []
_prod = 1
_group = []
for _p in _PRIMES:
    if _prod.bit_length() > 240:
        _CHUNKS.append((_prod, tuple(_group)))
        _prod = 1
        _group = []
    _prod *= _p
    _group.append(_p)
_CHUNKS.append((_prod, tuple(_group)))
del _prod, _group, _p


def is_prime(n):
    # n > 1 and n has no prime factor below 1000 (trial division ran first,
    # and every split part inherits that).  Deterministic Miller-Rabin:
    # small base sets below their proven bounds, and the seven bases
    # 2, 325, 9375, 28178, 450775, 9780504, 1795265022 below 2^64.
    if n < 1018081:  # 1009^2: a composite would need a factor below 1009
        return True
    if n < 4759123141:
        bases = (2, 7, 61)
    elif n < 1152302898747:
        bases = (2, 3, 5, 7, 11)
    elif n < 3474749660383:
        bases = (2, 3, 5, 7, 11, 13)
    else:
        bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    for a in bases:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def strip_small(x, fac):
    """Divide out every prime factor below 1000, appending them to fac."""
    for prod, ps in _CHUNKS:
        if x == 1:
            break
        if gcd(x, prod) == 1:
            continue
        for p in ps:
            if p * p > x:
                return x
            while x % p == 0:
                fac.append(p)
                x //= p
                if x == 1:
                    return 1
    return x


def _crt(residues, moduli):
    result = residues[0]
    mod = moduli[0]
    for r, m in zip(residues[1:], moduli[1:]):
        t = ((r - result) * pow(mod, -1, m)) % m
        result += mod * t
        mod *= m
    return result


def _rho_solo(n, c=1):
    """Plain Pollard-Brent rho for one composite n; returns a proper factor."""
    while True:
        y = 2
        r = 1
        g = 1
        q = 1
        ys = y
        x = y
        while g == 1 and r <= 1 << 21:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                m = 64 if r - k > 64 else r - k
                for _ in range(m):
                    y = (y * y + c) % n
                    q = q * (x - y) % n
                g = gcd(q, n)
                k += m
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(x - ys, n)
        if 1 < g < n:
            return g
        c += 1


def _split_group(group):
    """Split each composite in group (pairwise coprime) with one packed
    Brent rho run modulo their product: the iteration modulo the product
    projects onto the iteration modulo each member, so several numbers
    advance for little more than the cost of one.  Members that split are
    removed and the rest repacked by CRT.  Returns {n: proper factor}."""
    result = {}
    moduli = list(group)
    big_n = 1
    for mod in moduli:
        big_n *= mod
    y = 2
    r = 1
    while moduli:
        x = y
        for _ in range(r):
            y = (y * y + 1) % big_n
        k = 0
        while k < r and moduli:
            ys = y
            m = 64 if r - k > 64 else r - k
            q = 1
            for _ in range(m):
                y = (y * y + 1) % big_n
                q = q * (x - y) % big_n
            k += m
            if gcd(q, big_n) == 1:
                continue
            remaining = []
            for mod in moduli:
                g = gcd(q, mod)
                if g == 1:
                    remaining.append(mod)
                elif g < mod:
                    result[mod] = g
                else:
                    # Both factors landed in this batch: replay it slowly.
                    yy = ys % mod
                    xx = x % mod
                    gg = 1
                    for _ in range(m):
                        yy = (yy * yy + 1) % mod
                        gg = gcd(xx - yy, mod)
                        if gg > 1:
                            break
                    result[mod] = gg if 1 < gg < mod else _rho_solo(mod, 2)
            if not remaining:
                moduli = []
                break
            if len(remaining) < len(moduli):
                rem_y = [y % mod for mod in remaining]
                rem_x = [x % mod for mod in remaining]
                moduli = remaining
                big_n = 1
                for mod in moduli:
                    big_n *= mod
                if len(moduli) > 1:
                    y = _crt(rem_y, moduli)
                    x = _crt(rem_x, moduli)
                else:
                    y = rem_y[0]
                    x = rem_x[0]
        r *= 2
        if r > 1 << 21 and moduli:
            for mod in moduli:
                result[mod] = _rho_solo(mod, 2)
            break
    return result


def solve():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    name = next(f for f in os.listdir(in_dir) if f.endswith(".in"))
    with open(os.path.join(in_dir, name), "rb") as fh:
        nums = list(map(int, fh.read().split()))
    xs = nums[1:1 + nums[0]]

    small = {}
    leftover = {}
    children = {}
    prime_leaf = set()
    known_composite = set()
    pending = []

    def classify(m):
        # m > 1 with no prime factor below 1000: mark prime, or queue the
        # composite for splitting (each distinct value only once).
        if m in prime_leaf or m in known_composite:
            return
        root = isqrt(m)
        if root * root == m:
            known_composite.add(m)
            children[m] = (root, root)
            classify(root)
        elif is_prime(m):
            prime_leaf.add(m)
        else:
            known_composite.add(m)
            pending.append(m)

    for x in xs:
        if x in small:
            continue
        fac = []
        left = strip_small(x, fac)
        small[x] = fac
        leftover[x] = left
        if left > 1:
            classify(left)

    while pending:
        # Largest first: the hardest composites then share packed groups
        # with each other (where packing saves most), instead of each
        # being diluted by easy numbers that split and leave early.
        batch = sorted(pending, reverse=True)
        pending.clear()
        i = 0
        while i < len(batch):
            chunk = batch[i:i + 4]
            i += 4
            groups = []
            for m in chunk:
                for grp in groups:
                    if all(gcd(m, other) == 1 for other in grp):
                        grp.append(m)
                        break
                else:
                    groups.append([m])
            for grp in groups:
                for m, g in _split_group(grp).items():
                    children[m] = (g, m // g)
                    classify(g)
                    classify(m // g)

    memo = {}

    def expand(m):
        if m == 1:
            return []
        res = memo.get(m)
        if res is None:
            if m in prime_leaf:
                res = [m]
            else:
                a, b = children[m]
                res = expand(a) + expand(b)
            memo[m] = res
        return res

    lines = [
        " ".join(map(str, sorted(small[x] + expand(leftover[x]))))
        for x in xs
    ]
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, name[:-3] + ".out"), "w") as fh:
        fh.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    solve()
