"""Exact finite checks of the #243 tail identities and a long modular prefix."""
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, prod, isqrt, lcm
from pathlib import Path
import subprocess
import sys


def require(condition, name):
    if not condition:
        print("VIOLATION:", name)
        raise SystemExit(10)


def step(u, v):
    a = (2 * v + 3 * u) // (2 * u)
    t = u * a - v
    g = gcd(t, v * a)
    return a, t, g, t // g, v * a // g


def orbit(u, v, length):
    origin = u
    q = v
    prior = 1
    drift = Fraction(1)
    events = [0, 0, 0, 0]
    for _ in range(length):
        a, t, g, w, z = step(u, v)
        d = t - u
        a1, t1, _, w1, z1 = step(w, z)
        e = t1 - w
        a2 = step(w1,z1)[0]
        weight = Fraction(prior, a)
        require(q*prior % v == 0, "lcm denominator")
        prior = lcm(prior, a)
        next_weight = Fraction(prior, a1)
        require(next_weight <= weight*Fraction(a*a, a1), "lcm step")
        if a >= 5 and a*a <= 2*a1:
            raw_ratio = Fraction(t,u)
            inv = Fraction(a*a,a1)
            require(raw_ratio <= inv <= raw_ratio + Fraction(4,a), "inverse approximation")
            if a > 10*u*u and d and t < 2*u:
                require(u <= 2*q*weight, "lcm numerator")
                level = weight*Fraction(max(0,d),u)**2
                visible = weight*max(0,inv-1)**2
                require(level <= visible <= 4*level, "square comparison")
                if (u >= 4 and a1*a1 <= 2*a2 and level < Fraction(1,4*q)
                        and weight*(Fraction(a1*a1,a2)-inv) <= Fraction(1,16*q)):
                    require(g*max(0,e) <= max(0,d), "lcm activation")
                if g*max(0,e) <= max(0,d):
                    require(next_weight*Fraction(max(0,e),w)**2 <= level, "lcm trapping")
            if 5*u*w < a and Fraction(a1*a1,a2) <= inv + Fraction(1,a):
                require(Fraction(t1,w) <= raw_ratio, "integer slope")
        if d > 0 and e > 0 and e*u <= w*d and d*d < u:
            require(g*e <= d and e*e < w, "square root barrier")
        for scale in (1, 2, 5):
            if scale * t * (Fraction(t1,w) - Fraction(t,u)) <= scale - 1:
                require(scale*u*(g*e-d) <= scale*d*d + (scale-1)*u, "scaled difference")
                if -u < d < 0:
                    require(e <= 0, "negative crossing")
                if d > 0 and e > 0 and scale*d*d < u:
                    require(g*e <= d and scale*e*e < w, "scaled barrier")
        if d > 0 and d*d >= u:
            for initial in (u, u+1, 100*u):
                gain = Fraction(initial*d,u)
                require(gain**2 >= initial, "quadratic growth")
        if v >= 4*u:
            require(2*w*v < u*z and w > 0 and a1 > a >= 5, "seed contraction")
            require(Fraction(a*u-v,u) == Fraction(w*a*a,z) / Fraction(u*a,v),
                    "seed ratio")
            if a1 == a*a-a+1:
                require(Fraction(1,a-1) - Fraction(1,a) == Fraction(1,a1-1),
                        "Sylvester telescope")
        require(Fraction(u, v) - Fraction(1, a) == Fraction(w, z), "tail identity")
        require(gcd(w, z) == 1 and gcd(d, t) == 1, "coprimality")
        require(-u < 2 * d <= u, "rounding")
        require((g * e - d * a * a) % t == 0, "transport modulo t")
        require(g == gcd(t, a*a) and gcd(w, a*a//g) == 1, "reduced factor")
        require((e - d*(a*a//g)) % w == (z + d*(a*a//g)) % w == 0,
                "transport modulo reduced height")
        drift *= Fraction(t, u * g)
        require(drift * origin == w, "drift")
        c = (a * a + t // 2) % t - t // 2
        if d and abs(d * c) + abs(g * e) < t:
            require(g * e == d * c and e % d == 0, "small residue")
            events[0] += 1
        if d and e and e % d == 0:
            b = g * abs(e // d)
            require(b * (w // abs(e)) <= u // abs(d) + 1, "contraction")
            if b == 1:
                require(abs(w - u) == abs(d) and gcd(v, a) == 1, "unit step")
            events[1] += 1
        for scale in (2, 3, 5, 6, 12):
            residue = (scale*(a*a//g)+w//2) % w-w//2
            if (g*abs(residue) >= scale and abs(d*residue)+scale*abs(e) < w):
                require(scale*e == d*residue and abs(d) <= g*abs(e), "fractional lift")
            if d and e and (scale * e) % d == 0 and abs(d) <= g * abs(e):
                k = abs(scale * e // d)
                require(scale <= g*k and
                        g*k*(w//abs(e)) <= scale * (u//abs(d)+1) + scale - 1,
                        "fractional contraction")
                if g*k == scale:
                    require(g == 1 and abs(e) == abs(d), "fractional equality")
        for K in (1, 3, 10):
            A = 8*K
            h = max(0, d)
            j = max(0, e)
            index = isqrt((3*A+19)*u)+1
            if index*index*t <= (index+1)**2*u:
                require(A*u <= index*index and A*h <= index and 2*h*h < u, "record entry")
            index = max(1, A*h, isqrt(A*u)+1)
            if (2*h*h < u and 16*t <= a and a >= 5 and a*a <= 2*a1 and
                    a1*a1 <= 2*a2 and
                    index**2*(Fraction(a1*a1,a2)-Fraction(a*a,a1)) <= K):
                require(j <= h and 2*j*j < w and A*w <= (index+1)**2 and A*j <= index+1,
                        "record descent")
        events[2] += int(g > 1)
        events[3] += int(d * e < 0)
        if not d:
            require(u == 1 and w == 1 and z == v * (v + 1), "absorption")
        u, v = w, z
    return events


def flat(start, length, drift, expected):
    # At step j keep the true denominator modulo the product of unused heights.
    # Dropping one height u permits exact division by u in the next modulus.
    modulus = prod(start + j * drift for j in range(length + 1))
    v0 = modulus - drift
    v = v0
    prefix = []
    for j in range(length):
        u = start + j * drift
        require(modulus % u == 0 and gcd(v, u) == 1, "reduced prefix")
        a, t, g, w, z = step(u, v)
        require(t - u == expected, "wrong signed jump")
        require(w == u + drift and g == 1, "cancellation in prefix")
        require(2 * abs(t - u) < u, "rounding tie")
        modulus //= u
        v = z % modulus
        prefix.append([u, t - u, g, a % modulus, v])
    return {"start": start, "v0": v0, "length": length, "jump": drift,
            "trace_sha256": sha256(json.dumps(prefix).encode()).hexdigest()}


def rounded_checks():
    # Recover the unique reduced rational with a small denominator by direct enumeration.
    cases = 0
    for u in range(1, 21):
        for v in range(2*u*u, 4*u*u+1):
            if gcd(u, v) != 1:
                continue
            a, t, g, w, z = step(u, v)
            if 2*t >= a:
                continue
            b = step(w, z)[0] + a - 1
            require(abs(b*t-u*a*a) < t, "rounding the true ratio")
            for q in range(1, a+1):
                p0 = q*b // (a*a)
                for p in (p0, p0+1):
                    if gcd(p, q) == 1 and abs(b*q-p*a*a) <= q:
                        require((p,q) == (u,t), "spurious approximant")
            cases += 1
    return cases


def self_test():
    child = subprocess.run([sys.executable, __file__, "--plant"], capture_output=True, text=True)
    require(child.returncode == 10 and child.stdout.strip() == "VIOLATION: wrong signed jump",
            "planted wrong sign went undetected")
    print(child.stdout.strip())
    flat(1009, 50, 1, 1)
    print("CONTROL_OK")


def main():
    if "--plant" in sys.argv:
        flat(1009, 50, 1, -1)
        return
    if "--self-test" in sys.argv:
        self_test()
        return
    a, t, g, w, z = step(5, 34)
    require((a, t, g, w, z) == (8, 6, 2, 3, 136), "cancellation regression")
    require((z + a*a) % w != 0 and (z + a*a//g) % w == 0, "missing cancellation")
    totals = [0] * 4
    cases = 0
    for u in range(1, 65):
        for v in range(u + 1, 6 * u + 1):
            if gcd(u, v) != 1:
                continue
            events = orbit(u, v, 5)
            totals = [x + y for x, y in zip(totals, events)]
            cases += 1
    for scale in (10, 100, 1000, 10000):
        for offset in (-1, 1):
            orbit(2 * scale, 7 * scale + offset, 4)
    require(min(totals) > 0, "calibration did not exercise all branches")
    witness = flat(1009, 50, 1, 1)
    print(json.dumps({"cases": cases, "counts": totals, "witness": witness}, sort_keys=True))
    for sign in (-1, 1):
        for length in (1, 2, 8, 50, 100):
            flat(1009, length, sign, sign)
    print("rounded checks =", rounded_checks())
    print("first relative jump = 1/1009 ~ %.9f, margin below 1/2 = 1007/2018 ~ %.9f" %
          (float(Fraction(1, 1009)), float(Fraction(1007, 2018))))
    file = Path(__file__)
    manifest = {"script": file.name, "script_sha256": sha256(file.read_bytes()).hexdigest(),
                "constants": {"cases": cases, "start": witness["start"], "steps": witness["length"]}}
    if "--constants" in sys.argv:
        file.with_name("constants.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
