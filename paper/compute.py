"""Numerical checks of the theorems for L = 3 and 2 x 2 matrices.

Standard library only, apart from a helper module in this folder that records
the numbers for the paper. A matrix is a tuple (a, b, c, d) with rows (a, b) and
(c, d). Nothing here is used in a proof.

The comparisons with the theorems and the check of the eigenvalue run only when
this file is started as a program. Its random starts have layers of norm one for
the early flow and are multiplied by TINY for the full flow. The script
figures/plot.py imports the functions and constants and runs none of the checks.
"""
import math
import random

from ouropen_emit import Emitter

L = 3
S1, S2 = 2.0, 1.0
M = (S1, 0.0, 0.0, S2)
# The single runs in figures/plot.py: the smaller entry of the aligned layers,
# the angle that turns the last layer, and the size of the small start.
ENTRY, ANGLE, SMALL = 0.3, 0.05, 0.001
# The factor for the random starts of the full flow.
TINY = 1e-6


def mul(x, y):
    return (x[0]*y[0] + x[1]*y[2], x[0]*y[1] + x[1]*y[3],
            x[2]*y[0] + x[3]*y[2], x[2]*y[1] + x[3]*y[3])


def turn(x):
    return (x[0], x[2], x[1], x[3])


def add(x, y, c=1.0):
    return tuple(a + c*b for a, b in zip(x, y))


def size(x):
    return math.sqrt(sum(a*a for a in x))


def split(x):
    """Write x as a sum of two scaled rotations or reflections."""
    e, f = (x[0] + x[3])/2, (x[2] - x[1])/2
    g, h = (x[0] - x[3])/2, (x[2] + x[1])/2
    return e, f, g, h, math.hypot(e, f), math.hypot(g, h)


def singular(x):
    *_, r, s = split(x)
    return r + s, abs(r - s)


def steepest(x, p):
    """The maximiser of <x, X> over the unit ball of the Schatten p-norm."""
    e, f, g, h, r, s = split(x)
    top, low = r + s, r - s
    if top == 0:
        return (0.0,)*4
    alpha = 1/(p - 1)
    ratio = abs(low)/top
    small = math.copysign(ratio**alpha, low)
    scale = (1 + ratio**(p*alpha))**(-1/p)
    a = scale*(1 + small)/2 / r if r else 0.0
    b = scale*(1 - small)/2 / s if s else 0.0
    return (a*e + b*g, b*h - a*f, a*f + b*h, a*e - b*g)


def product(w):
    return mul(w[2], mul(w[1], w[0]))


def velocity(w, p, full=False):
    r = add(M, product(w), -1.0) if full else M
    left = mul(turn(w[2]), r)
    grads = (mul(turn(w[1]), left), mul(left, turn(w[0])),
             mul(r, turn(mul(w[1], w[0]))))
    return [steepest(g, p) for g in grads]


def step(w, h, field):
    """One step of the classical Runge-Kutta method."""
    k1 = field(w)
    k2 = field([add(x, k, h/2) for x, k in zip(w, k1)])
    k3 = field([add(x, k, h/2) for x, k in zip(w, k2)])
    k4 = field([add(x, k, h) for x, k in zip(w, k3)])
    return [tuple(x[i] + h/6*(a[i] + 2*b[i] + 2*c[i] + d[i])
                  for i in range(4))
            for x, a, b, c, d in zip(w, k1, k2, k3, k4)]


def start(rng, p):
    """A random tuple whose layers have Schatten p-norm one."""
    out = []
    for _ in range(L):
        x = tuple(rng.gauss(0, 1) for _ in range(4))
        n = sum(v**p for v in singular(x))**(1/p)
        out.append(tuple(a/n for a in x))
    return out


def early(w, p, end=18.0, h=0.05):
    """P(W)/(1 + t)^L for the early flow at log(1 + t) = end."""
    def field(z):
        return [add(v, x, -1.0) for v, x in zip(velocity(z, p), z)]
    for _ in range(round(end/h)):
        w = step(w, h, field)
    return product(w)


def full_error(w, p, eps, h=0.02):
    """Largest distance of P(W(t)) to t^L u1 v1^T at the computed times.

    These are the ends of the steps up to (s1 - s2)^(1/L). Nothing is said
    about the times between them. Also the singular values of the residual.
    """
    w = [tuple(eps*a for a in x) for x in w]
    end = math.log1p((S1 - S2)**(1/L)/eps)
    n = math.ceil(end/h)
    worst = 0.0
    for k in range(n):
        a, b = (eps*math.exp(end*j/n) for j in (k, k + 1))
        w = step(w, b - a, lambda z: velocity(z, p, True))
        worst = max(worst, size(add(product(w), ((b - eps)**L, 0, 0, 0),
                                    -1.0)))
    residual = singular(add(M, product(w), -1.0))
    return worst, residual


def eigen_error(p):
    """Finite differences of the velocity at the rank-two critical tuple."""
    lam = (L - 1)/(p - 1)
    c = (S1**(-p/(L - p)) + S2**(-p/(L - p)))**(-(L - p)/p)
    z = [(c/s)**(1/(L - p)) for s in (S1, S2)]
    base = [(z[0], 0.0, 0.0, z[1])]*L
    fixed = max(size(add(v, x, -1.0))
                for v, x in zip(velocity(base, p), base))
    # The direction that keeps the Schatten norm to first order.
    d = (z[1]**(p - 1), 0.0, 0.0, -z[0]**(p - 1))
    h = 1e-5
    up, down = (velocity([add(x, d, e) for x in base], p) for e in (h, -h))
    slope = [tuple((a - b)/(2*h) for a, b in zip(x, y))
             for x, y in zip(up, down)]
    return max(fixed, max(size(add(s, d, -lam)) for s in slope))


def track(angle, h=0.05, steps=260):
    """The first diagonal entry of P(W)/(1 + t)^3 along a run with p = 2.

    Three equal layers, multiples of diag(ENTRY, 1) of norm one. The last one
    is turned by the angle. The k-th value belongs to log(1 + t) = k*h.
    """
    n = math.hypot(ENTRY, 1)
    w = [(ENTRY/n, 0, 0, 1/n)]*3
    w[2] = mul((math.cos(angle), -math.sin(angle), math.sin(angle),
                math.cos(angle)), w[2])

    def field(z):
        return [add(v, x, -1.0) for v, x in zip(velocity(z, 2.0), z)]
    out = [product(w)[0]]
    for _ in range(steps):
        w = step(w, h, field)
        out.append(product(w)[0])
    return out


if __name__ == '__main__':
    out = Emitter()
    rng = random.Random(20261226)
    runs = 40

    worst = max(size(add(early(start(rng, 2.0), 2.0), (1, 0, 0, 0), -1.0))
                for _ in range(runs))
    out.check('p = 2: random starts end in the top direction', worst < 1e-3,
              f'{runs} random starts, log(1 + t) = 18, tolerance 1e-3')

    p = 6.0
    norm = (S1**(p/(p - L)) + S2**(p/(p - L)))**(-L/p)
    limit = tuple(norm*s**(L/(p - L)) for s in (S1, S2))
    out.check('p = 6: singular values of the limit',
              [round(x, 3) for x in limit] == [0.894, 0.447],
              'formula for P*, rounded to three digits')
    out.emit('limitone', '$0.894$')
    out.emit('limittwo', '$0.447$')
    good = []
    while len(good) < runs:
        w = start(rng, p)
        # The bound on F asks for starts near the unit spheres.
        if sum(a*b for a, b in zip(M, product(w))) > S1:
            good.append(w)
    worst = max(size(add(early(w, p), (limit[0], 0, 0, limit[1]), -1.0))
                for w in good)
    out.check('p = 6: starts with F > s1 end in rank two', worst < 1e-3,
              f'{runs} random starts with F > s1, log(1 + t) = 18, '
              'tolerance 1e-3')
    out.emit('runs', f'${runs}$')

    rows = [full_error(start(rng, 2.0), 2.0, TINY) for _ in range(10)]
    out.check('p = 2: the full flow follows the top direction',
              max(r[0] for r in rows) < 0.05,
              '10 random starts of size 1e-6, computed times up to 1, '
              'tolerance 0.05')
    out.check('p = 2: both residual values are close to s2',
              max(abs(v - S2) for r in rows for v in r[1]) < 0.05,
              'the same 10 runs at time 1, tolerance 0.05')
    print('largest errors', worst, max(r[0] for r in rows))

    out.check('eigenvalue (L - 1)/(p - 1)',
              max(eigen_error(q) for q in (1.5, 2.0, 2.5)) < 1e-6,
              'p = 1.5, 2 and 2.5, central differences, tolerance 1e-6')
    out.check('p = 2: the aligned run ends in the second direction',
              abs(track(0.0)[-1]) < 1e-3, 'log(1 + t) = 13, tolerance 1e-3')
    out.check('p = 2: the turned run ends in the first direction',
              abs(track(ANGLE)[-1] - 1) < 1e-3,
              'log(1 + t) = 13, tolerance 1e-3')
    out.emit('entry', f'${ENTRY}$', note='input_param: aligned layers')
    out.emit('angle', f'${ANGLE}$', note='input_param: turned last layer')
    out.emit('small', f'${SMALL}$', note='input_param: small start')
    out.emit('tiny', f'$10^{{{round(math.log10(TINY))}}}$',
             note='input_param: starts of the full flow')
    out.save()
