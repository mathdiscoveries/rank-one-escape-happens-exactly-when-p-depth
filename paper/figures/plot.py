"""The threshold, a weakly learned direction left behind, and a small start.

Draws the figure from single runs. The functions come from compute.py, but none
of the checks there is run here, and this script does not check the eigenvalue.
The run of the full flow starts with layers of norm SMALL, not TINY.
"""
from pathlib import Path
import random
import sys

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import compute as c

BLUE, ORANGE, INK, MUTED = '#257de0', '#f47230', '#191919', '#666666'
plt.rcParams.update({'font.size': 12, 'text.color': INK,
                     'axes.labelcolor': MUTED, 'xtick.color': MUTED,
                     'ytick.color': MUTED, 'axes.edgecolor': MUTED})
rng = random.Random(7)
fig, (left, mid, right) = plt.subplots(1, 3, figsize=(11.4, 3.3))

# Limits of the singular values of P(W(t))/t^3.
p = np.concatenate([np.linspace(3.001, 3.3, 200), np.linspace(3.3, 12, 200)])
top = (1 + 2**(-p/(p - 3)))**(-3/p)
low = top*2**(-3/(p - 3))
left.plot([1.2, 3], [1, 1], color=BLUE, linewidth=2.6)
left.plot([1.2, 3], [0, 0], color=ORANGE, linewidth=2.6)
left.plot(p, top, color=BLUE, linewidth=2.6)
left.plot(p, low, color=ORANGE, linewidth=2.6)
left.axvline(3, color=MUTED, linewidth=1, linestyle='--')
for q in (1.5, 2, 2.5, 4, 5, 6, 8, 10):
    w = c.start(rng, q)
    while q > 3 and sum(a*b for a, b in zip(c.M, c.product(w))) <= 2:
        w = c.start(rng, q)
    a, b = c.singular(c.early(w, q, end=25.0))
    left.plot([q], [a], 'o', color=BLUE, markersize=6)
    left.plot([q], [b], 'o', color=ORANGE, markersize=6)
left.text(2.8, 0.5, 'p = L', ha='right', fontsize=11, color=MUTED)
left.text(12, 0.8, 'first', color=BLUE, ha='right', fontsize=11)
left.text(12, 0.52, 'second', color=ORANGE, ha='right', fontsize=11)
left.text(12, 0.08, 'p > 3: starts with\n⟨M, P(W)⟩ > s₁', ha='right', fontsize=10,
          color=MUTED)
left.set(xlim=(1, 12.2), ylim=(-0.04, 1.08), xticks=(2, 3, 6, 9, 12),
         yticks=(0, 0.5, 1), xlabel='exponent p')
left.set_title('Singular values of lim P(W)/t³', loc='left', fontsize=12.5)


for angle, color, text, spot in (
        (0.0, ORANGE, 'aligned', (2.5e5, 0.05)),
        (c.ANGLE, BLUE, f'turned by {c.ANGLE}', (130, 0.45))):
    y = c.track(angle)
    x = np.exp(0.05*np.arange(len(y)))
    mid.plot(x, y, color=color, linewidth=2.6)
    mid.text(*spot, text, color=color, fontsize=11,
             ha='left' if angle else 'right')
mid.set(xscale='log', xlim=(1, 4e5), ylim=(-0.04, 1.08), yticks=(0, 0.5, 1),
        xlabel='time 1 + t')
mid.set_title('Share of the first direction, p = 2', loc='left',
              fontsize=12.5)

# The full flow with p = 2 from a small random start.
eps = c.SMALL
w = [tuple(eps*a for a in x) for x in c.start(rng, 2.0)]
n, times, values = 500, [0.0], [c.singular(c.product(w))]
for k in range(n):
    a, b = (eps*((1 + eps)/eps)**(j/n) for j in (k, k + 1))
    w = c.step(w, b - a, lambda z: c.velocity(z, 2.0, True))
    times.append(b - eps)
    values.append(c.singular(c.product(w)))
values = np.array(values)
right.plot(times, values[:, 0], color=BLUE, linewidth=2.6)
right.plot(times, values[:, 1], color=ORANGE, linewidth=2.6)
right.plot(np.linspace(0, 1, 12), np.linspace(0, 1, 12)**3, 'o', color=INK,
           markersize=3.5)
right.text(0.66, 0.42, 't³', ha='right', fontsize=11)
right.text(0.98, 0.07, 'second', color=ORANGE, ha='right', fontsize=11)
right.text(0.86, 0.86, 'first', color=BLUE, ha='right', fontsize=11)
right.set(xlim=(0, 1.02), ylim=(-0.04, 1.08), xticks=(0, 0.5, 1),
          yticks=(0, 0.5, 1), xlabel='time t')
right.set_title('Small start, full flow, p = 2', loc='left', fontsize=12.5)
for axis in (left, mid, right):
    axis.spines[['top', 'right']].set_visible(False)
fig.tight_layout(w_pad=1.6)
fig.savefig(HERE / 'threshold.png', dpi=300)
