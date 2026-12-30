# Erdős #243 · A rational seed equivalence and Sylvester rigidity criteria

**[Erdős #243](https://www.erdosproblems.com/243) remains open.** This Lean 4 project proves
[`E243.erdos_243_iff_seed_lock`](E243/Equivalence.lean), a bidirectional reduction of
`Erdos243.erdos_243` to a question about a single rational starting value. It also proves
several sufficient conditions for the Sylvester recurrence. Neither side of the
equivalence has been proved in full here.

Nicolas Fernando Martini · [nmartini.dev@gmail.com](mailto:nmartini.dev@gmail.com) · v0.1.0 · [Apache-2.0](LICENSE)

## From a sequence to one rational number

Let $a : \mathbb{N}\to\mathbb{N}$ be strictly increasing. Assume $a_n/a_{n-1}^2\to1$
in $\mathbb{R}$ and $\sum_n 1/a_n$ converges in $\mathbb{Q}$. Must

$$
a_n=a_{n-1}^2-a_{n-1}+1
$$

hold for all sufficiently large $n$? The [upstream statement](checks/upstream.txt)
allows $a_0=0$. Lean sets $1/0=0$, and strict increase ensures $a_n>0$ for $n>0$.
[Witnesses.lean](E243/Witnesses.lean) verifies all three assumptions for the
sequence beginning $2,3,7,43$.

The equivalent question, [`E243.SeedLock`](E243/Seed.lean), starts with any rational
$0<z_0\le 1/4$. Iterate

$$
a_n=\left\lfloor 1/z_n+3/2\right\rfloor,\qquad
z_{n+1}=z_n-1/a_n,\qquad m_n=a_n-1/z_n.
$$

**If $m_n\to1$, must some $m_n$ equal 1 exactly?**

* From the sequence conjecture to a hit, the seed generates strictly increasing
  digits. The states stay positive and shrink by more than half at each step,
  so the reciprocal series sums to $z_0$. Convergence of $m_n$ gives the square
  ratio limit. The conjectured recurrence then yields a hit by `E243.Seed.hit`.
* From a hit criterion to the sequence conjecture, take the rational tail starting
  at $n$. Eventually this tail follows the same digit rule, lies in the seed
  interval and has multiplier tending to 1. A hit makes the tail a unit fraction,
  after which the recurrence persists. This direction is `E243.Hyp.from_lock`.

## Why prime crossings matter

Write the tail **before** removing $1/a_n$ as $u_n/v_n$ in lowest terms. Put

$$
t_n=u_na_n-v_n,\quad g_n=\gcd(t_n,v_na_n),\quad
\delta_n=t_n-u_n,\quad d_n=|\delta_n|.
$$

For $n>0$, [Tail.lean](E243/Tail.lean) gives $g_nu_{n+1}=t_n$ and
$g_nv_{n+1}=v_na_n$. The multiplier is $t_n/u_n$. On a counterexample,
eventually $d_n>0$ and both $u_n$ and $x_n=\lfloor u_n/d_n\rfloor$ tend to infinity.

[`E243.Hyp.sylvester_of_fractional`](E243/Reduction.lean) rules this out if a fixed
positive integer $B$ satisfies, for all sufficiently large $n$,

$$
d_n\mid B d_{n+1},\qquad d_n\le g_n d_{n+1}.
$$

In particular, eventual $\delta_n\mid\delta_{n+1}$ alone suffices
(`E243.erdos_243_of_jump_dvd`). The signs can change.

Here is the two-crossing argument in [`E243.Chain.impossible`](E243/Chain.lean).
Write $k_n=B d_{n+1}/d_n$. Then $g_n k_n\ge B$ and
$g_n k_n x_{n+1}<B(x_n+2)$. Far enough along, $x_n$ can rise by at most one.

1. For large $L$, look from the last visit to $BL$ before the first hit of
   $(B+1)L$. Every step in that interval has $g_n k_n=B$, hence $g_n=1$ and
   $d_{n+1}=d_n$. The digits there are pairwise coprime. A repeated prime would
   divide both the next numerator and denominator. Thus a prime $p\ge L$
   enters the denominator.
2. Repeat with $2p$ in place of $L$. Until this second ascent starts, the
   contraction bound forces $g_n,k_n<p$. This keeps $p$ in the denominator
   and out of the jump magnitude, which started below $L$.
   On the ascent, $d_n$ and the remainder of $u_n$ modulo $d_n$ stay fixed.
   Visiting $p$ consecutive levels of $x_n$ makes $u_n$ run through every
   residue modulo $p$, contradicting coprimality.

A counterexample must therefore break jump divisibility infinitely often.
[Drift.lean](E243/Drift.lean) gives a simultaneous lower bound on residue sizes
at those failures. Excluding all such infinite patterns remains open.

## Further sufficient conditions

Each result below retains the three original assumptions.

* **Residues and cancellation.** [Modular.lean](E243/Modular.lean) gives
  $g_n\delta_{n+1}\equiv\delta_na_n^2\pmod{t_n}$.
  [Reduced.lean](E243/Reduced.lean) proves $g_n=\gcd(t_n,a_n^2)$ and uses
  $f_n=a_n^2/g_n$ modulo $u_{n+1}$. For example, $5/34$ gives
  $(a,t,g,u',v')=(8,6,2,3,136)$, where dropping the cancellation factor
  gives the wrong denominator residue. For fixed positive integers $B,K$,
  eventual representatives $c\equiv Bf_n\pmod{u_{n+1}}$ with
  $g_n|c|\ge B$ and $d_n|c|\le(1-1/K)u_{n+1}$ suffice. They give the exact
  equality $B\delta_{n+1}=\delta_n c$ eventually.
* **Rounded ratios.** [Rounded.lean](E243/Rounded.lean) recovers the reduced
  pair $(u_n,t_n)$ from sufficiently accurate small-denominator approximations
  involving only $a_n,a_{n+1}$. Divisibility of the resulting gaps suffices.
* **Products.** Put $r_n=a_n^2/a_{n+1}$, $\Delta r_n=r_{n+1}-r_n$,
  $P_k=\prod_{i<k}r_{s+i}$ for a fixed positive start $s$, and $x_+=\max(0,x)$.
  Suppose $\liminf P_k/k^2=0$. Any one of these bounds suffices
  — [eventually $\Delta r_n\le1/a_n$](E243/Smooth.lean),
  [$P_k(\Delta r_{s+k})_+\to0$](E243/Weighted.lean), or
  [eventually $k^2\Delta r_{s+k}\le K$](E243/Record.lean) for a fixed natural $K$.
* **Local lcm bounds.** [Weight.lean](E243/Weight.lean) defines
  $W_n=\operatorname{lcm}_{i<n}\max(1,a_i)/a_n$ and $H_n=W_n(r_n-1)_+^2$.
  If $\liminf H_n=0$, [Local.lean](E243/Local.lean) needs only that eventually
  $H_n<\eta$ implies $W_n\Delta r_n\le 1/(16v_1)$ for some fixed $\eta>0$.
  A sufficient condition using digits alone is $(W_n\Delta r_n-KH_n)_+\to0$
  for fixed $K>0$.

## Reproduce the checks

On Linux with Git, Bash, GNU coreutils, Python 3.9+ and [Elan](https://github.com/leanprover/elan),
run `./verify.sh` from a checkout. The first run needs network access to fetch Lean,
the pinned dependencies and the Mathlib cache. Lean and Mathlib are both v4.34.1.
[The manifest](lake-manifest.json) fixes the dependency commits.

1. Verify [SHA256SUMS](SHA256SUMS), then run both Python suites with planted
   errors and positive controls. Recompute the checked constants in a temporary
   directory. [Orbit checks](checks/orbit/verify.py) cover 6,300 starting pairs,
   rounded approximants and signed prefixes up to 100 steps. [Examples](checks/examples/verify.py)
   cover 1,878 coprime pairs, 11 selected orbits and bounded alternating prefixes.
   Some tests use a wider domain than the seed interval. These finite checks
   provide regression tests only. No Lean proof depends on them.
2. Build `E243` and check dependency revisions. [The audit](checks/audit.py)
   scans the 16 project files, replays all local modules with `leanchecker` and
   checks [55 selected declarations](checks/theorems.txt) for exactly the
   axioms `propext`, `Classical.choice` and `Quot.sound`.
3. The audit universally quantifies the binders in the [saved header](checks/upstream.txt)
   and asks Lean to accept the equivalence at that exact type with `E243.SeedLock`
   on the right. The header comes from [Formal Conjectures at afa871bc](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/ErdosProblems/243.lean)
   (Git blob `9b3e9574883a0fe66c1c62a648f5c3dcabec070b`). The upstream proof
   placeholder is omitted. No declaration of the open theorem is imported.

## Related work and scope

[Erdős and Straus](https://users.renyi.hu/~p_erdos/1964-19.pdf) and
[Duverney](https://www.ms.u-tokyo.ac.jp/journal/abstract/jms080206.html) give
conditional recurrence criteria. [Koizumi](https://arxiv.org/abs/2504.05933)
studies pseudo-greedy remainders. [Cook](https://github.com/wcook04/plectis-erdos/blob/main/paper/243/erdos243-reciprocal-tail-reasoning-surface.tex)
develops integer tail dynamics and crossing arguments.
[Jongsma](https://github.com/dionyziuz/erdos243-palomar) treats variation,
repulsion and cancellation. [abosch19](https://github.com/abosch19/ErdosProblems/tree/6348765402d81bcbbcf23fd1b0aef892b5ca8552/problems/243)
studies reduced records and prime persistence. The [Erdős Problem a Day report](https://erdosproblemaday.com/report/243)
already describes arbitrarily long nonzero transients. We make no priority claim
for the map, the crossing method or the finite examples.

On 30 December 2026, [Erdős Ledger](https://erdosledger.com/problems/243),
[erdosproblems.ai](https://erdosproblems.ai/problems/243),
[Erdős Problem a Day](https://erdosproblemaday.com/problem/243) and
[MathMining](https://mathmining.xyz/) listed the unrestricted problem as open.
[Palomar](https://data.palomar-registry.org/api/v1/results?q=erdos%20243),
[rate variants](https://github.com/erenciracioglu-dotcom/erdos-243-rate-variants),
[higher rates](https://github.com/113121101/erdos-243-higher-rates) and open PRs
[#6523](https://github.com/google-deepmind/formal-conjectures/pull/6523) and
[#7290](https://github.com/google-deepmind/formal-conjectures/pull/7290) describe
restricted results. The [upstream statement audit](https://github.com/BoltonBailey/formal-conjectures-ai-review/blob/main/audits/FormalConjectures/ErdosProblems/243/Erdos243-erdos_243.json)
also addresses the possible zero initial term. This survey may miss unpublished
work or results filed under other names.
