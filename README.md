# Sharp bounds and inverse fibers for OEIS A381803

The **non-squarefree fiber (no size cutoff)** contains **exactly 11** moduli at defect **16,799** and **at least 34** at defect **720,719,999**. The proof splits each fiber along a cubic boundary. At the smaller defect it classifies both sides. At the larger defect it counts the outer part exactly and certifies nineteen distinct inner moduli.

[Challenge.lean](Challenge.lean) states the results using only Mathlib. [Solution.lean](Solution.lean) proves them independently of that module. All theorem names below are in the namespace `A381803`.

## The count

Let $H_n$ be the residues of products of primes dividing $n$. Factors may repeat and the empty product is $1$. The defect is

$$D(n)=\#\{0\le r<n:\gcd(r,n)>1,\ r\notin H_n\}.$$

This is [OEIS A381803](https://oeis.org/A381803) for $n>0$. The Lean definition takes the cardinality of a set of representatives and quantifies over finite multisets. The range is empty at zero, so $D(0)=0$. In Lean zero is non-squarefree, so `0 ∈ fiber 0` and `0 ∈ inner 0`. Neither positive defect considered here includes zero. For example $H_{12}=\{0,1,2,3,4,6,8,9\}$ and the only missing nonunit is $10$.

Write $x=D(n)+2$ and $\rho=n/x^2$. Say $a$ is **full** modulo $m$ when $\operatorname{ord}_m(a)=\varphi(m)$, using `orderOf (a : ZMod m)` in Lean. Below, $p,q$ are primes. All envelope statements assume $n>0$ and $n$ non-squarefree.

## Theorem guide

| Result | Bound and rigidity |
|---|---|
| `quadratic` | $\rho\le 2$, with equality precisely at $2p^2$ for $p>2$ and $2$ full modulo $p^2$. The points with $\rho\ge1$ are this family, $12$, and the prime squares. Exactly the prime squares have $\rho=1$. |
| `gap` | Below $1$, $\rho\le25/27$ with equality exactly at $75$. |
| `bands` | $\rho\ge3/4$ precisely on the preceding $\rho\ge1$ families, $8$, $54$, and $3p^2$ with $p>3$ and $3$ full modulo $p^2$. Otherwise $\rho\le5/9$, with equality exactly at $20,45$. |
| `residual_quadratic` | On $R$, $\rho\le8/9$ with equality exactly at $8$. Removing $8$ gives $\rho\le27/32$ with equality exactly at $54$. |
| `cubic` | On $R$, $n^2\le4(D(n)+3)^3$. The equality family $T$ consists of $2p^3$ with $p>2$ and $2$ full modulo $p^3$. Every other point satisfies $n^2<4x^3$. |
| `second_cubic` | On $R^*\setminus\{162\}$, $8n^2\le9(D(n)+4)^3$. Equality holds exactly at $3p^3$ for $p>3$, $p\equiv2\pmod3$, and $3$ full modulo $p^3$. |
| `uniform_shift`, `endpoints` | The least natural shift replacing $4$ in this last inequality on all of $R^*$ is $6$. In particular $D(162)=23$. The equality cases include $D(54)=6$ and $D(375)=46$ for the respective cubic bounds. |

Here $R$ removes the prime squares and **every** $qp^2$ with $q\ne p$ and $q$ full modulo $p^2$. Then $R^*=R\setminus T$. Full order in the second cubic equality case is required modulo $p^3$ even when $p\equiv 2\pmod3$.

## Where the equality conditions come from

If $p^2$ divides $n=pm$, the gcd-$p$ class gives $x\ge\varphi(m)+1$. Starting at $m=p$, the proof in [SpectrumEnvelope](Defect/SpectrumEnvelope.lean) tracks the number of units while multiplying $m$ by primes. An existing prime $r$ supplies $r$ lifts per unit, and a new prime supplies $r-1$. Taking a possible new factor $2$ first leaves just $m=2p$ with $p$ odd as a candidate for $pm=2x^2$. Here equality requires the gcd-$2$ class to be completely covered by powers of $2$ modulo $p^2$.

For distinct primes $p,q$, put $j=\operatorname{ord}_q(p)$ and $o_i=\operatorname{ord}_{p^i}(q)$. Counting the classes for $qp^3$ gives

$$D(qp^3)=(q-1)p^2-2-j+\sum_{i=1}^3(\varphi(p^i)-o_i).$$

For $q=2$ this is at least $p^2-3$. For $q=3$ and $p>3$ it is at least $2p^2-4$, with the latter minimum requiring $j=2$. Full order modulo $p^3$ forces full order at the lower powers. These are the two cubic equality mechanisms. [Global](Defect/Global.lean) and [Second](Defect/Second.lean) control the remaining factorizations by splitting at the least prime divisor. The proofs need no infinitude hypothesis on primitive roots.

## Inverse fibers

The **non-squarefree fiber (no size cutoff)** is defined in Lean by

```lean
def fiber (d : ℕ) : Set ℕ := {n | ¬Squarefree n ∧ D n = d}
```

Excluding squarefree moduli matters. For example, the squarefree number $67198=2\cdot33599$ also satisfies $D(67198)=16799$ and lies outside this set. Indeed, for an odd prime $p$ the reachable even nonzero residues modulo $2p$ are the powers of $2$, with $\operatorname{ord}_p(2)$ distinct values. Both $0$ and $p$ are reached. At $p=33599$ the order is $16799$, giving $33598-16799=16799$ missing nonunits.

The outer part satisfies $4(d+2)^3\le n^2$. The strict reverse inequality defines the inner part. This split keeps every element.

| Defect | Outer count | Inner count | Non-squarefree fiber (no size cutoff) | Theorem |
|---:|---:|---:|---:|---|
| 16,799 | 4 | 7 | 11 | `fiber_16799` |
| 720,719,999 | 15 | ≥ 19 | ≥ 34 | `fiber_720719999` |

`outer_counts` also proves that the largest outer modulus at the larger defect is $720720001^2=519437319841440001$. The quadratic bound ensures finiteness, so adding the two disjoint counts gives an ordinary finite cardinality.

### How the inner proof works

At defect 16,799, `inner_witnesses` identifies the inner set as
`{28960, 78475, 303739, 505441, 707701, 1214881, 4123751}`.
[Exact16799](Defect/Exact16799.lean) proves completeness by three cases.

1. [Prime powers](Defect/Case1_16799.lean) satisfy $D(p^a)+a=p^{a-1}$ for $a\ge2$. No prime power occurs in the inner set. For $a=2$ the equation would require $p=16801=53\cdot317$, which is composite.
2. [Products of the form $p^a q$](Defect/Case2_16799.lean), with distinct primes and $a\ge2$, contribute the last five entries. The proof uses multiplicative orders, divisibility and certified finite checks.
3. [All remaining cases](Defect/Case3_16799.lean) contribute $28960$ and $78475$. [Structural bounds](Defect/Case3Core.lean) allow at most one prime above 127, with exponent one. [Enumeration](Defect/Case3Enum.lean) covers every possible factorization. Lean checks [the resulting lists](Defect/Case3EnumData.lean) and verifies certificates for [1,518 smooth candidates](Defect/Case3CertQ1.lean) and [2,327 extensions by a larger prime](Defect/Case3CertQgt.lean). [Witness certificates](Defect/Witnesses16799.lean) check generation and closure of the two surviving residue sets.

At defect 720,719,999, `inner_witnesses` proves inclusion of a set of size 19. In addition to seventeen full-order rays, [Witnesses720M](Defect/Witnesses720M.lean) verifies
$1378475156=2^2\cdot19\cdot311\cdot58321$ and
$133970916977=227^2\cdot1289\cdot2017$.
[Strata](Defect/Strata.lean) counts missing residues separately in each gcd class. Matching upper and lower bounds on the number reached certify each defect.

### Why the outer search is finite

In a gcd class $e>1$ with $n=em$, a representative is $eu$ with $u$ a unit modulo $m$. After dividing out $e$, an allowed product can only use primes dividing $e$ but absent from $m$. If there are none, exactly one unit is reached. A proper cyclic subgroup misses at least half of the units, by translating it by one omitted unit. The proofs combine disjoint classes with bounds obtained by lifting units through prime factors. For example at $6p^2$ with $p\ge5$, the gcd-$p$ class contributes $2p-3$. The gcd-$2$ class adds at least $p(p-1)$ because the units modulo $3p^2$ are noncyclic.

The cubic theorem leaves three possibilities in the outer cone. A prime square requires $p=d+2$. A double cube in $T$ requires $p^2=d+3$. In the remaining case $n=qp^2$ with $q$ full modulo $p^2$, the gcd-$p$ and gcd-$p^2$ contributions are $\varphi(pq)-1$ and $q-1-k$, where $k=\operatorname{ord}_q(p)$. Full order covers the other nonunit classes. Thus `ray_formula` gives

$$d+1+k=p(q-1).$$

Since $k$ divides $q-1$, write $d+1=kt$, $t+1=pj$, and $q=kj+1$. The cone also forces $p^2\ge d+2$ by combining $pq\le2(d+2)$ with $4(d+2)^3\le n^2$. [Match.lean](Defect/Match.lean) proves the factor splits and pruning steps for this enumeration. [SmallCover](Defect/SmallCover.lean) and [LargeStart](Defect/LargeStart.lean) through [LargeFinish](Defect/LargeFinish.lean) give the two exhaustive upper bounds. [OuterWitnesses](Defect/OuterWitnesses.lean) proves attainment by distinct moduli.

The same order formula works below the cutoff. For example $p=71$ and $q=10296001$ give orders $4970$ modulo $71^2$ for $q$ and $10296000$ modulo $q$ for $71$. Then $D(51902141041)=720719999$. [Inner.lean](Defect/Inner.lean) certifies the extra rows using Lucas primality proofs and modular squaring chains. [Fibers.lean](Defect/Fibers.lean) converts the two counts and the strict inequalities to set statements.

### External computational search (not kernel-verified)

An external C++ branch-and-bound scan found no further inner moduli at defect 720,719,999. Exhaustiveness of those nineteen examples rests on unverified pruning in that scan. Lean proves only `34 ≤ (fiber 720719999).ncard` from the exact outer count of 15 and the 19 certified inner witnesses. No step in the proof requires the scan.

## Sources and scope

* Michael De Vlieger introduced [A381801](https://oeis.org/A381801) and [A381803](https://oeis.org/A381803). [A381803, revision 14](https://oeis.org/history?seq=A381803&v=14) gives $D(p^a)=p^{a-1}-a$ for $a\ge1$ and asks about positivity outside squarefree numbers and prime powers.
* Cole Dexter, [*A residue class for every powerful integer greater than four*](https://co-dex.io/papers/arxiv/powerful-residue-classes.pdf), Theorem 1, treats the gcd class $R=\operatorname{rad}(n)$ for powerful $n>1$. Of the residues $Ru$ with $1\le u<n/R$ and $\gcd(u,n/R)=1$, only $u=1$ is reached.
* Michael R. Eaton, [lean-proofs/prime-support](https://github.com/michaelreaton/lean-proofs/tree/8d54df696e88ac859d821111e95122620ecef7fd/prime-support), proves positivity for numbers that are neither squarefree nor prime powers, the repeated-prime witness $n-p$, gcd fiber reduction, a single-fiber totient bound, and zero-set classifications.
* Noah Puckett, [Puckett_Math](https://github.com/NoahPuckett-IO/Puckett_Math/tree/d31b71523838d10d3237135f709767e6fda4e47b/OEIS/A381803-MissingResidues), gives a lower bound by summing the disjoint contributions $\varphi(n/p)-1$ over primes $p$ whose squares divide $n$.

The proofs share the gcd-class idea with these works. The comparison here is limited to these entries, Dexter's note and the two projects. No priority claim is made.

## Verification

Use Lean 4.36.0 with the committed Mathlib revision. The build needs no generated input. The only proof placeholders are the thirteen statements in `Challenge.lean`. [Counting](Defect/Counting.lean) and [Orders](Defect/Orders.lean) link the arithmetic proofs to the literal count and multiplicative order. The local `nb` tactic constructs natural-number proof terms from inequalities.

```sh
lake exe cache get Mathlib.Algebra.Squarefree.Basic Mathlib.Data.Nat.Totient \
  Mathlib.Data.Set.Card Mathlib.Data.ZMod.Basic Mathlib.GroupTheory.OrderOfElement \
  Mathlib.Data.Nat.Choose.Sum Mathlib.Data.Nat.Factorization.Basic \
  Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset \
  Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
lake --wfail build
lake env lean scripts/Audit.lean
lake env leanchecker --fresh -v Solution
lake comparator --paranoid
```

To replay the local modules individually, run `lake env bash -c 'set -e; for f in Defect/*.lean; do m=${f%.lean}; leanchecker -v "${m/\//.}"; done'`. The root `Defect.lean` imports `Defect.Exact16799`, which includes all fourteen modules for the inner counts.

The audit includes internal declarations and allows only `propext`, `Classical.choice`, and `Quot.sound`. For an explicit con-ron and nanoda run, use `scripts/verify-comparator.sh`. On an idle disposable checkout, `python3 scripts/test-tampering.py` tests six statement changes, including 11 → 12, 11 → 10 and 34 → 35. It restores the original file and reruns the positive check.

Comparator normally requires Linux with working bubblewrap. On a trusted local checkout without that facility, append `--inadvisably-no-sandbox` to the Comparator or test commands. This disables process isolation. The local checks used this mode.
