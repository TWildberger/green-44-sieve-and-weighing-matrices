/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Green's Open Problem 44 (Sub-Square-Root Large Sieve Variant) & Asymptotic Existence of Weighing Matrices (`Challenge.lean`)

*References:*
- [Gr24] B. Green, *100 Open Problems* (2024), Problem 44.
- [Er80] P. Erdős, *A survey of problems in combinatorial number theory*, Ann. Discrete Math. 6 (1980), 89–115.
- [Ea76] P. Eades, *Some asymptotic existence results for orthogonal designs*, Ars Combin. 1 (1976), 109–118.
- [GS79] A. V. Geramita and J. Seberry, *Orthogonal Designs: Quadratic Forms and Hadamard Matrices*, Lecture Notes in Pure and Applied Mathematics 45, Marcel Dekker (1979), Theorem 7.17.

Inlines `WeighingMatrix.IsWeighingMatrix` verbatim and states the two solved research problems
`Green44.green_44.variants.less_than_sqrt` (`FormalConjectures/GreensOpenProblems/44.lean`) and
`WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic`
(`FormalConjectures/Wikipedia/WeighingMatrix.lean`) from `google-deepmind/formal-conjectures`
commit `e59248cf36535a88c7294aab38b7e07d6efa4d07` over stock Mathlib `v4.36.0`.
-/

@[expose] public section

namespace Green44

open scoped Nat

/-- The answer is affirmative if the primes are all less than $N^{1/2}$, by the large sieve. [Gr24] -/
theorem green_44.variants.less_than_sqrt :
    ∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
      let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
      (∀ i, (p i).Prime) →
      StrictMono p →
      (p 999) ^ 2 < N →
      (∀ i, (A i).card = (p i) / 2) →
      10 * remaining.card ≤ N := by
  sorry

end Green44

namespace WeighingMatrix

/-- `W` is a **weighing matrix** $W(n, w)$ of order $n$ and weight $w$ if its entries lie in
$\{-1, 0, 1\}$ and $W W^{\mathsf{T}} = w I_n$.

At $n = 0$, `Matrix (Fin 0) (Fin 0) ℤ` is a subsingleton, so the empty matrix trivially satisfies
`IsWeighingMatrix (n := 0) w 0` for every $w$; existence statements below restrict to $n \ge 1$. -/
def IsWeighingMatrix {n : ℕ} (w : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    W * W.transpose = (w : ℤ) • 1

/--
**Asymptotic existence of weighing matrices** (Eades [Ea76]; Geramita–Seberry [GS79], Thm. 7.17):
for every fixed weight $w$, a weighing matrix $W(4m, w)$ exists for all sufficiently large multiples
$4m$.
-/
theorem weighing_matrix_conjecture.variants.asymptotic (w : ℕ) :
    ∀ᶠ m in Filter.atTop, ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  sorry

end WeighingMatrix
