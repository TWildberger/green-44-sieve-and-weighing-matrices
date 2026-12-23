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
import Green44Proofs
import WeighingMatrixProofs

/-!
# Green's Open Problem 44 (Sub-Square-Root Variant) & Asymptotic Weighing Matrices: Solution (`Solution.lean`)

Matches `Challenge.lean` declaration-for-declaration and discharges
`Green44.green_44.variants.less_than_sqrt` via `Green44Proofs` and
`WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic` via `WeighingMatrixProofs`.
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
  exact Green44Proofs.less_than_sqrt_proof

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
  exact WeighingMatrixProofs.asymptotic_proof w

end WeighingMatrix
