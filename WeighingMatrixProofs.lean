/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Constructive Proof of Asymptotic Existence of Weighing Matrices (`WeighingMatrixProofs.lean`)

Proves Eades's (1976) / Geramita–Seberry's (1979, Theorem 7.17) asymptotic existence theorem
`WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic`: for every fixed weight `w : ℕ`,
there exists a weighing matrix `W(4 * m, w)` for all sufficiently large `m : ℕ`.
-/

@[expose] public section

namespace WeighingMatrixProofs

open scoped BigOperators Matrix

/-- Type-polymorphic weighing matrix predicate on any finite index type `α`. -/
def IsWM {α : Type*} [Fintype α] [DecidableEq α] (w : ℕ) (W : Matrix α α ℤ) : Prop :=
  (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    W * W.transpose = (w : ℤ) • (1 : Matrix α α ℤ)

/-- Symmetric weighing matrix predicate. -/
def IsSymWM {α : Type*} [Fintype α] [DecidableEq α] (w : ℕ) (W : Matrix α α ℤ) : Prop :=
  IsWM w W ∧ W.transpose = W

private lemma entry_neg {x : ℤ} (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    -x = -1 ∨ -x = 0 ∨ -x = 1 := by
  rcases hx with rfl | rfl | rfl <;> decide

private lemma entry_mul {x y : ℤ}
    (hx : x = -1 ∨ x = 0 ∨ x = 1) (hy : y = -1 ∨ y = 0 ∨ y = 1) :
    x * y = -1 ∨ x * y = 0 ∨ x * y = 1 := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

private lemma one_entry {α : Type*} [DecidableEq α] (i j : α) :
    (1 : Matrix α α ℤ) i j = -1 ∨ (1 : Matrix α α ℤ) i j = 0 ∨ (1 : Matrix α α ℤ) i j = 1 := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma IsWM.reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {w : ℕ} {W : Matrix α α ℤ} (e : α ≃ β) (hW : IsWM w W) :
    IsWM w (Matrix.reindex e e W) := by
  refine ⟨fun i j => hW.1 (e.symm i) (e.symm j), ?_⟩
  ext i j
  have hmul := congrArg (fun M => M (e.symm i) (e.symm j)) hW.2
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hmul ⊢
  rw [← e.symm.sum_comp (fun k => W (e.symm i) k * W (e.symm j) k)] at hmul
  simpa [Equiv.symm_apply_eq] using hmul

private lemma IsSymWM.reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {w : ℕ} {W : Matrix α α ℤ} (e : α ≃ β) (hW : IsSymWM w W) :
    IsSymWM w (Matrix.reindex e e W) := by
  refine ⟨hW.1.reindex e, ?_⟩
  ext i j
  have hs := congrArg (fun M => M (e.symm i) (e.symm j)) hW.2
  simpa [Matrix.transpose_apply] using hs

/-- Over `ℤ`, `W * W^T = w • 1` implies `W^T * W = w • 1`. -/
private lemma transpose_mul_self_of_isWM {α : Type*} [Fintype α] [DecidableEq α]
    {w : ℕ} {W : Matrix α α ℤ} (hW : IsWM w W) :
    W.transpose * W = (w : ℤ) • (1 : Matrix α α ℤ) := by
  by_cases hw : w = 0
  · subst hw
    have hW0 : W = 0 := by
      ext i j
      have hdiag := congrArg (fun M => M i i) hW.2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Nat.cast_zero, zero_smul,
        Matrix.zero_apply] at hdiag
      have hzero_term : W i j * W i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (W i k)).mp hdiag j
          (Finset.mem_univ j)
      exact mul_self_eq_zero.mp hzero_term
    simp [hW0]
  · let Wℚ : Matrix α α ℚ := W.map (Int.cast : ℤ → ℚ)
    have hcast_mul : Wℚ * Wℚ.transpose = (w : ℚ) • (1 : Matrix α α ℚ) := by
      ext i j
      have h := congrArg (fun M => (M i j : ℚ)) hW.2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h
      simpa [Wℚ, Matrix.mul_apply, Matrix.one_apply, apply_ite (Int.cast : ℤ → ℚ)] using h
    have hwq : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hw
    have hright : Wℚ * ((w : ℚ)⁻¹ • Wℚ.transpose) = 1 := by
      rw [Matrix.mul_smul, hcast_mul, smul_smul, inv_mul_cancel₀ hwq, one_smul]
    have hleft : ((w : ℚ)⁻¹ • Wℚ.transpose) * Wℚ = 1 :=
      mul_eq_one_comm.mp hright
    have hcommℚ : Wℚ.transpose * Wℚ = (w : ℚ) • (1 : Matrix α α ℚ) := by
      calc Wℚ.transpose * Wℚ
          = (w : ℚ) • (((w : ℚ)⁻¹ • Wℚ.transpose) * Wℚ) := by
              rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hwq, one_smul]
        _ = (w : ℚ) • 1 := by rw [hleft]
    ext i j
    apply Int.cast_injective (α := ℚ)
    have h := congrArg (fun M => M i j) hcommℚ
    simpa [Wℚ, Matrix.mul_apply, Matrix.one_apply, apply_ite (Int.cast : ℤ → ℚ)] using h

/-- Direct sum `W(n₁, w) ⊕ W(n₂, w) = W(n₁ + n₂, w)`. -/
private lemma IsWM.directSum {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {w : ℕ} {W₁ : Matrix α α ℤ} {W₂ : Matrix β β ℤ}
    (h₁ : IsWM w W₁) (h₂ : IsWM w W₂) :
    IsWM w (Matrix.fromBlocks W₁ 0 0 W₂) := by
  refine ⟨fun i j => ?_, ?_⟩
  · cases i <;> cases j
    · exact h₁.1 _ _
    · exact .inr (.inl rfl)
    · exact .inr (.inl rfl)
    · exact h₂.1 _ _
  · rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      h₁.2, h₂.2]
    ext (i₁ | i₂) (j₁ | j₂) <;>
      simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
        smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_zero]

/-- Weight-increment doubling `W(n, w) ↦ W(2n, w + 1)` via `fromBlocks W 1 (-1) W^T`. -/
private lemma IsWM.succWeightDouble {α : Type*} [Fintype α] [DecidableEq α]
    {w : ℕ} {W : Matrix α α ℤ} (hW : IsWM w W) :
    IsWM (w + 1) (Matrix.fromBlocks W 1 (-1) W.transpose) := by
  have hWtW := transpose_mul_self_of_isWM hW
  refine ⟨fun i j => ?_, ?_⟩
  · cases i <;> cases j
    · exact hW.1 _ _
    · exact one_entry _ _
    · exact entry_neg (one_entry _ _)
    · exact hW.1 _ _
  · rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_one, Matrix.transpose_neg, Matrix.transpose_transpose,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, hW.2, hWtW]
    have hdiag1 : (w : ℤ) • (1 : Matrix α α ℤ) + 1 = ((w + 1 : ℕ) : ℤ) • (1 : Matrix α α ℤ) := by
      push_cast; rw [add_smul, one_smul]
    have hdiag2 : (1 : Matrix α α ℤ) + (w : ℤ) • (1 : Matrix α α ℤ) =
        ((w + 1 : ℕ) : ℤ) • (1 : Matrix α α ℤ) := by
      rw [add_comm, hdiag1]
    simp only [neg_add_cancel, hdiag1, hdiag2]
    ext (i₁ | i₂) (j₁ | j₂) <;>
      simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
        smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_zero]

/-- Power-of-two existence: for every `w : ℕ`, there exists `W(4 * 2^w, w)`. -/
private lemma exists_pow2_wm :
    ∀ w : ℕ, ∃ W : Matrix (Fin (4 * 2 ^ w)) (Fin (4 * 2 ^ w)) ℤ, IsWM w W
  | 0 => ⟨0, fun _ _ => .inr (.inl rfl), by simp⟩
  | w + 1 => by
      obtain ⟨W, hW⟩ := exists_pow2_wm w
      have hcard : Fintype.card (Fin (4 * 2 ^ w) ⊕ Fin (4 * 2 ^ w)) = 4 * 2 ^ (w + 1) := by
        rw [Fintype.card_sum, Fintype.card_fin]
        ring
      let e := Fintype.equivFinOfCardEq hcard
      exact ⟨Matrix.reindex e e (Matrix.fromBlocks W 1 (-1) W.transpose),
        (hW.succWeightDouble).reindex e⟩

/-- Tensor product of two matrices. -/
def tensorMatrix {α β : Type*} (W₁ : Matrix α α ℤ) (W₂ : Matrix β β ℤ) :
    Matrix (α × β) (α × β) ℤ :=
  fun i j => W₁ i.1 j.1 * W₂ i.2 j.2

private lemma tensorMatrix_mul {α β : Type*} [Fintype α] [Fintype β]
    (P₁ Q₁ : Matrix α α ℤ) (P₂ Q₂ : Matrix β β ℤ) :
    tensorMatrix P₁ P₂ * tensorMatrix Q₁ Q₂ = tensorMatrix (P₁ * Q₁) (P₂ * Q₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, tensorMatrix]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ k₁ : α,
      ∑ k₂ : β, (P₁ i₁ k₁ * P₂ i₂ k₂) * (Q₁ k₁ j₁ * Q₂ k₂ j₂) =
        (P₁ i₁ k₁ * Q₁ k₁ j₁) * ∑ k₂ : β, P₂ i₂ k₂ * Q₂ k₂ j₂ := by
    intro k₁
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₂ _ => by ring
  simp_rw [hinner, ← Finset.sum_mul]

private lemma IsSymWM.tensor {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {w₁ w₂ : ℕ} {W₁ : Matrix α α ℤ} {W₂ : Matrix β β ℤ}
    (h₁ : IsSymWM w₁ W₁) (h₂ : IsSymWM w₂ W₂) :
    IsSymWM (w₁ * w₂) (tensorMatrix W₁ W₂) := by
  have htrans : (tensorMatrix W₁ W₂).transpose = tensorMatrix W₁ W₂ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have hs1 := congrArg (fun M => M i₁ j₁) h₁.2
    have hs2 := congrArg (fun M => M i₂ j₂) h₂.2
    simp only [Matrix.transpose_apply, tensorMatrix] at hs1 hs2 ⊢
    rw [hs1, hs2]
  refine ⟨⟨fun i j => entry_mul (h₁.1.1 i.1 j.1) (h₂.1.1 i.2 j.2), ?_⟩, htrans⟩
  rw [htrans, tensorMatrix_mul]
  have h1sq : W₁ * W₁ = (w₁ : ℤ) • 1 := by simpa [h₁.2] using h₁.1.2
  have h2sq : W₂ * W₂ = (w₂ : ℤ) • 1 := by simpa [h₂.2] using h₂.1.2
  rw [h1sq, h2sq]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases c1 : i₁ = j₁ <;> by_cases c2 : i₂ = j₂ <;>
    simp [tensorMatrix, Prod.mk.injEq, c1, c2, Nat.cast_mul]

/-- Base `p = 2`: explicit `7 × 7` symmetric Fano-complement weighing matrix `W(7, 4)`. -/
def fanoRow : Fin 7 → ℤ
  | 0 => -1
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => 1
  | 6 => 1

def fanoWM : Matrix (Fin 7) (Fin 7) ℤ :=
  fun i j => fanoRow ⟨(i.1 + j.1) % 7, Nat.mod_lt _ (by decide)⟩

private lemma isSymWM_two : IsSymWM 4 fanoWM := by
  refine ⟨⟨fun i j => ?_, ?_⟩, ?_⟩
  · fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- Canonical echelon index set for `PG(2, p)`: `p^2 + p + 1` points. -/
abbrev PG2Idx (p : ℕ) : Type :=
  (ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit

def pg2Vec {p : ℕ} : PG2Idx p → (Fin 3 → ZMod p)
  | .inl (a, b) => ![1, a, b]
  | .inr (.inl c) => ![0, 1, c]
  | .inr (.inr ()) => ![0, 0, 1]

def dot3 {p : ℕ} (u v : Fin 3 → ZMod p) : ZMod p :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def pg2Matrix (p : ℕ) [Fact p.Prime] : Matrix (PG2Idx p) (PG2Idx p) ℤ :=
  fun u v => quadraticChar (ZMod p) (dot3 (pg2Vec u) (pg2Vec v))

private lemma qchar_entry {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    quadraticChar (ZMod p) x = -1 ∨ quadraticChar (ZMod p) x = 0 ∨ quadraticChar (ZMod p) x = 1 := by
  rw [quadraticChar_apply, quadraticCharFun]
  split_ifs <;> simp

private lemma qchar_unit_sq {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    quadraticChar (ZMod p) (u : ZMod p) * quadraticChar (ZMod p) (u : ZMod p) = 1 := by
  have hu : (u : ZMod p) ≠ 0 := u.ne_zero
  rw [quadraticChar_apply, quadraticCharFun]
  simp only [hu, ↓reduceIte]
  split_ifs <;> norm_num

/-- Explicit bijection `(ZMod p)ˣ × PG2Idx p ≃ { x : Fin 3 → ZMod p // x ≠ 0 }`. -/
noncomputable def pg2RayEquiv (p : ℕ) [Fact p.Prime] :
    (ZMod p)ˣ × PG2Idx p ≃ { x : Fin 3 → ZMod p // x ≠ 0 } where
  toFun := fun ⟨u, pt⟩ =>
    ⟨fun k => (u : ZMod p) * pg2Vec pt k, by
      intro hzero
      cases pt with
      | inl ab =>
          have h0 := congrFun hzero 0
          simp [pg2Vec] at h0
      | inr rest =>
          cases rest with
          | inl c =>
              have h1 := congrFun hzero 1
              simp [pg2Vec] at h1
          | inr _ =>
              have h2 := congrFun hzero 2
              simp [pg2Vec] at h2⟩
  invFun := fun ⟨x, hx⟩ =>
    if h0 : x 0 = 0 then
      if h1 : x 1 = 0 then
        have h2 : x 2 ≠ 0 := by
          intro h20
          apply hx
          ext k; fin_cases k <;> simp_all
        (Units.mk0 (x 2) h2, .inr (.inr ()))
      else
        (Units.mk0 (x 1) h1, .inr (.inl ((x 1)⁻¹ * x 2)))
    else
      (Units.mk0 (x 0) h0, .inl ((x 0)⁻¹ * x 1, (x 0)⁻¹ * x 2))
  left_inv := by
    rintro ⟨u, pt⟩
    have hu : (u : ZMod p) ≠ 0 := u.ne_zero
    dsimp only
    cases pt with
    | inl ab =>
        rcases ab with ⟨a, b⟩
        split_ifs with h0 h1
        · simp [pg2Vec, hu] at h0
        · simp [pg2Vec, hu] at h0
        · ext
          · simp [pg2Vec]
          · dsimp [pg2Vec]
            simp only [mul_one, inv_mul_cancel_left₀ hu]
    | inr rest =>
        cases rest with
        | inl c =>
            split_ifs with h0 h1
            · simp [pg2Vec, hu] at h1
            · ext
              · simp [pg2Vec]
              · dsimp [pg2Vec]
                congr 2
                change ((u : ZMod p) * 1)⁻¹ * ((u : ZMod p) * c) = c
                rw [mul_one, inv_mul_cancel_left₀ hu]
            · simp [pg2Vec] at h0
        | inr u0 =>
            cases u0
            split_ifs with h0 h1
            · ext <;> simp [pg2Vec]
            · simp [pg2Vec] at h1
            · simp [pg2Vec] at h0
  right_inv := by
    rintro ⟨x, hx⟩
    dsimp only
    split_ifs with h0 h1
    · ext k; fin_cases k <;> simp [pg2Vec, h0, h1]
    · ext k; fin_cases k <;> simp [pg2Vec, h0, mul_inv_cancel_left₀ h1]
    · ext k; fin_cases k <;> simp [pg2Vec, mul_inv_cancel_left₀ h0]

private lemma sum_qchar_sq {p : ℕ} [Fact p.Prime] :
    ∑ a : ZMod p, quadraticChar (ZMod p) a * quadraticChar (ZMod p) a = (p : ℤ) - 1 := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  have h0_val : quadraticChar (ZMod p) 0 = 0 := by
    rw [quadraticChar_apply, quadraticCharFun_zero]
  rw [h0_val, mul_zero, zero_add]
  have h1 : ∀ a ∈ Finset.univ.erase (0 : ZMod p),
      quadraticChar (ZMod p) a * quadraticChar (ZMod p) a = 1 := by
    intro a ha
    exact qchar_unit_sq (Units.mk0 a (Finset.ne_of_mem_erase ha))
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  omega

/-- Coordinate triple equivalence `(Fin 3 → ZMod p) ≃ ZMod p × ZMod p × ZMod p`. -/
def fin3Equiv (p : ℕ) : (Fin 3 → ZMod p) ≃ ZMod p × ZMod p × ZMod p where
  toFun x := (x 0, x 1, x 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv x := by ext k; fin_cases k <;> rfl
  right_inv _ := rfl

@[simp]
private lemma fin3Equiv_symm_apply {p : ℕ} (t : ZMod p × ZMod p × ZMod p) :
    (fin3Equiv p).symm t = ![t.1, t.2.1, t.2.2] := rfl

private lemma sum_one_coord_sq {p : ℕ} [Fact p.Prime]
    (e : ZMod p × ZMod p × ZMod p ≃ ZMod p × ZMod p × ZMod p) :
    ∑ t : ZMod p × ZMod p × ZMod p,
      quadraticChar (ZMod p) (e t).1 * quadraticChar (ZMod p) (e t).1 =
      ((p : ℤ) - 1) * ((p ^ 2 : ℕ) : ℤ) := by
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  rw [← Finset.mul_sum, sum_qchar_sq]
  push_cast
  ring

private lemma sum_full_space_diag {p : ℕ} [Fact p.Prime] (u : PG2Idx p) :
    ∑ x : Fin 3 → ZMod p,
      quadraticChar (ZMod p) (dot3 (pg2Vec u) x) *
        quadraticChar (ZMod p) (dot3 (pg2Vec u) x) =
      ((p : ℤ) - 1) * ((p ^ 2 : ℕ) : ℤ) := by
  rw [← (fin3Equiv p).symm.sum_comp]
  cases u with
  | inl ab =>
      rcases ab with ⟨a, b⟩
      let e : ZMod p × ZMod p × ZMod p ≃ ZMod p × ZMod p × ZMod p :=
        { toFun := fun ⟨x₀, x₁, x₂⟩ => (x₀ + a * x₁ + b * x₂, x₁, x₂)
          invFun := fun ⟨z₀, x₁, x₂⟩ => (z₀ - a * x₁ - b * x₂, x₁, x₂)
          left_inv := fun ⟨_, _, _⟩ => by simp; ring
          right_inv := fun ⟨_, _, _⟩ => by simp; ring }
      have hrew : ∀ t : ZMod p × ZMod p × ZMod p,
          dot3 (pg2Vec (.inl (a, b))) ((fin3Equiv p).symm t) = (e t).1 := by
        rintro ⟨x₀, x₁, x₂⟩; simp [dot3, pg2Vec, e]
      simp_rw [hrew]
      exact sum_one_coord_sq e
  | inr rest =>
      cases rest with
      | inl c =>
          let e : ZMod p × ZMod p × ZMod p ≃ ZMod p × ZMod p × ZMod p :=
            { toFun := fun ⟨x₀, x₁, x₂⟩ => (x₁ + c * x₂, x₀, x₂)
              invFun := fun ⟨z₀, x₀, x₂⟩ => (x₀, z₀ - c * x₂, x₂)
              left_inv := fun ⟨_, _, _⟩ => by simp
              right_inv := fun ⟨_, _, _⟩ => by simp }
          have hrew : ∀ t : ZMod p × ZMod p × ZMod p,
              dot3 (pg2Vec (.inr (.inl c))) ((fin3Equiv p).symm t) = (e t).1 := by
            rintro ⟨x₀, x₁, x₂⟩; simp [dot3, pg2Vec, e]
          simp_rw [hrew]
          exact sum_one_coord_sq e
      | inr u0 =>
          cases u0
          let e : ZMod p × ZMod p × ZMod p ≃ ZMod p × ZMod p × ZMod p :=
            { toFun := fun ⟨x₀, x₁, x₂⟩ => (x₂, x₀, x₁)
              invFun := fun ⟨z₀, x₀, x₁⟩ => (x₀, x₁, z₀)
              left_inv := fun ⟨_, _, _⟩ => rfl
              right_inv := fun ⟨_, _, _⟩ => rfl }
          have hrew : ∀ t : ZMod p × ZMod p × ZMod p,
              dot3 (pg2Vec (.inr (.inr ()))) ((fin3Equiv p).symm t) = (e t).1 := by
            rintro ⟨x₀, x₁, x₂⟩; simp [dot3, pg2Vec, e]
          simp_rw [hrew]
          exact sum_one_coord_sq e

/-- Any two linearly independent functional coordinates mapping `ZMod p^3 ≃ ZMod p^3` vanish under `χ`. -/
private lemma sum_two_coords_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (e : ZMod p × ZMod p × ZMod p ≃ ZMod p × ZMod p × ZMod p) :
    ∑ t : ZMod p × ZMod p × ZMod p,
      quadraticChar (ZMod p) (e t).1 * quadraticChar (ZMod p) (e t).2.1 = 0 := by
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp2
  have hsum0 : ∑ z : ZMod p, quadraticChar (ZMod p) z = 0 :=
    quadraticChar_sum_zero hrc
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hinner : ∀ z₀ : ZMod p,
      ∑ z₁ : ZMod p, (p : ℤ) * (quadraticChar (ZMod p) z₀ * quadraticChar (ZMod p) z₁) = 0 := by
    intro z₀
    have : (∑ z₁ : ZMod p, (p : ℤ) * (quadraticChar (ZMod p) z₀ * quadraticChar (ZMod p) z₁)) =
        ((p : ℤ) * quadraticChar (ZMod p) z₀) * ∑ z₁ : ZMod p, quadraticChar (ZMod p) z₁ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z₁ _ => by ring
    rw [this, hsum0, mul_zero]
  exact Finset.sum_eq_zero fun z₀ _ => hinner z₀

private lemma sum_full_space_offdiag {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (u v : PG2Idx p) (huv : u ≠ v) :
    ∑ x : Fin 3 → ZMod p,
      quadraticChar (ZMod p) (dot3 (pg2Vec u) x) *
        quadraticChar (ZMod p) (dot3 (pg2Vec v) x) = 0 := by
  rw [← (fin3Equiv p).symm.sum_comp]
  suffices hgen : ∀ u' v' : PG2Idx p, u' ≠ v' →
      ∑ t : ZMod p × ZMod p × ZMod p,
        quadraticChar (ZMod p) (dot3 (pg2Vec u') ((fin3Equiv p).symm t)) *
          quadraticChar (ZMod p) (dot3 (pg2Vec v') ((fin3Equiv p).symm t)) = 0 from
    hgen u v huv
  intro u' v' hne
  cases u' with
  | inl ab₁ =>
      rcases ab₁ with ⟨a₁, b₁⟩
      cases v' with
      | inl ab₂ =>
          rcases ab₂ with ⟨a₂, b₂⟩
          by_cases ha : a₁ = a₂
          · subst ha
            have hb : b₁ ≠ b₂ := fun hb0 => hne (by rw [hb0])
            have hdb : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr hb.symm
            let e : ZMod p × ZMod p × ZMod p ≃ ZMod p × ZMod p × ZMod p :=
              { toFun := fun ⟨x₀, x₁, x₂⟩ =>
                  (x₀ + a₁ * x₁ + b₁ * x₂, x₀ + a₁ * x₁ + b₂ * x₂, x₁)
                invFun := fun ⟨z₀, z₁, x₁⟩ =>
                  let x₂ := (b₂ - b₁)⁻¹ * (z₁ - z₀)
                  (z₀ - a₁ * x₁ - b₁ * x₂, x₁, x₂)
                left_inv := fun ⟨x₀, x₁, x₂⟩ => by
                  ext
                  · dsimp
                    have : (b₂ - b₁) * x₂ =
                        (x₀ + a₁ * x₁ + b₂ * x₂) - (x₀ + a₁ * x₁ + b₁ * x₂) := by ring
                    rw [← this, inv_mul_cancel_left₀ hdb]; ring
                  · rfl
                  · dsimp
                    have : (b₂ - b₁) * x₂ =
                        (x₀ + a₁ * x₁ + b₂ * x₂) - (x₀ + a₁ * x₁ + b₁ * x₂) := by ring
                    rw [← this, inv_mul_cancel_left₀ hdb]
                right_inv := fun ⟨z₀, z₁, x₁⟩ => by
                  ext
                  · dsimp; ring
                  · dsimp
                    have : z₀ - a₁ * x₁ - b₁ * ((b₂ - b₁)⁻¹ * (z₁ - z₀)) + a₁ * x₁ +
                        b₂ * ((b₂ - b₁)⁻¹ * (z₁ - z₀)) =
                      z₀ + (b₂ - b₁) * ((b₂ - b₁)⁻¹ * (z₁ - z₀)) := by ring
                    rw [this, mul_inv_cancel_left₀ hdb]; ring
                  · rfl }
            have hrew : ∀ t, dot3 (pg2Vec (.inl (a₁, b₁))) ((fin3Equiv p).symm t) = (e t).1 ∧
                dot3 (pg2Vec (.inl (a₁, b₂))) ((fin3Equiv p).symm t) = (e t).2.1 := by
              rintro ⟨x₀, x₁, x₂⟩; simp [dot3, pg2Vec, e]
            simp_rw [fun t => (hrew t).1, fun t => (hrew t).2]
            exact sum_two_coords_zero hp2 e
          · have hda : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
            let e : ZMod p × ZMod p × ZMod p ≃ ZMod p × ZMod p × ZMod p :=
              { toFun := fun ⟨x₀, x₁, x₂⟩ =>
                  (x₀ + a₁ * x₁ + b₁ * x₂, x₀ + a₂ * x₁ + b₂ * x₂, x₂)
                invFun := fun ⟨z₀, z₁, x₂⟩ =>
                  let x₁ := (a₂ - a₁)⁻¹ * ((z₁ - z₀) - (b₂ - b₁) * x₂)
                  (z₀ - a₁ * x₁ - b₁ * x₂, x₁, x₂)
                left_inv := fun ⟨x₀, x₁, x₂⟩ => by
                  ext
                  · dsimp
                    have : (a₂ - a₁) * x₁ =
                        (x₀ + a₂ * x₁ + b₂ * x₂ - (x₀ + a₁ * x₁ + b₁ * x₂)) - (b₂ - b₁) * x₂ := by ring
                    rw [← this, inv_mul_cancel_left₀ hda]; ring
                  · dsimp
                    have : (a₂ - a₁) * x₁ =
                        (x₀ + a₂ * x₁ + b₂ * x₂ - (x₀ + a₁ * x₁ + b₁ * x₂)) - (b₂ - b₁) * x₂ := by ring
                    rw [← this, inv_mul_cancel_left₀ hda]
                  · rfl
                right_inv := fun ⟨z₀, z₁, x₂⟩ => by
                  ext
                  · dsimp; ring
                  · dsimp
                    have : z₀ - a₁ * ((a₂ - a₁)⁻¹ * (z₁ - z₀ - (b₂ - b₁) * x₂)) - b₁ * x₂ +
                        a₂ * ((a₂ - a₁)⁻¹ * (z₁ - z₀ - (b₂ - b₁) * x₂)) + b₂ * x₂ =
                      z₀ + (a₂ - a₁) * ((a₂ - a₁)⁻¹ * (z₁ - z₀ - (b₂ - b₁) * x₂)) + (b₂ - b₁) * x₂ := by ring
                    rw [this, mul_inv_cancel_left₀ hda]; ring
                  · rfl }
            have hrew : ∀ t, dot3 (pg2Vec (.inl (a₁, b₁))) ((fin3Equiv p).symm t) = (e t).1 ∧
                dot3 (pg2Vec (.inl (a₂, b₂))) ((fin3Equiv p).symm t) = (e t).2.1 := by
              rintro ⟨x₀, x₁, x₂⟩; simp [dot3, pg2Vec, e]
            simp_rw [fun t => (hrew t).1, fun t => (hrew t).2]
            exact sum_two_coords_zero hp2 e
      | inr rest₂ =>
          cases rest₂ with
          | inl c =>
              let e : ZMod p × ZMod p × ZMod p ≃ ZMod p × ZMod p × ZMod p :=
                { toFun := fun ⟨x₀, x₁, x₂⟩ => (x₀ + a₁ * x₁ + b₁ * x₂, x₁ + c * x₂, x₂)
                  invFun := fun ⟨z₀, z₁, x₂⟩ => (z₀ - a₁ * (z₁ - c * x₂) - b₁ * x₂, z₁ - c * x₂, x₂)
                  left_inv := fun ⟨_, _, _⟩ => by ext <;> (dsimp; try ring)
                  right_inv := fun ⟨_, _, _⟩ => by ext <;> (dsimp; try ring) }
              have hrew : ∀ t, dot3 (pg2Vec (.inl (a₁, b₁))) ((fin3Equiv p).symm t) = (e t).1 ∧
                  dot3 (pg2Vec (.inr (.inl c))) ((fin3Equiv p).symm t) = (e t).2.1 := by
                rintro ⟨x₀, x₁, x₂⟩; simp [dot3, pg2Vec, e]
              simp_rw [fun t => (hrew t).1, fun t => (hrew t).2]
              exact sum_two_coords_zero hp2 e
          | inr u0 =>
              cases u0
              let e : ZMod p × ZMod p × ZMod p ≃ ZMod p × ZMod p × ZMod p :=
                { toFun := fun ⟨x₀, x₁, x₂⟩ => (x₀ + a₁ * x₁ + b₁ * x₂, x₂, x₁)
                  invFun := fun ⟨z₀, z₁, x₁⟩ => (z₀ - a₁ * x₁ - b₁ * z₁, x₁, z₁)
                  left_inv := fun ⟨_, _, _⟩ => by ext <;> (dsimp; try ring)
                  right_inv := fun ⟨_, _, _⟩ => by ext <;> (dsimp; try ring) }
              have hrew : ∀ t, dot3 (pg2Vec (.inl (a₁, b₁))) ((fin3Equiv p).symm t) = (e t).1 ∧
                  dot3 (pg2Vec (.inr (.inr ()))) ((fin3Equiv p).symm t) = (e t).2.1 := by
                rintro ⟨x₀, x₁, x₂⟩; simp [dot3, pg2Vec, e]
              simp_rw [fun t => (hrew t).1, fun t => (hrew t).2]
              exact sum_two_coords_zero hp2 e
  | inr rest₁ =>
      cases rest₁ with
      | inl c₁ =>
          cases v' with
          | inl ab₂ =>
              rcases ab₂ with ⟨a₂, b₂⟩
              let e : ZMod p × ZMod p × ZMod p ≃ ZMod p × ZMod p × ZMod p :=
                { toFun := fun ⟨x₀, x₁, x₂⟩ => (x₁ + c₁ * x₂, x₀ + a₂ * x₁ + b₂ * x₂, x₂)
                  invFun := fun ⟨z₀, z₁, x₂⟩ => (z₁ - a₂ * (z₀ - c₁ * x₂) - b₂ * x₂, z₀ - c₁ * x₂, x₂)
                  left_inv := fun ⟨_, _, _⟩ => by ext <;> (dsimp; try ring)
                  right_inv := fun ⟨_, _, _⟩ => by ext <;> (dsimp; try ring) }
              have hrew : ∀ t, dot3 (pg2Vec (.inr (.inl c₁))) ((fin3Equiv p).symm t) = (e t).1 ∧
                  dot3 (pg2Vec (.inl (a₂, b₂))) ((fin3Equiv p).symm t) = (e t).2.1 := by
                rintro ⟨x₀, x₁, x₂⟩; simp [dot3, pg2Vec, e]
              simp_rw [fun t => (hrew t).1, fun t => (hrew t).2]
              exact sum_two_coords_zero hp2 e
          | inr rest₂ =>
              cases rest₂ with
              | inl c₂ =>
                  have hc : c₁ ≠ c₂ := fun hc0 => hne (by rw [hc0])
                  have hdc : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hc.symm
                  let e : ZMod p × ZMod p × ZMod p ≃ ZMod p × ZMod p × ZMod p :=
                    { toFun := fun ⟨x₀, x₁, x₂⟩ => (x₁ + c₁ * x₂, x₁ + c₂ * x₂, x₀)
                      invFun := fun ⟨z₀, z₁, x₀⟩ =>
                        let x₂ := (c₂ - c₁)⁻¹ * (z₁ - z₀)
                        (x₀, z₀ - c₁ * x₂, x₂)
                      left_inv := fun ⟨x₀, x₁, x₂⟩ => by
                        ext
                        · rfl
                        · dsimp
                          have : (c₂ - c₁) * x₂ = (x₁ + c₂ * x₂) - (x₁ + c₁ * x₂) := by ring
                          rw [← this, inv_mul_cancel_left₀ hdc]; ring
                        · dsimp
                          have : (c₂ - c₁) * x₂ = (x₁ + c₂ * x₂) - (x₁ + c₁ * x₂) := by ring
                          rw [← this, inv_mul_cancel_left₀ hdc]
                      right_inv := fun ⟨z₀, z₁, x₀⟩ => by
                        ext
                        · dsimp; ring
                        · dsimp
                          have : z₀ - c₁ * ((c₂ - c₁)⁻¹ * (z₁ - z₀)) + c₂ * ((c₂ - c₁)⁻¹ * (z₁ - z₀)) =
                              z₀ + (c₂ - c₁) * ((c₂ - c₁)⁻¹ * (z₁ - z₀)) := by ring
                          rw [this, mul_inv_cancel_left₀ hdc]; ring
                        · rfl }
                  have hrew : ∀ t, dot3 (pg2Vec (.inr (.inl c₁))) ((fin3Equiv p).symm t) = (e t).1 ∧
                      dot3 (pg2Vec (.inr (.inl c₂))) ((fin3Equiv p).symm t) = (e t).2.1 := by
                    rintro ⟨x₀, x₁, x₂⟩; simp [dot3, pg2Vec, e]
                  simp_rw [fun t => (hrew t).1, fun t => (hrew t).2]
                  exact sum_two_coords_zero hp2 e
              | inr u0 =>
                  cases u0
                  let e : ZMod p × ZMod p × ZMod p ≃ ZMod p × ZMod p × ZMod p :=
                    { toFun := fun ⟨x₀, x₁, x₂⟩ => (x₁ + c₁ * x₂, x₂, x₀)
                      invFun := fun ⟨z₀, z₁, x₀⟩ => (x₀, z₀ - c₁ * z₁, z₁)
                      left_inv := fun ⟨_, _, _⟩ => by ext <;> dsimp <;> ring
                      right_inv := fun ⟨_, _, _⟩ => by ext <;> dsimp <;> ring }
                  have hrew : ∀ t, dot3 (pg2Vec (.inr (.inl c₁))) ((fin3Equiv p).symm t) = (e t).1 ∧
                      dot3 (pg2Vec (.inr (.inr ()))) ((fin3Equiv p).symm t) = (e t).2.1 := by
                    rintro ⟨x₀, x₁, x₂⟩; simp [dot3, pg2Vec, e]
                  simp_rw [fun t => (hrew t).1, fun t => (hrew t).2]
                  exact sum_two_coords_zero hp2 e
      | inr u1 =>
          cases u1
          cases v' with
          | inl ab₂ =>
              rcases ab₂ with ⟨a₂, b₂⟩
              let e : ZMod p × ZMod p × ZMod p ≃ ZMod p × ZMod p × ZMod p :=
                { toFun := fun ⟨x₀, x₁, x₂⟩ => (x₂, x₀ + a₂ * x₁ + b₂ * x₂, x₁)
                  invFun := fun ⟨z₀, z₁, x₁⟩ => (z₁ - a₂ * x₁ - b₂ * z₀, x₁, z₀)
                  left_inv := fun ⟨_, _, _⟩ => by ext <;> (dsimp; try ring)
                  right_inv := fun ⟨_, _, _⟩ => by ext <;> (dsimp; try ring) }
              have hrew : ∀ t, dot3 (pg2Vec (.inr (.inr ()))) ((fin3Equiv p).symm t) = (e t).1 ∧
                  dot3 (pg2Vec (.inl (a₂, b₂))) ((fin3Equiv p).symm t) = (e t).2.1 := by
                rintro ⟨x₀, x₁, x₂⟩; simp [dot3, pg2Vec, e]
              simp_rw [fun t => (hrew t).1, fun t => (hrew t).2]
              exact sum_two_coords_zero hp2 e
          | inr rest₂ =>
              cases rest₂ with
              | inl c₂ =>
                  let e : ZMod p × ZMod p × ZMod p ≃ ZMod p × ZMod p × ZMod p :=
                    { toFun := fun ⟨x₀, x₁, x₂⟩ => (x₂, x₁ + c₂ * x₂, x₀)
                      invFun := fun ⟨z₀, z₁, x₀⟩ => (x₀, z₁ - c₂ * z₀, z₀)
                      left_inv := fun ⟨_, _, _⟩ => by ext <;> dsimp <;> ring
                      right_inv := fun ⟨_, _, _⟩ => by ext <;> dsimp <;> ring }
                  have hrew : ∀ t, dot3 (pg2Vec (.inr (.inr ()))) ((fin3Equiv p).symm t) = (e t).1 ∧
                      dot3 (pg2Vec (.inr (.inl c₂))) ((fin3Equiv p).symm t) = (e t).2.1 := by
                    rintro ⟨x₀, x₁, x₂⟩; simp [dot3, pg2Vec, e]
                  simp_rw [fun t => (hrew t).1, fun t => (hrew t).2]
                  exact sum_two_coords_zero hp2 e
              | inr u2 =>
                  cases u2
                  exact absurd rfl hne

private lemma isSymWM_odd_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsSymWM (p ^ 2) (pg2Matrix p) := by
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hp1_ne : ((p : ℤ) - 1) ≠ 0 := by omega
  refine ⟨⟨fun u v => qchar_entry _, ?_⟩, ?_⟩
  · ext u v
    apply mul_left_cancel₀ hp1_ne
    simp only [Matrix.mul_apply, Matrix.transpose_apply, pg2Matrix, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hcard_units : (Fintype.card (ZMod p)ˣ : ℤ) = (p : ℤ) - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
      omega
    have hray :
        ((p : ℤ) - 1) * ∑ w : PG2Idx p,
          quadraticChar (ZMod p) (dot3 (pg2Vec u) (pg2Vec w)) *
            quadraticChar (ZMod p) (dot3 (pg2Vec v) (pg2Vec w)) =
        ∑ x : Fin 3 → ZMod p,
          quadraticChar (ZMod p) (dot3 (pg2Vec u) x) *
            quadraticChar (ZMod p) (dot3 (pg2Vec v) x) := by
      classical
      rw [← hcard_units, Finset.mul_sum]
      have hunit_expand : ∀ w : PG2Idx p,
          (Fintype.card (ZMod p)ˣ : ℤ) *
            (quadraticChar (ZMod p) (dot3 (pg2Vec u) (pg2Vec w)) *
              quadraticChar (ZMod p) (dot3 (pg2Vec v) (pg2Vec w))) =
          ∑ c : (ZMod p)ˣ,
            quadraticChar (ZMod p) (dot3 (pg2Vec u) ((pg2RayEquiv p (c, w)).1)) *
              quadraticChar (ZMod p) (dot3 (pg2Vec v) ((pg2RayEquiv p (c, w)).1)) := by
        intro w
        have hc : ∀ c : (ZMod p)ˣ,
            quadraticChar (ZMod p) (dot3 (pg2Vec u) ((pg2RayEquiv p (c, w)).1)) *
              quadraticChar (ZMod p) (dot3 (pg2Vec v) ((pg2RayEquiv p (c, w)).1)) =
            quadraticChar (ZMod p) (dot3 (pg2Vec u) (pg2Vec w)) *
              quadraticChar (ZMod p) (dot3 (pg2Vec v) (pg2Vec w)) := by
          intro c
          have hd1 : dot3 (pg2Vec u) ((pg2RayEquiv p (c, w)).1) =
              (c : ZMod p) * dot3 (pg2Vec u) (pg2Vec w) := by
            dsimp [dot3, pg2RayEquiv]; ring
          have hd2 : dot3 (pg2Vec v) ((pg2RayEquiv p (c, w)).1) =
              (c : ZMod p) * dot3 (pg2Vec v) (pg2Vec w) := by
            dsimp [dot3, pg2RayEquiv]; ring
          rw [hd1, hd2, map_mul, map_mul]
          have hsq := qchar_unit_sq (p := p) c
          calc (quadraticChar (ZMod p) ↑c * quadraticChar (ZMod p) (dot3 (pg2Vec u) (pg2Vec w))) *
                (quadraticChar (ZMod p) ↑c * quadraticChar (ZMod p) (dot3 (pg2Vec v) (pg2Vec w)))
              = (quadraticChar (ZMod p) ↑c * quadraticChar (ZMod p) ↑c) *
                  (quadraticChar (ZMod p) (dot3 (pg2Vec u) (pg2Vec w)) *
                    quadraticChar (ZMod p) (dot3 (pg2Vec v) (pg2Vec w))) := by ring
            _ = quadraticChar (ZMod p) (dot3 (pg2Vec u) (pg2Vec w)) *
                  quadraticChar (ZMod p) (dot3 (pg2Vec v) (pg2Vec w)) := by rw [hsq, one_mul]
        simp_rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [hunit_expand]
      rw [Finset.sum_comm]
      have hprod_sum :
          (∑ c : (ZMod p)ˣ, ∑ w : PG2Idx p,
            quadraticChar (ZMod p) (dot3 (pg2Vec u) ((pg2RayEquiv p (c, w)).1)) *
              quadraticChar (ZMod p) (dot3 (pg2Vec v) ((pg2RayEquiv p (c, w)).1))) =
          ∑ cw : (ZMod p)ˣ × PG2Idx p,
            quadraticChar (ZMod p) (dot3 (pg2Vec u) ((pg2RayEquiv p cw).1)) *
              quadraticChar (ZMod p) (dot3 (pg2Vec v) ((pg2RayEquiv p cw).1)) :=
        (Fintype.sum_prod_type (fun cw : (ZMod p)ˣ × PG2Idx p =>
          quadraticChar (ZMod p) (dot3 (pg2Vec u) ((pg2RayEquiv p cw).1)) *
            quadraticChar (ZMod p) (dot3 (pg2Vec v) ((pg2RayEquiv p cw).1)))).symm
      have hsum_equiv :
          (∑ cw : (ZMod p)ˣ × PG2Idx p,
            quadraticChar (ZMod p) (dot3 (pg2Vec u) ((pg2RayEquiv p cw).1)) *
              quadraticChar (ZMod p) (dot3 (pg2Vec v) ((pg2RayEquiv p cw).1))) =
          ∑ z : { x : Fin 3 → ZMod p // x ≠ 0 },
            quadraticChar (ZMod p) (dot3 (pg2Vec u) z.1) *
              quadraticChar (ZMod p) (dot3 (pg2Vec v) z.1) :=
        (pg2RayEquiv p).sum_comp (fun z : { x : Fin 3 → ZMod p // x ≠ 0 } =>
          quadraticChar (ZMod p) (dot3 (pg2Vec u) z.1) *
            quadraticChar (ZMod p) (dot3 (pg2Vec v) z.1))
      rw [hprod_sum, hsum_equiv]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 3 → ZMod p))]
      have h0 : dot3 (pg2Vec u) 0 = 0 := by simp [dot3]
      have hq0 : quadraticChar (ZMod p) 0 = 0 := by
        rw [quadraticChar_apply, quadraticCharFun_zero]
      rw [h0, hq0, zero_mul, zero_add]
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro x hx; exact ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hray]
    by_cases huv : u = v
    · subst huv
      rw [sum_full_space_diag]
      simp
    · rw [sum_full_space_offdiag hp2 u v huv]
      simp [huv]
  · ext u v
    simp only [Matrix.transpose_apply, pg2Matrix, dot3]
    congr 1; ring

private lemma exists_prime_odd_symWM {p : ℕ} (hp : p.Prime) :
    ∃ (q : ℕ) (M : Matrix (Fin q) (Fin q) ℤ), Odd q ∧ IsSymWM (p ^ 2) M := by
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨7, fanoWM, ⟨3, rfl⟩, isSymWM_two⟩
  · have : Fact p.Prime := ⟨hp⟩
    have hcard : Fintype.card (PG2Idx p) = p * p + p + 1 := by
      simp [PG2Idx, Fintype.card_sum, Fintype.card_prod, ZMod.card]
      ring
    have hodd : Odd (p * p + p + 1) := by
      have hev : Even (p * (p + 1)) := Nat.even_mul_succ_self p
      rcases hev with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      linarith
    let e := Fintype.equivFinOfCardEq hcard
    exact ⟨p * p + p + 1, Matrix.reindex e e (pg2Matrix p), hodd,
      (isSymWM_odd_prime hp2).reindex e⟩

/-- Every `s : ℕ` admits a symmetric weighing matrix `W(q_s, s^2)` of odd order `q_s`. -/
private lemma exists_odd_square_symWM (s : ℕ) :
    ∃ (q : ℕ) (M : Matrix (Fin q) (Fin q) ℤ), Odd q ∧ IsSymWM (s ^ 2) M := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
      rcases eq_or_ne s 0 with rfl | hs0
      · exact ⟨1, 0, odd_one, ⟨⟨fun _ _ => .inr (.inl rfl), by simp⟩, by ext; simp⟩⟩
      · rcases eq_or_ne s 1 with rfl | hs1
        · refine ⟨1, 1, odd_one, ⟨⟨fun i j => one_entry i j, by simp⟩, Matrix.transpose_one⟩⟩
        · let p := s.minFac
          have hp : p.Prime := Nat.minFac_prime hs1
          have hdvd : p ∣ s := Nat.minFac_dvd s
          let s' := s / p
          have hs'_lt : s' < s := Nat.div_lt_self (Nat.pos_of_ne_zero hs0) hp.one_lt
          have hs_eq : p * s' = s := Nat.mul_div_cancel' hdvd
          obtain ⟨qp, Mp, hqp, hMp⟩ := exists_prime_odd_symWM hp
          obtain ⟨qs, Ms, hqs, hMs⟩ := ih s' hs'_lt
          have hcard : Fintype.card (Fin qp × Fin qs) = qp * qs := by
            simp [Fintype.card_prod]
          let e := Fintype.equivFinOfCardEq hcard
          have hprod := (hMp.tensor hMs).reindex e
          have hw_eq : p ^ 2 * s' ^ 2 = s ^ 2 := by
            rw [← mul_pow, hs_eq]
          rw [hw_eq] at hprod
          exact ⟨qp * qs, Matrix.reindex e e (tensorMatrix Mp Ms), hqp.mul hqs, hprod⟩

/-- `4 × 4` quaternion combination of four commuting symmetric weighing matrices. -/
def quatBlockTable {Ω : Type*} (X₁ X₂ X₃ X₄ : Matrix Ω Ω ℤ) : Fin 4 → Fin 4 → Matrix Ω Ω ℤ
  | 0, 0 => X₁ | 0, 1 => X₂  | 0, 2 => X₃  | 0, 3 => X₄
  | 1, 0 => -X₂ | 1, 1 => X₁ | 1, 2 => -X₄ | 1, 3 => X₃
  | 2, 0 => -X₃ | 2, 1 => X₄ | 2, 2 => X₁  | 2, 3 => -X₂
  | 3, 0 => -X₄ | 3, 1 => -X₃ | 3, 2 => X₂ | 3, 3 => X₁

def quatMatrix {Ω : Type*} (X₁ X₂ X₃ X₄ : Matrix Ω Ω ℤ) :
    Matrix (Fin 4 × Ω) (Fin 4 × Ω) ℤ :=
  fun i j => quatBlockTable X₁ X₂ X₃ X₄ i.1 j.1 i.2 j.2

private lemma isWM_quatMatrix {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {w₁ w₂ w₃ w₄ : ℕ} {X₁ X₂ X₃ X₄ : Matrix Ω Ω ℤ}
    (h₁ : IsSymWM w₁ X₁) (h₂ : IsSymWM w₂ X₂) (h₃ : IsSymWM w₃ X₃) (h₄ : IsSymWM w₄ X₄)
    (h12 : X₁ * X₂ = X₂ * X₁) (h13 : X₁ * X₃ = X₃ * X₁) (h14 : X₁ * X₄ = X₄ * X₁)
    (h23 : X₂ * X₃ = X₃ * X₂) (h24 : X₂ * X₄ = X₄ * X₂) (h34 : X₃ * X₄ = X₄ * X₃) :
    IsWM (w₁ + w₂ + w₃ + w₄) (quatMatrix X₁ X₂ X₃ X₄) := by
  refine ⟨fun ⟨r₁, u⟩ ⟨r₂, v⟩ => ?_, ?_⟩
  · fin_cases r₁ <;> fin_cases r₂ <;>
      first
      | exact h₁.1.1 u v
      | exact h₂.1.1 u v
      | exact h₃.1.1 u v
      | exact h₄.1.1 u v
      | exact entry_neg (h₂.1.1 u v)
      | exact entry_neg (h₃.1.1 u v)
      | exact entry_neg (h₄.1.1 u v)
  · ext ⟨r₁, u⟩ ⟨r₂, v⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, quatMatrix]
    rw [Fintype.sum_prod_type]
    have hblk :
        (∑ k : Fin 4, ∑ x : Ω,
          quatBlockTable X₁ X₂ X₃ X₄ r₁ k u x * quatBlockTable X₁ X₂ X₃ X₄ r₂ k v x) =
        (∑ k : Fin 4,
          quatBlockTable X₁ X₂ X₃ X₄ r₁ k * (quatBlockTable X₁ X₂ X₃ X₄ r₂ k).transpose) u v := by
      simp [Matrix.sum_apply, Matrix.mul_apply]
    rw [hblk]
    have hsq1 : X₁ * X₁ = (w₁ : ℤ) • 1 := by simpa [h₁.2] using h₁.1.2
    have hsq2 : X₂ * X₂ = (w₂ : ℤ) • 1 := by simpa [h₂.2] using h₂.1.2
    have hsq3 : X₃ * X₃ = (w₃ : ℤ) • 1 := by simpa [h₃.2] using h₃.1.2
    have hsq4 : X₄ * X₄ = (w₄ : ℤ) • 1 := by simpa [h₄.2] using h₄.1.2
    have hblock_eval :
        (∑ k : Fin 4,
          quatBlockTable X₁ X₂ X₃ X₄ r₁ k * (quatBlockTable X₁ X₂ X₃ X₄ r₂ k).transpose) =
        if r₁ = r₂ then ((w₁ + w₂ + w₃ + w₄ : ℕ) : ℤ) • (1 : Matrix Ω Ω ℤ) else 0 := by
      fin_cases r₁ <;> fin_cases r₂ <;>
        (rw [Fin.sum_univ_four]
         dsimp [quatBlockTable]
         simp only [h₁.2, h₂.2, h₃.2, h₄.2, Matrix.mul_neg,
           Matrix.neg_mul, neg_neg, hsq1, hsq2, hsq3, hsq4, h12, h13, h14, h23, h24, h34,
           add_smul]) <;>
        abel
    rw [hblock_eval]
    by_cases hr : r₁ = r₂ <;> by_cases huv : u = v <;>
      simp [hr, huv, Prod.mk.injEq]

/-- Every weight `w : ℕ` admits an odd-multiple weighing matrix `W(4 * q, w)` with `Odd q`. -/
private lemma exists_odd_mul_wm (w : ℕ) :
    ∃ (q : ℕ) (W : Matrix (Fin (4 * q)) (Fin (4 * q)) ℤ), Odd q ∧ IsWM w W := by
  obtain ⟨s₁, s₂, s₃, s₄, hw⟩ := Nat.sum_four_squares w
  obtain ⟨q₁, M₁, hq₁, hM₁⟩ := exists_odd_square_symWM s₁
  obtain ⟨q₂, M₂, hq₂, hM₂⟩ := exists_odd_square_symWM s₂
  obtain ⟨q₃, M₃, hq₃, hM₃⟩ := exists_odd_square_symWM s₃
  obtain ⟨q₄, M₄, hq₄, hM₄⟩ := exists_odd_square_symWM s₄
  let Ω := (Fin q₁ × Fin q₂) × (Fin q₃ × Fin q₄)
  have h1_one : ∀ n : ℕ, IsSymWM 1 (1 : Matrix (Fin n) (Fin n) ℤ) := fun n =>
    ⟨⟨fun i j => one_entry i j, by simp⟩, Matrix.transpose_one⟩
  let X₁ : Matrix Ω Ω ℤ := tensorMatrix (tensorMatrix M₁ 1) (tensorMatrix 1 1)
  let X₂ : Matrix Ω Ω ℤ := tensorMatrix (tensorMatrix 1 M₂) (tensorMatrix 1 1)
  let X₃ : Matrix Ω Ω ℤ := tensorMatrix (tensorMatrix 1 1) (tensorMatrix M₃ 1)
  let X₄ : Matrix Ω Ω ℤ := tensorMatrix (tensorMatrix 1 1) (tensorMatrix 1 M₄)
  have hX₁ : IsSymWM (s₁ ^ 2) X₁ := by
    simpa using (hM₁.tensor (h1_one q₂)).tensor ((h1_one q₃).tensor (h1_one q₄))
  have hX₂ : IsSymWM (s₂ ^ 2) X₂ := by
    simpa using ((h1_one q₁).tensor hM₂).tensor ((h1_one q₃).tensor (h1_one q₄))
  have hX₃ : IsSymWM (s₃ ^ 2) X₃ := by
    simpa using ((h1_one q₁).tensor (h1_one q₂)).tensor (hM₃.tensor (h1_one q₄))
  have hX₄ : IsSymWM (s₄ ^ 2) X₄ := by
    simpa using ((h1_one q₁).tensor (h1_one q₂)).tensor ((h1_one q₃).tensor hM₄)
  have h12 : X₁ * X₂ = X₂ * X₁ := by
    dsimp [Ω, X₁, X₂]; repeat rw [tensorMatrix_mul]
    simp
  have h13 : X₁ * X₃ = X₃ * X₁ := by
    dsimp [Ω, X₁, X₃]; repeat rw [tensorMatrix_mul]
    simp
  have h14 : X₁ * X₄ = X₄ * X₁ := by
    dsimp [Ω, X₁, X₄]; repeat rw [tensorMatrix_mul]
    simp
  have h23 : X₂ * X₃ = X₃ * X₂ := by
    dsimp [Ω, X₂, X₃]; repeat rw [tensorMatrix_mul]
    simp
  have h24 : X₂ * X₄ = X₄ * X₂ := by
    dsimp [Ω, X₂, X₄]; repeat rw [tensorMatrix_mul]
    simp
  have h34 : X₃ * X₄ = X₄ * X₃ := by
    dsimp [Ω, X₃, X₄]; repeat rw [tensorMatrix_mul]
    simp
  have hquat := isWM_quatMatrix hX₁ hX₂ hX₃ hX₄ h12 h13 h14 h23 h24 h34
  rw [hw] at hquat
  let q := (q₁ * q₂) * (q₃ * q₄)
  have hq_odd : Odd q := (hq₁.mul hq₂).mul (hq₃.mul hq₄)
  have hcard : Fintype.card (Fin 4 × Ω) = 4 * q := by
    simp [Ω, q, Fintype.card_prod]
  let e := Fintype.equivFinOfCardEq hcard
  exact ⟨q, Matrix.reindex e e (quatMatrix X₁ X₂ X₃ X₄), hq_odd, hquat.reindex e⟩

/-- Block-diagonal addition on `4 * m` orders. -/
private lemma add_order_wm {w m₁ m₂ : ℕ}
    (h₁ : ∃ W : Matrix (Fin (4 * m₁)) (Fin (4 * m₁)) ℤ, IsWM w W)
    (h₂ : ∃ W : Matrix (Fin (4 * m₂)) (Fin (4 * m₂)) ℤ, IsWM w W) :
    ∃ W : Matrix (Fin (4 * (m₁ + m₂))) (Fin (4 * (m₁ + m₂))) ℤ, IsWM w W := by
  obtain ⟨W₁, hW₁⟩ := h₁
  obtain ⟨W₂, hW₂⟩ := h₂
  have hcard : Fintype.card (Fin (4 * m₁) ⊕ Fin (4 * m₂)) = 4 * (m₁ + m₂) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; ring
  let e := Fintype.equivFinOfCardEq hcard
  exact ⟨Matrix.reindex e e (Matrix.fromBlocks W₁ 0 0 W₂), (hW₁.directSum hW₂).reindex e⟩

private lemma mul_order_wm {w a : ℕ}
    (ha : ∃ W : Matrix (Fin (4 * a)) (Fin (4 * a)) ℤ, IsWM w W) :
    ∀ u : ℕ, ∃ W : Matrix (Fin (4 * (u * a))) (Fin (4 * (u * a))) ℤ, IsWM w W
  | 0 => ⟨0, fun i => (Nat.not_lt_zero i.1 (by simpa using i.2)).elim,
      by ext i; exact (Nat.not_lt_zero i.1 (by simpa using i.2)).elim⟩
  | u + 1 => by
      have ih := mul_order_wm ha u
      obtain ⟨W, hW⟩ := add_order_wm ih ha
      have heq : 4 * (u * a + a) = 4 * ((u + 1) * a) := by ring
      exact ⟨Matrix.reindex (finCongr heq) (finCongr heq) W, hW.reindex (finCongr heq)⟩

/-- Elementary Bézout representation: if `Coprime a b` and `1 ≤ a`, `1 ≤ b`, every `m ≥ a * b`
is `u * a + v * b` for `u, v : ℕ`. -/
private lemma exists_nat_comb_of_coprime {a b m : ℕ}
    (hcop : Nat.Coprime a b) (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : a * b ≤ m) :
    ∃ u v : ℕ, m = u * a + v * b := by
  have hgcd : (a.gcd b : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b :=
    Nat.gcd_eq_gcd_ab a b
  rw [hcop.gcd_eq_one, Nat.cast_one] at hgcd
  let x₀ : ℤ := (m : ℤ) * Nat.gcdA a b
  let y₀ : ℤ := (m : ℤ) * Nat.gcdB a b
  have hlin : (a : ℤ) * x₀ + (b : ℤ) * y₀ = (m : ℤ) := by
    dsimp [x₀, y₀]
    calc (a : ℤ) * ((m : ℤ) * Nat.gcdA a b) + (b : ℤ) * ((m : ℤ) * Nat.gcdB a b)
        = (m : ℤ) * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by ring
      _ = (m : ℤ) := by rw [← hgcd, mul_one]
  have ha_pos : (0 : ℤ) < (a : ℤ) := by omega
  let q₀ : ℤ := y₀ / (a : ℤ)
  let v' : ℤ := y₀ % (a : ℤ)
  let u' : ℤ := x₀ + (b : ℤ) * q₀
  have hv_nonneg : 0 ≤ v' := Int.emod_nonneg y₀ (by omega)
  have hv_lt : v' < (a : ℤ) := Int.emod_lt_of_pos y₀ ha_pos
  have hy_div : (a : ℤ) * q₀ + v' = y₀ := Int.mul_ediv_add_emod y₀ (a : ℤ)
  have hcomb : u' * (a : ℤ) + v' * (b : ℤ) = (m : ℤ) := by
    dsimp [u']
    calc (x₀ + (b : ℤ) * q₀) * (a : ℤ) + v' * (b : ℤ)
        = (a : ℤ) * x₀ + (b : ℤ) * ((a : ℤ) * q₀ + v') := by ring
      _ = (a : ℤ) * x₀ + (b : ℤ) * y₀ := by rw [hy_div]
      _ = (m : ℤ) := hlin
  have hvb_lt : v' * (b : ℤ) < (a : ℤ) * (b : ℤ) := by
    have hv_le : v' ≤ (a : ℤ) - 1 := by omega
    have hb_pos : (0 : ℤ) < (b : ℤ) := by omega
    nlinarith
  have hm_z : (a : ℤ) * (b : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hu_pos : 0 < u' * (a : ℤ) := by linarith
  have hu_nonneg : 0 ≤ u' := by nlinarith
  refine ⟨u'.toNat, v'.toNat, ?_⟩
  have hu_eq : (u'.toNat : ℤ) = u' := Int.toNat_of_nonneg hu_nonneg
  have hv_eq : (v'.toNat : ℤ) = v' := Int.toNat_of_nonneg hv_nonneg
  have hcast : ((u'.toNat * a + v'.toNat * b : ℕ) : ℤ) = (m : ℤ) := by
    push_cast
    rw [hu_eq, hv_eq, hcomb]
  exact_mod_cast hcast.symm

/-- Complete proof of `WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic`. -/
public theorem asymptotic_proof (w : ℕ) :
    ∀ᶠ m in Filter.atTop,
      ∃ W : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ,
        (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
          W * W.transpose = (w : ℤ) • (1 : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ) := by
  let a := 2 ^ w
  have ha_pos : 1 ≤ a := Nat.one_le_pow w 2 (by decide)
  have ha_wm := exists_pow2_wm w
  obtain ⟨q, Wq, hq_odd, hq_wm⟩ := exists_odd_mul_wm w
  have hq_pos : 1 ≤ q := by
    rcases hq_odd with ⟨k, rfl⟩; omega
  have hcop : Nat.Coprime a q :=
    Nat.Coprime.pow_left w (Nat.coprime_two_left.mpr hq_odd)
  rw [Filter.eventually_atTop]
  refine ⟨a * q, fun m hm => ?_⟩
  obtain ⟨u, v, rfl⟩ := exists_nat_comb_of_coprime hcop ha_pos hq_pos hm
  obtain ⟨W, hW⟩ := add_order_wm (mul_order_wm ha_wm u) (mul_order_wm ⟨Wq, hq_wm⟩ v)
  exact ⟨W, hW⟩

end WeighingMatrixProofs
