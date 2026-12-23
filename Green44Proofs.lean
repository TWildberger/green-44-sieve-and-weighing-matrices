/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Finite Discrete Fejér Large Sieve Proof of `Green44.green_44.variants.less_than_sqrt`

Proves unconditionally that sieving `[1, N]` by removing `⌊p_i / 2⌋` residue classes modulo `1000`
distinct primes `p_0 < p_1 < ... < p_{999}` with `(p 999)^2 < N` leaves a set `Z` satisfying
`10 * Z.card ≤ N`.
-/

@[expose] public section

namespace Green44Proofs

open scoped BigOperators ComplexConjugate

/-- Standard additive character `e(x) = exp(2π i x)`. -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (2 * Real.pi * x) * Complex.I)

private lemma e_zero : e 0 = 1 := by
  simp [e]

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma conj_e (x : ℝ) : conj (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma e_sub (x y : ℝ) : e (x - y) = e x * conj (e y) := by
  rw [sub_eq_add_neg, e_add, conj_e]

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma e_nat_mul (a : ℕ) (x : ℝ) : e ((a : ℝ) * x) = (e x) ^ a := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : Complex.ofReal (2 * Real.pi * (k : ℝ)) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma e_add_int (x : ℝ) (k : ℤ) : e (x + (k : ℝ)) = e x := by
  rw [e_add, e_int, mul_one]

/-- Finite geometric Dirichlet-Fejér factor `G L t = ∑_{a < L} e(a t)`. -/
noncomputable def G (L : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ Finset.range L, e ((a : ℝ) * t)

private lemma G_zero (L : ℕ) : G L 0 = (L : ℂ) := by
  simp [G, e_zero]

private lemma normSq_G_zero (L : ℕ) : Complex.normSq (G L 0) = (L : ℝ) ^ 2 := by
  rw [G_zero, Complex.normSq_natCast]
  ring

private lemma conj_G (L : ℕ) (t : ℝ) : conj (G L t) = G L (-t) := by
  simp only [G, map_sum, conj_e, mul_neg]

private lemma normSq_G_neg (L : ℕ) (t : ℝ) : Complex.normSq (G L (-t)) = Complex.normSq (G L t) := by
  rw [← conj_G, Complex.normSq_conj]

private lemma G_add_int (L : ℕ) (t : ℝ) (k : ℤ) : G L (t + (k : ℝ)) = G L t := by
  unfold G
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (a : ℝ) * (t + (k : ℝ)) = (a : ℝ) * t + (((a : ℤ) * k : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h, e_add_int]

private lemma sin_pi_ge_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    2 * u ≤ Real.sin (Real.pi * u) := by
  have h := Real.le_sin_mul (x := 2 * u) (by linarith) (by linarith)
  have harg : Real.pi / 2 * (2 * u) = Real.pi * u := by ring
  rwa [harg] at h

private lemma norm_e_sub_one_ge {t : ℝ} (_ht0 : 0 < |t|) (ht1 : |t| ≤ 1 / 2) :
    2 * |t| ≤ ‖e t - 1‖ := by
  have hfac : e t - 1 = e (t / 2) * (e (t / 2) - e (-(t / 2))) := by
    rw [mul_sub, ← e_add, ← e_add,
      show t / 2 + t / 2 = t by ring, show t / 2 + -(t / 2) = 0 by ring, e_zero]
  rw [hfac, norm_mul, norm_e, one_mul]
  have hdiff : e (t / 2) - e (-(t / 2)) = Complex.ofReal (2 * Real.sin (Real.pi * t)) * Complex.I := by
    unfold e
    have h1 : Complex.ofReal (2 * Real.pi * (t / 2)) * Complex.I =
        Complex.ofReal (Real.pi * t) * Complex.I := by
      push_cast; ring
    have h2 : Complex.ofReal (2 * Real.pi * -(t / 2)) * Complex.I =
        (-Complex.ofReal (Real.pi * t)) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have habs_sin : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    rcases le_or_gt 0 t with hpos | hneg
    · rw [abs_of_nonneg hpos]
      have hnonneg : 0 ≤ Real.sin (Real.pi * t) :=
        le_trans (by linarith) (sin_pi_ge_two_mul hpos (by rwa [abs_of_nonneg hpos] at ht1))
      exact abs_of_nonneg hnonneg
    · have hlt : 0 ≤ -t := by linarith
      rw [abs_of_neg hneg, show Real.pi * t = -(Real.pi * (-t)) by ring, Real.sin_neg, abs_neg]
      have hnonneg : 0 ≤ Real.sin (Real.pi * (-t)) :=
        le_trans (by linarith) (sin_pi_ge_two_mul hlt (by rwa [abs_of_neg hneg] at ht1))
      exact abs_of_nonneg hnonneg
  rw [habs_sin]
  have hjb := sin_pi_ge_two_mul (abs_nonneg t) ht1
  have habs0 : 0 ≤ |t| := abs_nonneg t
  linarith

private lemma normSq_G_le {L : ℕ} {t : ℝ} (ht0 : 0 < |t|) (ht1 : |t| ≤ 1 / 2) :
    Complex.normSq (G L t) ≤ 1 / (t ^ 2) := by
  have hgeom : G L t * (e t - 1) = (e t) ^ L - 1 := by
    unfold G
    simp_rw [e_nat_mul]
    exact geom_sum_mul (e t) L
  have hnorm_prod : ‖G L t‖ * ‖e t - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    calc ‖(e t) ^ L - 1‖ ≤ ‖(e t) ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖e t‖ ^ L + 1 := by rw [norm_pow, norm_one]
    _ = 2 := by rw [norm_e, one_pow]; norm_num
  have hden : 2 * |t| ≤ ‖e t - 1‖ := norm_e_sub_one_ge ht0 ht1
  have hG : ‖G L t‖ * |t| ≤ 1 := by
    have h1 : ‖G L t‖ * (2 * |t|) ≤ ‖G L t‖ * ‖e t - 1‖ :=
      mul_le_mul_of_nonneg_left hden (norm_nonneg _)
    linarith
  have hsq : (‖G L t‖ * |t|) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hG 2
  rw [Complex.normSq_eq_norm_sq]
  have ht2 : 0 < t ^ 2 := by
    have : t ≠ 0 := abs_pos.mp ht0
    positivity
  rw [le_div_iff₀ ht2]
  simpa [mul_pow, sq_abs] using hsq

/-- Real Cauchy–Schwarz on a `Finset`. -/
private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have hinner : ∀ i ∈ s,
        ∑ j ∈ s, (f i - f j) ^ 2 =
          (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      calc ∑ j ∈ s, (f i - f j) ^ 2
          = ∑ j ∈ s, ((f i) ^ 2 - 2 * f i * f j + (f j) ^ 2) :=
            Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ _j ∈ s, (f i) ^ 2) - (∑ j ∈ s, 2 * f i * f j) + ∑ j ∈ s, (f j) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 2
            simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hmid : ∑ i ∈ s, 2 * f i * (∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      calc ∑ i ∈ s, 2 * f i * (∑ j ∈ s, f j)
          = ∑ i ∈ s, (2 * ∑ j ∈ s, f j) * f i := Finset.sum_congr rfl fun i _ => by ring
        _ = (2 * ∑ j ∈ s, f j) * ∑ i ∈ s, f i := by rw [← Finset.mul_sum]
        _ = 2 * (∑ i ∈ s, f i) ^ 2 := by ring
    rw [hmid]
    ring
  linarith

/-- Well-spaced positive points at ≥ `δ` from `0` and each other have max ≥ `|s| * δ`. -/
private lemma card_mul_delta_le_max {ι : Type*} [DecidableEq ι] :
    ∀ (n : ℕ) (s : Finset ι) (_hs : s.card = n) (_hnon : s.Nonempty)
      {δ : ℝ} (_hδ : 0 < δ) (g : ι → ℝ)
      (_h0 : ∀ x ∈ s, δ ≤ g x)
      (_hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |g x - g y|),
      ∃ m ∈ s, (∀ x ∈ s, g x ≤ g m) ∧ (n : ℝ) * δ ≤ g m
  | 0, _, hs, hnon, _, _, _, _, _ => by
      exact absurd (Finset.card_pos.mpr hnon) (by omega)
  | 1, s, _, hnon, _, _, g, h0, _ => by
      obtain ⟨m, hm, hmax⟩ := s.exists_max_image g hnon
      exact ⟨m, hm, hmax, by simpa using h0 m hm⟩
  | n + 2, s, hs, hnon, δ, hδ, g, h0, hsep => by
      obtain ⟨m, hm, hmax⟩ := s.exists_max_image g hnon
      let s' := s.erase m
      have hs'_card : s'.card = n + 1 := by
        rw [Finset.card_erase_of_mem hm, hs]; omega
      have hs'_non : s'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m', hm', _, hm'_lb⟩ := card_mul_delta_le_max (n + 1) s' hs'_card hs'_non hδ g
        (fun x hx => h0 x (Finset.mem_of_mem_erase hx))
        (fun x hx y hy hxy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
      have hm'_in_s : m' ∈ s := Finset.mem_of_mem_erase hm'
      have hne : m ≠ m' := (Finset.ne_of_mem_erase hm').symm
      have hdiff : δ ≤ |g m - g m'| := hsep m hm m' hm'_in_s hne
      have hle : g m' ≤ g m := hmax m' hm'_in_s
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdiff
      refine ⟨m, hm, hmax, ?_⟩
      push_cast at hm'_lb ⊢
      linarith

/-- Telescoping bound `∑_{x ∈ s} 1 / (g x)^2 ≤ (2 - 1 / |s|) / δ^2 ≤ 2 / δ^2` for `δ`-spaced positive reals. -/
private lemma sum_inv_sq_well_spaced_aux {ι : Type*} [DecidableEq ι] :
    ∀ (n : ℕ) (s : Finset ι) (_hs : s.card = n)
      {δ : ℝ} (_hδ : 0 < δ) (g : ι → ℝ)
      (_h0 : ∀ x ∈ s, δ ≤ g x)
      (_hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |g x - g y|),
      ∑ x ∈ s, (1 / (g x) ^ 2) ≤
        if n = 0 then 0 else (2 - 1 / (n : ℝ)) / (δ ^ 2)
  | 0, s, hs, _, _, _, _, _ => by
      rw [Finset.card_eq_zero.mp hs]
      simp
  | 1, s, hs, δ, hδ, g, h0, _ => by
      obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hs
      simp only [Finset.sum_singleton, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, div_one]
      have hm : δ ≤ g m := h0 m (Finset.mem_singleton_self m)
      have hsq : δ ^ 2 ≤ (g m) ^ 2 := pow_le_pow_left₀ (le_of_lt hδ) hm 2
      have hdiv : 1 / (g m) ^ 2 ≤ 1 / δ ^ 2 :=
        one_div_le_one_div_of_le (pow_pos hδ 2) hsq
      have hrew : (2 - (1 : ℝ)) / (δ ^ 2) = 1 / (δ ^ 2) := by ring
      rw [hrew]
      exact hdiv
  | n + 2, s, hs, δ, hδ, g, h0, hsep => by
      have hnon : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hm, _, hmlb⟩ := card_mul_delta_le_max (n + 2) s hs hnon hδ g h0 hsep
      have hs' : (s.erase m).card = n + 1 := by
        rw [Finset.card_erase_of_mem hm, hs]; omega
      have ih := sum_inv_sq_well_spaced_aux (n + 1) (s.erase m) hs' hδ g
        (fun x hx => h0 x (Finset.mem_of_mem_erase hx))
        (fun x hx y hy hxy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
      have hne1 : n + 1 ≠ 0 := by omega
      have hne2 : n + 2 ≠ 0 := by omega
      simp only [hne1, ↓reduceIte] at ih
      simp only [hne2, ↓reduceIte]
      rw [← Finset.add_sum_erase s _ hm]
      have hpos_k : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hpos_k1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hm_term : 1 / (g m) ^ 2 ≤ (1 / (((n + 2 : ℕ) : ℝ) ^ 2)) / (δ ^ 2) := by
        have hpos_lhs : 0 < (((n + 2 : ℕ) : ℝ) * δ) ^ 2 := by positivity
        have hsq : (((n + 2 : ℕ) : ℝ) * δ) ^ 2 ≤ (g m) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmlb 2
        calc 1 / (g m) ^ 2 ≤ 1 / ((((n + 2 : ℕ) : ℝ) * δ) ^ 2) :=
              one_div_le_one_div_of_le hpos_lhs hsq
          _ = (1 / (((n + 2 : ℕ) : ℝ) ^ 2)) / (δ ^ 2) := by rw [mul_pow, div_div]
      have htele :
          1 / (((n + 2 : ℕ) : ℝ) ^ 2) + (2 - 1 / ((n + 1 : ℕ) : ℝ)) ≤
            2 - 1 / ((n + 2 : ℕ) : ℝ) := by
        have h1 : 1 / (((n + 2 : ℕ) : ℝ) ^ 2) ≤
            1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
          rw [div_sub_div _ _ (ne_of_gt hpos_k1) (ne_of_gt hpos_k)]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast
          nlinarith
        linarith
      have htele_div :
          (1 / (((n + 2 : ℕ) : ℝ) ^ 2)) / (δ ^ 2) + (2 - 1 / ((n + 1 : ℕ) : ℝ)) / (δ ^ 2) ≤
            (2 - 1 / ((n + 2 : ℕ) : ℝ)) / (δ ^ 2) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right htele (by positivity)
      linarith

private lemma sum_inv_sq_well_spaced {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {δ : ℝ} (hδ : 0 < δ) (g : ι → ℝ)
    (h0 : ∀ x ∈ s, δ ≤ g x)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |g x - g y|) :
    ∑ x ∈ s, (1 / (g x) ^ 2) ≤ 2 / (δ ^ 2) := by
  have h := sum_inv_sq_well_spaced_aux s.card s rfl hδ g h0 hsep
  split_ifs at h with hc
  · exact le_trans h (by positivity)
  · have hpos : (0 : ℝ) ≤ 1 / (s.card : ℝ) := by positivity
    have hnum : 2 - 1 / (s.card : ℝ) ≤ 2 := by linarith
    exact le_trans h (div_le_div_of_nonneg_right hnum (by positivity))

/-- Exponential sum `S Z α = ∑_{n ∈ Z} e(n α)`. -/
noncomputable def S (Z : Finset ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Z, e ((n : ℝ) * α)

/-- Circular shift moving `x ∈ (0, 1)` by `-1, 0, +1` into `[α₀ - 1/2, α₀ + 1/2]`. -/
noncomputable def shiftInt (α₀ x : ℝ) : ℤ :=
  if x - α₀ > 1 / 2 then -1 else if x - α₀ < -(1 / 2) then 1 else 0

private lemma shiftInt_bounds {α₀ x : ℝ} (hα₀ : 0 < α₀ ∧ α₀ < 1) (hx : 0 < x ∧ x < 1) :
    |(x + (shiftInt α₀ x : ℝ)) - α₀| ≤ 1 / 2 := by
  unfold shiftInt
  split_ifs with h1 h2
  · simp only [Int.cast_neg, Int.cast_one]
    rw [abs_le]; constructor <;> linarith
  · simp only [Int.cast_one]
    rw [abs_le]; constructor <;> linarith
  · simp only [Int.cast_zero, add_zero]
    rw [abs_le]; constructor <;> linarith

/-- Polymorphic finite index set of non-zero Farey fractions `{r / p_i : i ∈ κ, 1 ≤ r < p_i}`. -/
abbrev FareyIdx {κ : Type*} (p : κ → ℕ) : Type _ :=
  Σ i : κ, { r : ℕ // r ∈ Finset.Ico 1 (p i) }

noncomputable def fareyVal {κ : Type*} {p : κ → ℕ} (ν : FareyIdx p) : ℝ :=
  (ν.2.1 : ℝ) / (p ν.1 : ℝ)

private lemma fareyVal_in_unit {κ : Type*} {p : κ → ℕ} (hp : ∀ i, (p i).Prime) (ν : FareyIdx p) :
    0 < fareyVal ν ∧ fareyVal ν < 1 := by
  dsimp [fareyVal]
  have hmem := Finset.mem_Ico.mp ν.2.2
  have hp_pos : (0 : ℝ) < (p ν.1 : ℝ) := Nat.cast_pos.mpr (hp ν.1).pos
  have hr1 : (0 : ℝ) < (ν.2.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr2 : (ν.2.1 : ℝ) < (p ν.1 : ℝ) := Nat.cast_lt.mpr hmem.2
  exact ⟨div_pos hr1 hp_pos, (div_lt_one hp_pos).mpr hr2⟩

private lemma shifted_farey_sep {κ : Type*} {p : κ → ℕ} {P : ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) (hPub : ∀ i, p i ≤ P)
    (μ ν₁ ν₂ : FareyIdx p) (hne : ν₁ ≠ ν₂) :
    (1 : ℝ) / ((P : ℝ) ^ 2) ≤
      |(fareyVal ν₁ + (shiftInt (fareyVal μ) (fareyVal ν₁) : ℝ)) -
       (fareyVal ν₂ + (shiftInt (fareyVal μ) (fareyVal ν₂) : ℝ))| := by
  rcases ν₁ with ⟨i₁, ⟨a₁, ha₁⟩⟩
  rcases ν₂ with ⟨i₂, ⟨a₂, ha₂⟩⟩
  have ha₁_ico := Finset.mem_Ico.mp ha₁
  have ha₂_ico := Finset.mem_Ico.mp ha₂
  let s₁ : ℤ := shiftInt (fareyVal μ) (fareyVal ⟨i₁, ⟨a₁, ha₁⟩⟩)
  let s₂ : ℤ := shiftInt (fareyVal μ) (fareyVal ⟨i₂, ⟨a₂, ha₂⟩⟩)
  let r₁ : ℤ := (a₁ : ℤ) + s₁ * (p i₁ : ℤ)
  let r₂ : ℤ := (a₂ : ℤ) + s₂ * (p i₂ : ℤ)
  have hp₁_pos : (0 : ℝ) < (p i₁ : ℝ) := Nat.cast_pos.mpr (hp i₁).pos
  have hp₂_pos : (0 : ℝ) < (p i₂ : ℝ) := Nat.cast_pos.mpr (hp i₂).pos
  have hval₁ : fareyVal ⟨i₁, ⟨a₁, ha₁⟩⟩ + (s₁ : ℝ) = (r₁ : ℝ) / (p i₁ : ℝ) := by
    dsimp [fareyVal, r₁]
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hp₁_pos)]
  have hval₂ : fareyVal ⟨i₂, ⟨a₂, ha₂⟩⟩ + (s₂ : ℝ) = (r₂ : ℝ) / (p i₂ : ℝ) := by
    dsimp [fareyVal, r₂]
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hp₂_pos)]
  change (1 : ℝ) / ((P : ℝ) ^ 2) ≤
    |(fareyVal ⟨i₁, ⟨a₁, ha₁⟩⟩ + (s₁ : ℝ)) - (fareyVal ⟨i₂, ⟨a₂, ha₂⟩⟩ + (s₂ : ℝ))|
  rw [hval₁, hval₂, div_sub_div _ _ (ne_of_gt hp₁_pos) (ne_of_gt hp₂_pos), abs_div,
    abs_of_pos (mul_pos hp₁_pos hp₂_pos)]
  have hnum_ne : r₁ * (p i₂ : ℤ) - (p i₁ : ℤ) * r₂ ≠ 0 := by
    intro hzero
    have heq : r₁ * (p i₂ : ℤ) = (p i₁ : ℤ) * r₂ := sub_eq_zero.mp hzero
    by_cases hij : i₁ = i₂
    · subst hij
      have hp_ne : (p i₁ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (hp i₁).ne_zero
      have heq' : r₁ * (p i₁ : ℤ) = r₂ * (p i₁ : ℤ) := by linarith
      have hr_eq : r₁ = r₂ := mul_right_cancel₀ hp_ne heq'
      have hmod : r₁ % (p i₁ : ℤ) = r₂ % (p i₁ : ℤ) := congrArg (· % (p i₁ : ℤ)) hr_eq
      dsimp [r₁, r₂] at hmod
      rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast ha₁_ico.2),
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast ha₂_ico.2)] at hmod
      have ha_eq : a₁ = a₂ := Int.ofNat.inj hmod
      subst ha_eq
      exact hne rfl
    · have hp_ne_nat : p i₁ ≠ p i₂ := fun h => hij (hinj h)
      have habs_eq : (r₁ * (p i₂ : ℤ)).natAbs = ((p i₁ : ℤ) * r₂).natAbs :=
        congrArg Int.natAbs heq
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at habs_eq
      have hdvd_prod : p i₁ ∣ r₁.natAbs * p i₂ := ⟨r₂.natAbs, habs_eq⟩
      rcases (hp i₁).dvd_mul.mp hdvd_prod with hdvd_r₁ | hdvd_p₂
      · have hdvd_z : (p i₁ : ℤ) ∣ r₁ := Int.natCast_dvd.mpr hdvd_r₁
        have hmod0 : r₁ % (p i₁ : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdvd_z
        dsimp [r₁] at hmod0
        rw [Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (by omega) (by exact_mod_cast ha₁_ico.2)] at hmod0
        have : a₁ = 0 := Int.ofNat.inj hmod0
        omega
      · exact hp_ne_nat (((hp i₂).eq_one_or_self_of_dvd (p i₁) hdvd_p₂).resolve_left (hp i₁).ne_one)
  have hnum_ge : (1 : ℝ) ≤ |((r₁ * (p i₂ : ℤ) - (p i₁ : ℤ) * r₂ : ℤ) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |r₁ * (p i₂ : ℤ) - (p i₁ : ℤ) * r₂| :=
      Int.one_le_abs hnum_ne
    exact_mod_cast h1
  have hden_le : (p i₁ : ℝ) * (p i₂ : ℝ) ≤ (P : ℝ) ^ 2 := by
    have hle1 : (p i₁ : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr (hPub i₁)
    have hle2 : (p i₂ : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr (hPub i₂)
    nlinarith
  calc (1 : ℝ) / ((P : ℝ) ^ 2)
      ≤ (1 : ℝ) / ((p i₁ : ℝ) * (p i₂ : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hp₁_pos hp₂_pos) hden_le
    _ ≤ |((r₁ * (p i₂ : ℤ) - (p i₁ : ℤ) * r₂ : ℤ) : ℝ)| / ((p i₁ : ℝ) * (p i₂ : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt (mul_pos hp₁_pos hp₂_pos))
        push_cast at hnum_ge ⊢
        exact hnum_ge
    _ = |(r₁ : ℝ) * (p i₂ : ℝ) - (p i₁ : ℝ) * (r₂ : ℝ)| / ((p i₁ : ℝ) * (p i₂ : ℝ)) := by
        push_cast; rfl

/-- Row-sum bound for the finite Fejér kernel over `FareyIdx p`. -/
private lemma fejer_row_sum_le {κ : Type*} [Fintype κ] {N P : ℕ} {p : κ → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hPpos : 0 < P) (hPub : ∀ i, p i ≤ P) (hN : P ^ 2 < N)
    (μ : FareyIdx p) :
    ∑ ν : FareyIdx p, Complex.normSq (G (2 * N) (fareyVal μ - fareyVal ν)) ≤
      8 * (N : ℝ) ^ 2 := by
  classical
  have hP_posR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPpos
  let δ : ℝ := 1 / ((P : ℝ) ^ 2)
  have hδ : 0 < δ := by positivity
  let β : FareyIdx p → ℝ := fun ν => fareyVal ν + (shiftInt (fareyVal μ) (fareyVal ν) : ℝ)
  have hβμ : β μ = fareyVal μ := by
    dsimp [β, shiftInt]
    split_ifs with h1 h2
    · linarith
    · linarith
    · simp
  have hsep_β : ∀ ν₁ ν₂ : FareyIdx p, ν₁ ≠ ν₂ → δ ≤ |β ν₁ - β ν₂| :=
    fun ν₁ ν₂ hne => shifted_farey_sep hp hinj hPub μ ν₁ ν₂ hne
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
  rw [sub_self, normSq_G_zero]
  let rest := Finset.univ.erase μ
  have hterm : ∀ ν ∈ rest,
      Complex.normSq (G (2 * N) (fareyVal μ - fareyVal ν)) ≤ 1 / ((β ν - fareyVal μ) ^ 2) := by
    intro ν hν
    have hne : ν ≠ μ := Finset.ne_of_mem_erase hν
    have hGeq : G (2 * N) (fareyVal μ - fareyVal ν) = G (2 * N) (fareyVal μ - β ν) := by
      dsimp [β]
      have hrew : fareyVal μ - fareyVal ν =
          (fareyVal μ - (fareyVal ν + (shiftInt (fareyVal μ) (fareyVal ν) : ℝ))) +
            ((shiftInt (fareyVal μ) (fareyVal ν) : ℤ) : ℝ) := by ring
      rw [hrew, G_add_int]
    rw [hGeq]
    have hsep0 : δ ≤ |β ν - fareyVal μ| := by
      rw [← hβμ]
      exact hsep_β ν μ hne
    have hle_half : |β ν - fareyVal μ| ≤ 1 / 2 :=
      shiftInt_bounds (fareyVal_in_unit hp μ) (fareyVal_in_unit hp ν)
    have hpos_abs : 0 < |fareyVal μ - β ν| := by
      rw [abs_sub_comm]; exact lt_of_lt_of_le hδ hsep0
    have hhalf_abs : |fareyVal μ - β ν| ≤ 1 / 2 := by
      rw [abs_sub_comm]; exact hle_half
    calc Complex.normSq (G (2 * N) (fareyVal μ - β ν))
        ≤ 1 / ((fareyVal μ - β ν) ^ 2) := normSq_G_le hpos_abs hhalf_abs
      _ = 1 / ((β ν - fareyVal μ) ^ 2) := by ring
  let Rpos := rest.filter (fun ν => fareyVal μ ≤ β ν)
  let Rneg := rest.filter (fun ν => β ν < fareyVal μ)
  have hpart : rest = Rpos ∪ Rneg := by
    ext ν
    simp only [Rpos, Rneg, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => (le_or_gt (fareyVal μ) (β ν)).imp (fun h1 => ⟨h, h1⟩) (fun h2 => ⟨h, h2⟩),
      fun h => h.elim And.left And.left⟩
  have hdisj : Disjoint Rpos Rneg := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2; linarith
  have hpos_sum : ∑ ν ∈ Rpos, (1 / ((β ν - fareyVal μ) ^ 2)) ≤ 2 / (δ ^ 2) := by
    refine sum_inv_sq_well_spaced Rpos hδ (fun ν => β ν - fareyVal μ) ?_ ?_
    · intro ν hν
      have hmem := (Finset.mem_filter.mp hν).1
      have hge := (Finset.mem_filter.mp hν).2
      have hsep := hsep_β ν μ (Finset.ne_of_mem_erase hmem)
      rw [hβμ, abs_of_nonneg (sub_nonneg.mpr hge)] at hsep
      exact hsep
    · intro ν₁ _ ν₂ _ hne
      have hsep := hsep_β ν₁ ν₂ hne
      have hrew : (β ν₁ - fareyVal μ) - (β ν₂ - fareyVal μ) = β ν₁ - β ν₂ := by ring
      rwa [hrew]
  have hneg_sum : ∑ ν ∈ Rneg, (1 / ((β ν - fareyVal μ) ^ 2)) ≤ 2 / (δ ^ 2) := by
    have heq : ∑ ν ∈ Rneg, (1 / ((β ν - fareyVal μ) ^ 2)) =
        ∑ ν ∈ Rneg, (1 / ((fareyVal μ - β ν) ^ 2)) :=
      Finset.sum_congr rfl fun ν _ => by ring
    rw [heq]
    refine sum_inv_sq_well_spaced Rneg hδ (fun ν => fareyVal μ - β ν) ?_ ?_
    · intro ν hν
      have hmem := (Finset.mem_filter.mp hν).1
      have hlt := (Finset.mem_filter.mp hν).2
      have hsep := hsep_β μ ν (Finset.ne_of_mem_erase hmem).symm
      rw [hβμ, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hlt))] at hsep
      exact hsep
    · intro ν₁ _ ν₂ _ hne
      have hsep := hsep_β ν₂ ν₁ hne.symm
      have hrew : (fareyVal μ - β ν₁) - (fareyVal μ - β ν₂) = β ν₂ - β ν₁ := by ring
      rwa [hrew]
  have hrest_sum :
      ∑ ν ∈ rest, Complex.normSq (G (2 * N) (fareyVal μ - fareyVal ν)) ≤ 4 / (δ ^ 2) := by
    calc ∑ ν ∈ rest, Complex.normSq (G (2 * N) (fareyVal μ - fareyVal ν))
        ≤ ∑ ν ∈ rest, (1 / ((β ν - fareyVal μ) ^ 2)) := Finset.sum_le_sum hterm
      _ = (∑ ν ∈ Rpos, (1 / ((β ν - fareyVal μ) ^ 2))) +
          (∑ ν ∈ Rneg, (1 / ((β ν - fareyVal μ) ^ 2))) := by
            rw [hpart, Finset.sum_union hdisj]
      _ ≤ 2 / (δ ^ 2) + 2 / (δ ^ 2) := add_le_add hpos_sum hneg_sum
      _ = 4 / (δ ^ 2) := by ring
  have hδ_inv : 4 / (δ ^ 2) = 4 * ((P : ℝ) ^ 2) ^ 2 := by
    dsimp [δ]
    field_simp
  have hP_lt_N : (P : ℝ) ^ 2 ≤ (N : ℝ) := by
    exact_mod_cast le_of_lt hN
  have h4N2 : 4 / (δ ^ 2) ≤ 4 * (N : ℝ) ^ 2 := by
    rw [hδ_inv]
    nlinarith
  have hdiag : ((2 * N : ℕ) : ℝ) ^ 2 = 4 * (N : ℝ) ^ 2 := by
    push_cast; ring
  linarith

/-- Discrete Fejér Large Sieve upper bound: `∑_{ν} ‖S Z (α_ν)‖^2 ≤ 8 N |Z|`. -/
private lemma discrete_large_sieve_upper {κ : Type*} [Fintype κ] {N P : ℕ} {p : κ → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hPpos : 0 < P) (hPub : ∀ i, p i ≤ P) (hN : P ^ 2 < N)
    (Z : Finset ℕ) (hZ : Z ⊆ Finset.Icc 1 N) :
    ∑ ν : FareyIdx p, Complex.normSq (S Z (fareyVal ν)) ≤ 8 * (N : ℝ) * (Z.card : ℝ) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let T : ℝ := ∑ ν : FareyIdx p, Complex.normSq (S Z (fareyVal ν))
  let y : FareyIdx p → ℂ := fun ν => conj (S Z (fareyVal ν))
  have hT_re : T = ∑ n ∈ Z, (∑ ν : FareyIdx p, y ν * e ((n : ℝ) * fareyVal ν)).re := by
    dsimp [T, y, S]
    have h1 : ∀ ν : FareyIdx p,
        Complex.normSq (∑ n ∈ Z, e ((n : ℝ) * fareyVal ν)) =
          (conj (∑ n ∈ Z, e ((n : ℝ) * fareyVal ν)) * ∑ n ∈ Z, e ((n : ℝ) * fareyVal ν)).re := by
      intro ν
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [h1, Finset.mul_sum, ← Complex.re_sum]
    rw [Finset.sum_comm]
  have hT_le_norm : T ≤ ∑ n ∈ Z, ‖∑ ν : FareyIdx p, y ν * e ((n : ℝ) * fareyVal ν)‖ := by
    rw [hT_re]
    exact Finset.sum_le_sum fun n _ => Complex.re_le_norm _
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hCS : T ^ 2 ≤ (Z.card : ℝ) *
      ∑ n ∈ Z, Complex.normSq (∑ ν : FareyIdx p, y ν * e ((n : ℝ) * fareyVal ν)) := by
    calc T ^ 2
        ≤ (∑ n ∈ Z, ‖∑ ν : FareyIdx p, y ν * e ((n : ℝ) * fareyVal ν)‖) ^ 2 :=
          pow_le_pow_left₀ hT_nonneg hT_le_norm 2
      _ ≤ (Z.card : ℝ) * ∑ n ∈ Z, ‖∑ ν : FareyIdx p, y ν * e ((n : ℝ) * fareyVal ν)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq Z _
      _ = (Z.card : ℝ) *
          ∑ n ∈ Z, Complex.normSq (∑ ν : FareyIdx p, y ν * e ((n : ℝ) * fareyVal ν)) := by
          simp_rw [Complex.normSq_eq_norm_sq]
  let F : ℝ → ℝ := fun x => Complex.normSq (∑ ν : FareyIdx p, y ν * e (x * fareyVal ν))
  have hF_nonneg : ∀ x, 0 ≤ F x := fun _ => Complex.normSq_nonneg _
  have hinj_bound :
      (N : ℝ) * ∑ n ∈ Z, F (n : ℝ) ≤
        ∑ a ∈ Finset.range (2 * N), ∑ b ∈ Finset.range (2 * N), F ((a : ℝ) - (b : ℝ)) := by
    let ι : ℕ × ℕ → ℕ × ℕ := fun nb => (nb.2 + nb.1, nb.2)
    let G_pair : ℕ × ℕ → ℝ := fun ab => F ((ab.1 : ℝ) - (ab.2 : ℝ))
    have hprod_eq :
        (N : ℝ) * ∑ n ∈ Z, F (n : ℝ) =
          ∑ nb ∈ Z ×ˢ Finset.range N, G_pair (ι nb) := by
      dsimp [G_pair, ι]
      rw [Finset.sum_product]
      calc (N : ℝ) * ∑ n ∈ Z, F (n : ℝ)
          = ∑ n ∈ Z, (N : ℝ) * F (n : ℝ) := Finset.mul_sum _ _ _
        _ = ∑ n ∈ Z, ∑ b ∈ Finset.range N, F (((b + n : ℕ) : ℝ) - (b : ℝ)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            have hsub : ∀ b : ℕ, ((b + n : ℕ) : ℝ) - (b : ℝ) = (n : ℝ) := fun b => by
              push_cast; ring
            simp_rw [hsub, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hinj : Set.InjOn ι ↑(Z ×ˢ Finset.range N) := by
      intro nb₁ _ nb₂ _ heq
      have h2 : nb₁.2 = nb₂.2 := (Prod.mk.inj heq).2
      have h1 : nb₁.2 + nb₁.1 = nb₂.2 + nb₂.1 := (Prod.mk.inj heq).1
      ext <;> omega
    have hsub : (Z ×ˢ Finset.range N).image ι ⊆ Finset.range (2 * N) ×ˢ Finset.range (2 * N) := by
      intro ab hab
      rcases Finset.mem_image.mp hab with ⟨⟨n, b⟩, hnb, rfl⟩
      rcases Finset.mem_product.mp hnb with ⟨hnZ, hb⟩
      have hnIcc := Finset.mem_Icc.mp (hZ hnZ)
      have hb_lt := Finset.mem_range.mp hb
      dsimp [ι]
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    rw [hprod_eq, ← Finset.sum_image (f := G_pair) hinj, ← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hF_nonneg _
  have hfejer_expand :
      ∑ a ∈ Finset.range (2 * N), ∑ b ∈ Finset.range (2 * N), F ((a : ℝ) - (b : ℝ)) =
        ∑ μ : FareyIdx p, ∑ ν : FareyIdx p,
          (y μ * conj (y ν)).re * Complex.normSq (G (2 * N) (fareyVal μ - fareyVal ν)) := by
    have hF_term : ∀ ab : ℕ × ℕ,
        F ((ab.1 : ℝ) - (ab.2 : ℝ)) =
          ∑ μν : FareyIdx p × FareyIdx p,
            (y μν.1 * conj (y μν.2) *
              e (((ab.1 : ℝ) - (ab.2 : ℝ)) * fareyVal μν.1) *
              conj (e (((ab.1 : ℝ) - (ab.2 : ℝ)) * fareyVal μν.2))).re := by
      intro ab
      dsimp [F]
      have hmul :
          Complex.normSq (∑ ν : FareyIdx p, y ν * e (((ab.1 : ℝ) - (ab.2 : ℝ)) * fareyVal ν)) =
            ((∑ μ : FareyIdx p, y μ * e (((ab.1 : ℝ) - (ab.2 : ℝ)) * fareyVal μ)) *
              conj (∑ ν : FareyIdx p, y ν * e (((ab.1 : ℝ) - (ab.2 : ℝ)) * fareyVal ν))).re := by
        rw [Complex.mul_conj, Complex.ofReal_re]
      rw [hmul, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_mul]
      rw [Complex.re_sum]
      simp_rw [Complex.re_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      congr 1
      ring
    rw [← Finset.sum_product']
    simp_rw [hF_term]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [← Complex.re_sum, Finset.sum_product]
    have hfactor :
        (∑ a ∈ Finset.range (2 * N), ∑ b ∈ Finset.range (2 * N),
          y μ * conj (y ν) *
            e (((a : ℝ) - (b : ℝ)) * fareyVal μ) *
            conj (e (((a : ℝ) - (b : ℝ)) * fareyVal ν))) =
          (y μ * conj (y ν)) * ((Complex.normSq (G (2 * N) (fareyVal μ - fareyVal ν)) : ℝ) : ℂ) := by
      have hab : ∀ a b : ℕ,
          y μ * conj (y ν) *
            e (((a : ℝ) - (b : ℝ)) * fareyVal μ) *
            conj (e (((a : ℝ) - (b : ℝ)) * fareyVal ν)) =
          (y μ * conj (y ν)) *
            (e ((a : ℝ) * (fareyVal μ - fareyVal ν)) *
              conj (e ((b : ℝ) * (fareyVal μ - fareyVal ν)))) := by
        intro a b
        have h1 : ((a : ℝ) - (b : ℝ)) * fareyVal μ = (a : ℝ) * fareyVal μ - (b : ℝ) * fareyVal μ := by ring
        have h2 : ((a : ℝ) - (b : ℝ)) * fareyVal ν = (a : ℝ) * fareyVal ν - (b : ℝ) * fareyVal ν := by ring
        have h3 : (a : ℝ) * (fareyVal μ - fareyVal ν) = (a : ℝ) * fareyVal μ - (a : ℝ) * fareyVal ν := by ring
        have h4 : (b : ℝ) * (fareyVal μ - fareyVal ν) = (b : ℝ) * fareyVal μ - (b : ℝ) * fareyVal ν := by ring
        rw [h1, h2, h3, h4, e_sub, e_sub, e_sub, e_sub]
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      simp_rw [hab, ← Finset.mul_sum]
      congr 1
      calc (∑ a ∈ Finset.range (2 * N),
            e ((a : ℝ) * (fareyVal μ - fareyVal ν)) *
              ∑ b ∈ Finset.range (2 * N), conj (e ((b : ℝ) * (fareyVal μ - fareyVal ν))))
          = (G (2 * N) (fareyVal μ - fareyVal ν)) *
              conj (G (2 * N) (fareyVal μ - fareyVal ν)) := by
            rw [← Finset.sum_mul, G, map_sum]
        _ = ((Complex.normSq (G (2 * N) (fareyVal μ - fareyVal ν)) : ℝ) : ℂ) :=
            Complex.mul_conj _
    rw [hfactor]
    simp [Complex.mul_re]
  have hschur :
      ∑ μ : FareyIdx p, ∑ ν : FareyIdx p,
        (y μ * conj (y ν)).re * Complex.normSq (G (2 * N) (fareyVal μ - fareyVal ν)) ≤
        8 * (N : ℝ) ^ 2 * T := by
    have hpair : ∀ μ ν : FareyIdx p,
        (y μ * conj (y ν)).re * Complex.normSq (G (2 * N) (fareyVal μ - fareyVal ν)) ≤
          ((Complex.normSq (y μ) + Complex.normSq (y ν)) / 2) *
            Complex.normSq (G (2 * N) (fareyVal μ - fareyVal ν)) := by
      intro μ ν
      refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
      have h1 : (y μ * conj (y ν)).re ≤ ‖y μ‖ * ‖y ν‖ := by
        calc (y μ * conj (y ν)).re
            ≤ ‖y μ * conj (y ν)‖ := Complex.re_le_norm _
          _ = ‖y μ‖ * ‖conj (y ν)‖ := norm_mul _ _
          _ = ‖y μ‖ * ‖y ν‖ := by rw [Complex.norm_conj (y ν)]
      have h2 : 2 * (‖y μ‖ * ‖y ν‖) ≤ ‖y μ‖ ^ 2 + ‖y ν‖ ^ 2 := by
        nlinarith [sq_nonneg (‖y μ‖ - ‖y ν‖)]
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      linarith
    calc ∑ μ : FareyIdx p, ∑ ν : FareyIdx p,
          (y μ * conj (y ν)).re * Complex.normSq (G (2 * N) (fareyVal μ - fareyVal ν))
        ≤ ∑ μ : FareyIdx p, ∑ ν : FareyIdx p,
          ((Complex.normSq (y μ) + Complex.normSq (y ν)) / 2) *
            Complex.normSq (G (2 * N) (fareyVal μ - fareyVal ν)) :=
          Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => hpair μ ν
      _ = ∑ μ : FareyIdx p,
          Complex.normSq (y μ) *
            ∑ ν : FareyIdx p, Complex.normSq (G (2 * N) (fareyVal μ - fareyVal ν)) := by
          simp_rw [add_div, add_mul, Finset.sum_add_distrib]
          have hsymm :
              (∑ x : FareyIdx p, ∑ ν : FareyIdx p,
                (Complex.normSq (y ν) / 2) * Complex.normSq (G (2 * N) (fareyVal x - fareyVal ν))) =
              (∑ μ : FareyIdx p, ∑ ν : FareyIdx p,
                (Complex.normSq (y μ) / 2) * Complex.normSq (G (2 * N) (fareyVal μ - fareyVal ν))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
            have hneg : fareyVal ν - fareyVal μ = -(fareyVal μ - fareyVal ν) := by ring
            rw [hneg, normSq_G_neg]
          rw [hsymm, ← two_mul]
          simp_rw [← Finset.mul_sum]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          ring
      _ ≤ ∑ μ : FareyIdx p, Complex.normSq (y μ) * (8 * (N : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun μ _ =>
            mul_le_mul_of_nonneg_left (fejer_row_sum_le hp hinj hPpos hPub hN μ) (Complex.normSq_nonneg _)
      _ = 8 * (N : ℝ) ^ 2 * T := by
          rw [← Finset.sum_mul, mul_comm]
          dsimp [T, y]
          simp_rw [Complex.normSq_conj]
  have hNT2 : (N : ℝ) * T ^ 2 ≤ (Z.card : ℝ) * (8 * (N : ℝ) ^ 2 * T) := by
    calc (N : ℝ) * T ^ 2
        ≤ (N : ℝ) * ((Z.card : ℝ) * ∑ n ∈ Z, F (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hCS (le_of_lt hN_pos)
      _ = (Z.card : ℝ) * ((N : ℝ) * ∑ n ∈ Z, F (n : ℝ)) := by ring
      _ ≤ (Z.card : ℝ) * (8 * (N : ℝ) ^ 2 * T) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [← hfejer_expand] at hschur
          exact le_trans hinj_bound hschur
  change T ≤ 8 * (N : ℝ) * (Z.card : ℝ)
  by_cases hT0 : T = 0
  · rw [hT0]; positivity
  · have hT_pos : 0 < T := lt_of_le_of_ne hT_nonneg (Ne.symm hT0)
    have hNT_pos : 0 < (N : ℝ) * T := mul_pos hN_pos hT_pos
    have hmul_le : ((N : ℝ) * T) * T ≤ ((N : ℝ) * T) * (8 * (N : ℝ) * (Z.card : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_left hmul_le hNT_pos

/-- Character orthogonality modulo prime `q`. -/
private lemma sum_e_div_prime {q : ℕ} (hq : q.Prime) (m n : ℕ) :
    ∑ r ∈ Finset.range q, e (((m : ℝ) - (n : ℝ)) * (r : ℝ) / (q : ℝ)) =
      if (m : ZMod q) = (n : ZMod q) then (q : ℂ) else 0 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hzmod : ((m : ZMod q) = (n : ZMod q)) ↔ ((q : ℤ) ∣ (m : ℤ) - (n : ℤ)) := by
    rw [← sub_eq_zero]
    have hcast : ((m : ZMod q) - (n : ZMod q)) = (((m : ℤ) - (n : ℤ) : ℤ) : ZMod q) := by
      push_cast; rfl
    rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  split_ifs with hcong
  · obtain ⟨k, hk⟩ := hzmod.mp hcong
    have hkR : (m : ℝ) - (n : ℝ) = (q : ℝ) * (k : ℝ) := by
      have : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) = (((q : ℤ) * k : ℤ) : ℝ) := by rw [hk]
      push_cast at this
      exact this
    have hterm : ∀ r ∈ Finset.range q,
        e (((m : ℝ) - (n : ℝ)) * (r : ℝ) / (q : ℝ)) = 1 := by
      intro r _
      have hrew : ((m : ℝ) - (n : ℝ)) * (r : ℝ) / (q : ℝ) = ((k * (r : ℤ) : ℤ) : ℝ) := by
        rw [hkR]
        push_cast
        field_simp
      rw [hrew, e_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hndvd : ¬ ((q : ℤ) ∣ (m : ℤ) - (n : ℤ)) := fun h => hcong (hzmod.mpr h)
    let θ : ℝ := ((m : ℝ) - (n : ℝ)) / (q : ℝ)
    have hpow : ∀ r : ℕ, e (((m : ℝ) - (n : ℝ)) * (r : ℝ) / (q : ℝ)) = (e θ) ^ r := by
      intro r
      rw [← e_nat_mul]
      dsimp [θ]
      congr 1; ring
    simp_rw [hpow]
    have hgeom := geom_sum_mul (e θ) q
    have hq_pow : (e θ) ^ q = 1 := by
      rw [← e_nat_mul]
      have hrew : (q : ℝ) * θ = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) := by
        dsimp [θ]; push_cast; field_simp
      rw [hrew, e_int]
    rw [hq_pow, sub_self] at hgeom
    have hne1 : e θ - 1 ≠ 0 := by
      intro heq
      have he1 : e θ = 1 := sub_eq_zero.mp heq
      let k : ℤ := ((m : ℤ) - (n : ℤ)) / (q : ℤ)
      let rem : ℤ := ((m : ℤ) - (n : ℤ)) % (q : ℤ)
      have hdiv : (m : ℤ) - (n : ℤ) = (q : ℤ) * k + rem :=
        (Int.mul_ediv_add_emod ((m : ℤ) - (n : ℤ)) (q : ℤ)).symm
      have hrem0 : 0 ≤ rem := Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hq.ne_zero)
      have hrem_lt : rem < (q : ℤ) := Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hq.pos)
      have hrem_ne : rem ≠ 0 := fun hr0 => hndvd (Int.dvd_of_emod_eq_zero hr0)
      have hθ_decomp : θ = ((rem : ℝ) / (q : ℝ)) + (k : ℝ) := by
        dsimp [θ]
        have hdivR : (m : ℝ) - (n : ℝ) = (q : ℝ) * (k : ℝ) + (rem : ℝ) := by
          have : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) = (((q : ℤ) * k + rem : ℤ) : ℝ) := by rw [hdiv]
          push_cast at this
          exact this
        rw [hdivR]
        field_simp
        ring
      rw [hθ_decomp, e_add_int] at he1
      let u : ℝ := (rem : ℝ) / (q : ℝ)
      have hu_pos : 0 < u := div_pos (by exact_mod_cast lt_of_le_of_ne hrem0 (Ne.symm hrem_ne)) hq_pos
      have hu_lt1 : u < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hrem_lt)
      by_cases hu_half : u ≤ 1 / 2
      · have hlb := norm_e_sub_one_ge (by rw [abs_of_pos hu_pos]; exact hu_pos)
          (by rw [abs_of_pos hu_pos]; exact hu_half)
        rw [he1, sub_self, norm_zero, abs_of_pos hu_pos] at hlb
        linarith
      · have hv_pos : 0 < 1 - u := by linarith
        have hv_half : 1 - u ≤ 1 / 2 := by linarith
        have he_neg : e (-(1 - u)) = 1 := by
          have : -(1 - u) = u + ((-1 : ℤ) : ℝ) := by push_cast; ring
          rw [this, e_add_int]; exact he1
        have hlb := norm_e_sub_one_ge (t := -(1 - u))
          (by rw [abs_neg, abs_of_pos hv_pos]; exact hv_pos)
          (by rw [abs_neg, abs_of_pos hv_pos]; exact hv_half)
        rw [he_neg, sub_self, norm_zero, abs_neg, abs_of_pos hv_pos] at hlb
        linarith
    exact (mul_eq_zero.mp hgeom).resolve_right hne1

/-- Single-prime `ZMod q` Parseval & Cauchy–Schwarz lower bound: `∑_{1 ≤ r < q} ‖S(r / q)‖^2 ≥ |Z|^2 / 3`. -/
private lemma prime_parseval_lower {q : ℕ} (hq : q.Prime)
    (A : Finset (ZMod q)) (hA : A.card = q / 2)
    (Z : Finset ℕ) (havoid : ∀ n ∈ Z, (n : ZMod q) ∉ A) :
    (1 / 3 : ℝ) * (Z.card : ℝ) ^ 2 ≤
      ∑ r ∈ Finset.Ico 1 q, Complex.normSq (S Z ((r : ℝ) / (q : ℝ))) := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  let c : ZMod q → ℕ := fun a => (Z.filter (fun n : ℕ => (n : ZMod q) = a)).card
  have hsum_c : ∑ a : ZMod q, c a = Z.card := by
    dsimp [c]
    rw [← Finset.card_biUnion]
    · congr 1
      ext n
      simp
    · intro a _ b _ hab
      dsimp [Function.onFun]
      rw [Finset.disjoint_filter]
      intro _ _ ha hb
      exact hab (ha.symm.trans hb)
  have hc_zero_on_A : ∀ a ∈ A, c a = 0 := by
    intro a ha
    dsimp [c]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n hn hna
    exact havoid n hn (hna ▸ ha)
  have hsum_compl : ∑ a ∈ Aᶜ, (c a : ℝ) = (Z.card : ℝ) := by
    have hsplit : (∑ a : ZMod q, (c a : ℝ)) = (∑ a ∈ A, (c a : ℝ)) + ∑ a ∈ Aᶜ, (c a : ℝ) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hA0 : ∑ a ∈ A, (c a : ℝ) = 0 :=
      Finset.sum_eq_zero fun a ha => by simp [hc_zero_on_A a ha]
    have htot : ∑ a : ZMod q, (c a : ℝ) = (Z.card : ℝ) := by
      exact_mod_cast hsum_c
    linarith
  have hcompl_card : Aᶜ.card = q - q / 2 := by
    rw [Finset.card_compl, ZMod.card, hA]
  have hcs : (Z.card : ℝ) ^ 2 ≤ ((q - q / 2 : ℕ) : ℝ) * ∑ a : ZMod q, (c a : ℝ) ^ 2 := by
    calc (Z.card : ℝ) ^ 2
        = (∑ a ∈ Aᶜ, (c a : ℝ)) ^ 2 := by rw [hsum_compl]
      _ ≤ (Aᶜ.card : ℝ) * ∑ a ∈ Aᶜ, (c a : ℝ) ^ 2 := sq_sum_le_card_mul_sum_sq Aᶜ _
      _ ≤ ((q - q / 2 : ℕ) : ℝ) * ∑ a : ZMod q, (c a : ℝ) ^ 2 := by
          rw [hcompl_card]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hparseval :
      ∑ r ∈ Finset.range q, Complex.normSq (S Z ((r : ℝ) / (q : ℝ))) =
        (q : ℝ) * ∑ a : ZMod q, (c a : ℝ) ^ 2 := by
    have hterm : ∀ r : ℕ,
        Complex.normSq (S Z ((r : ℝ) / (q : ℝ))) =
          (∑ m ∈ Z, ∑ n ∈ Z, e (((m : ℝ) - (n : ℝ)) * (r : ℝ) / (q : ℝ))).re := by
      intro r
      have hmul :
          Complex.normSq (S Z ((r : ℝ) / (q : ℝ))) =
            (S Z ((r : ℝ) / (q : ℝ)) * conj (S Z ((r : ℝ) / (q : ℝ)))).re := by
        rw [Complex.mul_conj, Complex.ofReal_re]
      rw [hmul]
      dsimp [S]
      rw [map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      rw [← e_sub]
      congr 1
      ring
    simp_rw [hterm, ← Complex.re_sum]
    have hswap :
        (∑ r ∈ Finset.range q, ∑ m ∈ Z, ∑ n ∈ Z,
          e (((m : ℝ) - (n : ℝ)) * (r : ℝ) / (q : ℝ))) =
        ∑ m ∈ Z, ∑ n ∈ Z, ∑ r ∈ Finset.range q,
          e (((m : ℝ) - (n : ℝ)) * (r : ℝ) / (q : ℝ)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
    rw [hswap]
    simp_rw [sum_e_div_prime hq]
    simp_rw [Complex.re_sum]
    have hre_ite : ∀ m n : ℕ,
        (if (m : ZMod q) = (n : ZMod q) then (q : ℂ) else 0).re =
          if (m : ZMod q) = (n : ZMod q) then (q : ℝ) else 0 := by
      intro m n
      split_ifs <;> simp
    simp_rw [hre_ite]
    have h1 : ∀ m : ℕ,
        (∑ n ∈ Z, if (m : ZMod q) = (n : ZMod q) then (q : ℝ) else 0) =
          (q : ℝ) * (c (m : ZMod q) : ℝ) := by
      intro m
      dsimp [c]
      have : (∑ n ∈ Z, if (m : ZMod q) = (n : ZMod q) then (q : ℝ) else 0) =
          ∑ _n ∈ Z.filter (fun n : ℕ => (n : ZMod q) = (m : ZMod q)), (q : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hmn : (m : ZMod q) = (n : ZMod q)
        · simp [hmn]
        · have hnm : (n : ZMod q) ≠ (m : ZMod q) := Ne.symm hmn
          simp [hmn, hnm]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    have hfiber :
        ∑ m ∈ Z, (c (m : ZMod q) : ℝ) =
          ∑ a : ZMod q, ∑ m ∈ Z.filter (fun n : ℕ => (n : ZMod q) = a), (c (m : ZMod q) : ℝ) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext m; simp
      · intro a _ b _ hab
        dsimp [Function.onFun]
        rw [Finset.disjoint_filter]
        intro _ _ ha hb; exact hab (ha.symm.trans hb)
    rw [hfiber]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hconst :
        ∑ m ∈ Z.filter (fun n : ℕ => (n : ZMod q) = a), (c (m : ZMod q) : ℝ) =
          ∑ _m ∈ Z.filter (fun n : ℕ => (n : ZMod q) = a), (c a : ℝ) :=
      Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    dsimp [c]
    ring
  have hrange_split : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    have := hq.pos
    omega
  have h0_notin : (0 : ℕ) ∉ Finset.Ico 1 q := by simp
  have hS0 : Complex.normSq (S Z ((0 : ℕ) / (q : ℝ))) = (Z.card : ℝ) ^ 2 := by
    have : S Z ((0 : ℕ) / (q : ℝ)) = (Z.card : ℂ) := by
      simp [S, e_zero]
    rw [this, Complex.normSq_natCast]
    ring
  rw [hrange_split, Finset.sum_insert h0_notin, hS0] at hparseval
  have hq2 : 2 ≤ q := hq.two_le
  have hratio_nat : q - q / 2 ≤ 3 * (q / 2) := by omega
  have hratio : ((q - q / 2 : ℕ) : ℝ) ≤ 3 * ((q / 2 : ℕ) : ℝ) := by
    exact_mod_cast hratio_nat
  have hrem_pos : (0 : ℝ) < ((q - q / 2 : ℕ) : ℝ) := by
    have : 0 < q - q / 2 := by omega
    exact_mod_cast this
  have hsub_eq : (q : ℝ) - ((q - q / 2 : ℕ) : ℝ) = ((q / 2 : ℕ) : ℝ) := by
    have : q / 2 ≤ q := Nat.div_le_self q 2
    rw [Nat.cast_sub this]
    ring
  nlinarith

/-- Complete proof of `Green44.green_44.variants.less_than_sqrt`. -/
public theorem less_than_sqrt_proof :
    ∀ (N : ℕ) (p : Fin 1000 → ℕ) (A : (i : Fin 1000) → Finset (ZMod (p i))),
      let remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)
      (∀ i, (p i).Prime) →
      StrictMono p →
      (p 999) ^ 2 < N →
      (∀ i, (A i).card = (p i) / 2) →
      10 * remaining.card ≤ N := by
  intro N p A remaining hp hmono hN hA
  have hZ_sub : remaining ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hupper :
      ∑ ν : FareyIdx p, Complex.normSq (S remaining (fareyVal ν)) ≤
        8 * (N : ℝ) * (remaining.card : ℝ) :=
    discrete_large_sieve_upper hp hmono.injective (hp 999).pos
      (fun i => hmono.monotone (Fin.le_last i)) hN remaining hZ_sub
  have hsigma_eq :
      ∑ ν : FareyIdx p, Complex.normSq (S remaining (fareyVal ν)) =
        ∑ i : Fin 1000, ∑ r ∈ Finset.Ico 1 (p i),
          Complex.normSq (S remaining ((r : ℝ) / (p i : ℝ))) := by
    have hsig :
        (∑ ν : FareyIdx p, Complex.normSq (S remaining (fareyVal ν))) =
          ∑ i : Fin 1000, ∑ r : { r : ℕ // r ∈ Finset.Ico 1 (p i) },
            Complex.normSq (S remaining ((r.1 : ℝ) / (p i : ℝ))) :=
      Fintype.sum_sigma (f := fun ν : FareyIdx p => Complex.normSq (S remaining (fareyVal ν)))
    rw [hsig]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_attach (Finset.Ico 1 (p i)) (fun r => Complex.normSq (S remaining ((r : ℝ) / (p i : ℝ))))
  have hlower :
      (1000 / 3 : ℝ) * (remaining.card : ℝ) ^ 2 ≤
        ∑ ν : FareyIdx p, Complex.normSq (S remaining (fareyVal ν)) := by
    rw [hsigma_eq]
    calc (1000 / 3 : ℝ) * (remaining.card : ℝ) ^ 2
        = ∑ _i : Fin 1000, ((1 / 3 : ℝ) * (remaining.card : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            norm_num
            ring
      _ ≤ ∑ i : Fin 1000, ∑ r ∈ Finset.Ico 1 (p i),
            Complex.normSq (S remaining ((r : ℝ) / (p i : ℝ))) := by
          refine Finset.sum_le_sum fun i _ =>
            prime_parseval_lower (hp i) (A i) (hA i) remaining fun n hn =>
              (Finset.mem_filter.mp hn).2 i
  have hcomb : (1000 : ℝ) * (remaining.card : ℝ) ^ 2 ≤ 24 * (N : ℝ) * (remaining.card : ℝ) := by
    linarith
  by_cases hcard0 : remaining.card = 0
  · rw [hcard0]; omega
  · have hpos : (0 : ℝ) < (remaining.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard0)
    have hlin : (1000 : ℝ) * (remaining.card : ℝ) ≤ 24 * (N : ℝ) := by
      nlinarith
    have hnat : 1000 * remaining.card ≤ 24 * N := by
      exact_mod_cast hlin
    omega

end Green44Proofs
