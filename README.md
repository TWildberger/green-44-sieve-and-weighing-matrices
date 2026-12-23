# Asymptotic Existence of Weighing Matrices (`Lean v4.36.0`)

Unconditional **Lean `v4.36.0`** formalization over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of the Eades (1976) / Geramita–Seberry (1979, Theorem 7.17) asymptotic existence theorem for weighing matrices in combinatorial design theory, aligned character-for-character with [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/tree/e59248cf36535a88c7294aab38b7e07d6efa4d07) commit `e59248cf36535a88c7294aab38b7e07d6efa4d07`.

## Verified Public Theorem (`comparator.json`)

- **`WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic`** (*Eades 1976; Geramita–Seberry 1979, Theorem 7.17*):
  For every fixed weight $w \in \mathbb{N}$, `∀ᶠ m in Filter.atTop, ∃ W, IsWeighingMatrix (n := 4 * m) w W`, where `IsWeighingMatrix w W` asserts that $W \in \{-1, 0, 1\}^{4m \times 4m}$ satisfies $W W^{\mathsf{T}} = w I_{4m}$.

## Supporting Proof Module

- **`WeighingMatrixProofs.lean`** (*Projective-Plane Legendre Matrices, Lagrange Four-Squares & Bézout Coprime Closure*):
  - **`exists_pow2_wm`**: Proves $W^{\mathsf{T}} W = w I_n$ from $W W^{\mathsf{T}} = w I_n$ over $\mathbb{Z}$ via $\mathbb{Q}$-embedding (`mul_eq_one_comm`) and iterates skew-bordered doubling `fromBlocks W 1 (-1) W^T` to obtain $W(4 \cdot 2^w, w)$.
  - **`isSymWM_two` & `isSymWM_odd_prime`**: Constructs symmetric odd-order prime-square weighing matrices $W(p^2 + p + 1, p^2)$ for $p = 2$ ($7 \times 7$ Fano-complement circulant) and every odd prime $p$ (canonical echelon $PG(2, p)$ quadratic-character dot-product matrix $M_{u, v} = \chi_p(u \cdot v)$).
  - **`exists_odd_square_symWM` & `exists_odd_mul_wm`**: Tensor-inducts along `Nat.minFac` to build symmetric odd-order $W(q_s, s^2)$ for every $s \in \mathbb{N}$, decomposes $w = s_1^2 + s_2^2 + s_3^2 + s_4^2$ via `Nat.sum_four_squares`, and synthesizes $W(4 q, w)$ (`Odd q`) via a $4 \times 4$ commuting quaternion block array (`quatMatrix`).
  - **`asymptotic_proof`**: Uses `Nat.Coprime (2^w) q` and Bézout decomposition (`exists_nat_comb_of_coprime`) to build $W(4m, w)$ via block-diagonal direct sums for every $m \ge 2^w \cdot q$.

## Build & Multi-Kernel Audit

```bash
lake exe cache get
LEAN_NUM_THREADS=4 lake build Challenge Solution Audit
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

Axiom footprint verified at compile time by `Audit.lean`: strictly `[propext, Classical.choice, Quot.sound]`, with `0` `sorry`, `0` `admit`, and `0` `native_decide`.
