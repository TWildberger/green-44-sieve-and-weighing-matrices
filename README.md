# Green's Open Problem 44 (Sub-Square-Root Variant) & Asymptotic Existence of Weighing Matrices (`Lean v4.36.0`)

Unconditional **Lean `v4.36.0`** formalization over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of two solved research problems in combinatorial number theory and combinatorial matrix theory, aligned character-for-character with [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/tree/e59248cf36535a88c7294aab38b7e07d6efa4d07) commit `e59248cf36535a88c7294aab38b7e07d6efa4d07`.

## Verified Public Theorems (`comparator.json`)

1. **`Green44.green_44.variants.less_than_sqrt`** (*Ben Green, 100 Open Problems, Problem 44 — sub-square-root Large Sieve regime*):
   For every $N \in \mathbb{N}$, every strictly increasing sequence of $1000$ primes $p : \mathrm{Fin}\ 1000 \to \mathbb{N}$ satisfying $(p\ 999)^2 < N$, and every family of forbidden residue sets $A_i \subseteq \mathrm{ZMod}\ (p\ i)$ of cardinality $|A_i| = \lfloor p_i / 2 \rfloor$, the surviving set `remaining := (Finset.Icc 1 N).filter (fun x => ∀ i, (x : ZMod (p i)) ∉ A i)` satisfies `10 * remaining.card ≤ N` (in fact `1000 * remaining.card ≤ 24 * N`).
2. **`WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic`** (*Eades 1976; Geramita–Seberry 1979, Theorem 7.17*):
   For every fixed weight $w \in \mathbb{N}$, `∀ᶠ m in Filter.atTop, ∃ W, IsWeighingMatrix (n := 4 * m) w W`, where `IsWeighingMatrix w W` asserts that $W \in \{-1, 0, 1\}^{4m \times 4m}$ satisfies $W W^{\mathsf{T}} = w I_{4m}$.

## Supporting Proof Modules

- **`Green44Proofs.lean`** (*Purely Finite Discrete Fejér Large Sieve*):
  - Replaces continuous trigonometric integration with the finite injection `(n, b) ↦ (b + n, b)` from `Z × range N` into `range (2N) × range (2N)`, producing the non-negative Dirichlet–Fejér geometric-sum kernel $|G_{2N}(t)|^2 \le 1 / t^2$ on $0 < |t| \le 1/2$ via Jordan's inequality (`Real.le_sin_mul`).
  - Bounds off-diagonal Farey correlations across $\delta = 1 / (p\ 999)^2$-separated fractions $\{r / p_i : 1 \le r < p_i\}$ by elementary telescoping (`sum_inv_sq_well_spaced`), establishing $\sum_{i, r \ge 1} |S(r / p_i)|^2 \le 8 N |Z|$.
  - Proves exact `ZMod (p_i)` character orthogonality (`sum_e_div_prime`) and Cauchy–Schwarz on $A_i^{\mathsf{c}}$, giving $\sum_{1 \le r < p_i} |S(r / p_i)|^2 \ge \frac{1}{3} |Z|^2$ for every prime $p_i \ge 2$ (`1000 |Z| ≤ 24 N`).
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
