# Public Exposition & Specification Audit — Asymptotic Existence of Weighing Matrices (Eades 1976 / Geramita–Seberry Theorem 7.17)

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Upstream Reference:** `google-deepmind/formal-conjectures` commit `e59248cf36535a88c7294aab38b7e07d6efa4d07`

---

## 1. Mathematical Overview

### Projective-Plane Legendre Matrices & Lagrange Four-Square Synthesis for `WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic`

A weighing matrix $W(n, w)$ is an $n \times n$ matrix over $\{-1, 0, 1\}$ satisfying $W W^{\mathsf{T}} = w I_n$. While the full Geramita–Seberry conjecture ($W(4m, w)$ for all $m \ge 1$ and $0 \le w \le 4m$) includes the open Hadamard conjecture at $w = 4m$, Eades (1976) and Geramita–Seberry (1979, Theorem 7.17) proved that for every fixed weight $w$, $W(4m, w)$ exists for all sufficiently large $m$.

`WeighingMatrixProofs.lean` gives an explicit, self-contained algebraic construction:

1. **Power-of-Two Orders $W(4 \cdot 2^w, w)$ (`exists_pow2_wm`):**
   Embedding $W \in \mathbb{Z}^{n \times n}$ into $\mathbb{Q}^{n \times n}$ shows via `mul_eq_one_comm` that $W W^{\mathsf{T}} = w I_n \implies W^{\mathsf{T}} W = w I_n$ (`transpose_mul_self_of_isWM`). Iterating the skew-bordered block operator
   $$W \longmapsto \begin{pmatrix} W & I_n \\ -I_n & W^{\mathsf{T}} \end{pmatrix}$$
   maps $W(n, w) \to W(2n, w + 1)$, producing $W(4 \cdot 2^w, w)$ from $0_{4 \times 4} = W(4, 0)$.
2. **Symmetric Odd-Order Prime-Square Matrices $W(p^2 + p + 1, p^2)$ (`isSymWM_two` & `isSymWM_odd_prime`):**
   - For $p = 2$: the $7 \times 7$ symmetric back-circulant matrix with first row $[-1, 0, 0, 1, 0, 1, 1]$ supported on the complement of a Fano line satisfies $M_2^2 = 4 I_7$.
   - For every odd prime $p$: let $\mathrm{PG2Idx}(p) = (\mathbb{Z}_p \times \mathbb{Z}_p) \oplus \mathbb{Z}_p \oplus \mathrm{Unit}$ parameterize the $p^2 + p + 1$ row-reduced echelon representatives $\{(1, a, b), (0, 1, c), (0, 0, 1)\} \subset \mathbb{Z}_p^3$ of $PG(2, p)$ (`Odd (p^2 + p + 1)`). Defining
     $$(M_p)_{u, v} := \chi_p(u \cdot v) \in \{-1, 0, 1\}$$
     via Mathlib's quadratic character `quadraticChar (ZMod p)` yields a symmetric matrix whose Gram entries satisfy $(p - 1)(M_p^2)_{u, v} = \sum_{x \in \mathbb{Z}_p^3} \chi_p(u \cdot x)\chi_p(v \cdot x)$ via the ray bijection $(\mathbb{Z}_p)^\times \times \mathrm{PG2Idx}(p) \simeq \mathbb{Z}_p^3 \setminus \{0\}$. When $u = v$, each nonzero dot-product fiber has size $p^2$, giving $(p - 1) p^2$; when $u \ne v$, linear independence makes $x \mapsto (u \cdot x, v \cdot x)$ surjective with fiber size $p$, so $\sum_{z \in \mathbb{Z}_p} \chi_p(z) = 0$ (`quadraticChar_sum_zero`) forces $(M_p^2)_{u, v} = 0$.
3. **Lagrange Four-Square Quaternion Synthesis & Coprime Direct-Sum Closure (`exists_odd_mul_wm` & `asymptotic_proof`):**
   Tensor multiplication along `Nat.minFac` produces symmetric odd-order matrices $W(q_s, s^2)$ for every $s \in \mathbb{N}$. Decomposing $w = s_1^2 + s_2^2 + s_3^2 + s_4^2$ via `Nat.sum_four_squares`, lifting the four factors onto $\Omega = \mathrm{Fin}\ q_1 \times \mathrm{Fin}\ q_2 \times \mathrm{Fin}\ q_3 \times \mathrm{Fin}\ q_4$ ($q = q_1 q_2 q_3 q_4$ odd) produces four pairwise-commuting symmetric matrices $(X_1, X_2, X_3, X_4)$, whose $4 \times 4$ quaternion block matrix (`quatMatrix`) is a weighing matrix $W(4q, w)$. Since $\gcd(2^w, q) = 1$, Bézout decomposition (`exists_nat_comb_of_coprime`) expresses every $m \ge 2^w \cdot q$ as $m = u \cdot 2^w + v \cdot q$ ($u, v \in \mathbb{N}$), and block-diagonal direct sums construct $W(4m, w)$.

---

## 2. Computational Audit & Multi-Kernel Parity Verification

### 2.1 Computational Weighing Matrix Thresholds ($0 \le w \le 40$)

All six projective Legendre checks ($p \in \{2, 3, 5, 7, 11, 13\}$, odd orders $7, 13, 31, 57, 133, 183$) and coprime Bézout thresholds `frobenius_constructive_m0` passed $100\%$, alongside explicit 4-circulant Goethals–Seidel zero-NPAF sequences verified up to weight $w = 40$ (`m_0(w) <= 19` for $35 / 41$ weights with base sequence length $\le 7$).

### 2.2 Multi-Kernel & AST Parity Verification

- **Verbatim Upstream Alignment (`Challenge.lean` & `Solution.lean`):**
  - `WeighingMatrix.IsWeighingMatrix` and `WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic` match `FormalConjectures/Wikipedia/WeighingMatrix.lean` character-for-character at `e59248cf36535a88c7294aab38b7e07d6efa4d07`.
- **Axiom & Fresh Kernel Replay (`Audit.lean` & `leanchecker`):**
  - `Audit.lean` enforces byte-for-byte declaration-skeleton parity between `Challenge.lean` and `Solution.lean` and checks that `WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic` depends strictly on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `admit`, `0` `native_decide`), independently replayed via `lake env leanchecker --fresh Solution` (`rc = 0`).
