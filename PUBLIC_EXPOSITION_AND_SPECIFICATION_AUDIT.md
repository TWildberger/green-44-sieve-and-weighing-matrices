# Public Exposition & Specification Audit — Green's Open Problem 44 (Sub-Square-Root Variant) and Asymptotic Existence of Weighing Matrices

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Upstream Reference:** `google-deepmind/formal-conjectures` commit `e59248cf36535a88c7294aab38b7e07d6efa4d07`

---

## 1. Mathematical Overview

### 1.1 Purely Finite Discrete Fejér Large Sieve for `Green44.green_44.variants.less_than_sqrt`

In *100 Open Problems* (Problem 44), Ben Green asks how many integers in $[1, N]$ can survive when $\lfloor p_i / 2 \rfloor$ residue classes modulo $p_i$ are removed across $1,000$ distinct primes $p_0 < p_1 < \dots < p_{999}$. When $(p_{999})^2 < N$, the surviving set
$$Z := \{x \in [1, N] : \forall i \in \mathrm{Fin}\ 1000,\ (x \bmod p_i) \notin A_i\}$$
falls into the sub-square-root Large Sieve regime.

Rather than importing continuous Sobolev integration or Fourier measure theory, `Green44Proofs.lean` establishes an unconditional, purely finite discrete Large Sieve inequality:

1. **Injection Smoothing & Finite Fejér Kernel (`discrete_large_sieve_upper`):**
   Let $\mathcal{F} = \{(i, r) : i \in \mathrm{Fin}\ 1000,\ 1 \le r < p_i\}$, $\alpha_{i, r} = r / p_i \in (0, 1)$, and $S(\alpha) = \sum_{n \in Z} e(n \alpha)$ where $e(t) = \exp(2\pi i t)$. Setting $y_\nu = \overline{S(\alpha_\nu)}$, Cauchy–Schwarz on $Z$ gives
   $$\left(\sum_{\nu \in \mathcal{F}} |S(\alpha_\nu)|^2\right)^2 \le |Z| \sum_{n \in Z} F(n), \qquad F(x) := \left|\sum_{\nu \in \mathcal{F}} y_\nu \, e(x \alpha_\nu)\right|^2 \ge 0.$$
   Because $\iota(n, b) := (b + n, b)$ injects $Z \times \{0, \dots, N - 1\}$ into $\{0, \dots, 2N - 1\}^2$ with $(b + n) - b = n$, summing $F(a - b)$ over $(a, b) \in \{0, \dots, 2N - 1\}^2$ dominates $N \sum_{n \in Z} F(n)$ and factors into the finite Dirichlet–Fejér kernel $G_{2N}(t) = \sum_{a=0}^{2N-1} e(a t)$:
   $$N \sum_{n \in Z} F(n) \le \sum_{\mu, \nu \in \mathcal{F}} \mathrm{Re}(y_\mu \overline{y_\nu}) \, |G_{2N}(\alpha_\mu - \alpha_\nu)|^2.$$
2. **Jordan's Inequality & Farey Telescoping (`fejer_row_sum_le`):**
   For $0 < |t| \le 1/2$, Jordan's inequality (`Real.le_sin_mul`) yields $\|e(t) - 1\| = 2 |\sin(\pi t)| \ge 4 |t| \ge 2 |t|$, so $|G_{2N}(t)|^2 \le 1 / t^2$. Shifting each $\alpha_\nu$ by $\{-1, 0, +1\}$ into $[\alpha_\mu - 1/2, \alpha_\mu + 1/2]$ preserves $G_{2N}$ and maintains pairwise separation $\ge \delta := 1 / p_{999}^2$ because distinct primes are coprime. Elementary telescoping $\sum_{k \ge 1} 1 / k^2 \le 2$ on both sides of $\alpha_\mu$ gives
   $$|G_{2N}(0)|^2 + \sum_{\nu \ne \mu} |G_{2N}(\alpha_\mu - \alpha_\nu)|^2 \le 4 N^2 + 4 p_{999}^4 \le 8 N^2,$$
   and Schur's inequality $2 |y_\mu| |y_\nu| \le |y_\mu|^2 + |y_\nu|^2$ implies $\sum_{\nu \in \mathcal{F}} |S(\alpha_\nu)|^2 \le 8 N |Z|$.
3. **Single-Prime `ZMod` Parseval Lower Bound (`prime_parseval_lower`):**
   For each prime $q = p_i \ge 2$, the residue-count fibers $c(a) = \#\{n \in Z : n \equiv a \pmod q\}$ vanish on $A_i$ ($|A_i| = \lfloor q / 2 \rfloor$). Exact discrete character orthogonality (`sum_e_div_prime`) and Cauchy–Schwarz on $A_i^{\mathsf{c}}$ yield
   $$\sum_{r=1}^{q-1} |S(r / q)|^2 = q \sum_{a \in A_i^{\mathsf{c}}} c(a)^2 - |Z|^2 \ge \frac{\lfloor q / 2 \rfloor}{q - \lfloor q / 2 \rfloor} |Z|^2 \ge \frac{1}{3} |Z|^2$$
   for every prime $q \ge 2$ (`q - q / 2 ≤ 3 * (q / 2)`). Summing over all $1,000$ primes yields $\frac{1000}{3} |Z|^2 \le 8 N |Z|$, hence $1000 |Z| \le 24 N$ and $10 |Z| \le N$ with a $41\times$ safety margin.

---

### 1.2 Projective-Plane Legendre Matrices & Lagrange Four-Square Synthesis for `WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic`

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

## 2. Computational Discovery & Specification Audit

### 2.1 M5 Max Discovery Sweep (`results/m5_max_track3_green44_weighing.json`)

1. **Specification & Supercritical Moiré Audit on Open `Green44.green_44`:**
   In `FormalConjectures/GreensOpenProblems/44.lean`, the open `@[question]` declaration `Green44.green_44` asks whether $(p\ 999)^{10} < N^9$ implies `10 * remaining.card ≤ N` for *arbitrary* strictly increasing $1,000$-tuples of primes. Our 4-worker sweep uncovered a sharp structural separation between `green_44` and `green_44.variants.less_than_sqrt`:
   - Selecting the top $1,000$ primes below $N^{9/10}$ clusters all $p_i$ into a narrow band $[p_0, p_{999}]$ of relative width $(p_{999} - p_0) / p_{999} = O(N^{-9/10} \log N)$, and deleting the upper half $A_i = \{p_i - \lfloor p_i / 2 \rfloor, \dots, p_i - 1\}$ leaves $O(N^{1/10})$ coherent Archimedean Moiré survivor bands $[k p_{999} + 1, k p_0 + \lceil p_0 / 2 \rceil - 1]$ across $[1, N]$:
     - At $N = 100,000$ ($p_0 = 21,397, p_{999} = 31,607 < N^{0.9}$): `top_half_interval` leaves $11,187$ survivors ($11.19\%$) and `greedy_min_deletion_forward` leaves **$16,782$ survivors ($16.78\% > 10\%$)**.
     - At $N = 1,000,000$ ($p_0 = 238,879, p_{999} = 251,179 < N^{0.9}$): `top_half_interval` leaves $403,959$ survivors ($40.40\%$) and `greedy_min_deletion_forward` leaves **$460,742$ survivors ($46.07\% > 10\%$)**.
     - At $N = 12,000,000 > 5^{10}$ ($p_0 = 2,336,207, p_{999} = 2,351,053 < N^{0.9}$): `top_half_interval` leaves **$5,936,795$ survivors ($49.47\% \to 1/2$ as $N \to \infty$)**.
   - By contrast, when $p_0, \dots, p_{999}$ are the *first* $1,000$ primes ($2, 3, \dots, 7919$ at $N = 22,000$), max survivor density across all tested strategies is $0.336\%$ (`74 / 22000`), and in the sub-square-root regime $(p\ 999)^2 < N$ (`green_44.variants.less_than_sqrt`), band drift exceeds $p_0 / 2$ long before $k$ reaches $\sqrt{N}$, so the universal `∀ N` bound `10 * remaining.card ≤ N` holds unconditionally for all $1,000$-tuples of primes below $\sqrt{N}$.
2. **Weighing Matrix Thresholds ($0 \le w \le 40$):**
   All six projective Legendre checks ($p \in \{2, 3, 5, 7, 11, 13\}$, odd orders $7, 13, 31, 57, 133, 183$) and coprime Bézout thresholds `frobenius_constructive_m0` passed $100\%$, alongside explicit 4-circulant Goethals–Seidel zero-NPAF sequences verified up to weight $w = 40$ (`m_0(w) <= 19` for $35 / 41$ weights with base sequence length $\le 7$).

### 2.2 Multi-Kernel & AST Parity Verification

- **Verbatim Upstream Alignment (`Challenge.lean` & `Solution.lean`):**
  - `Green44.green_44.variants.less_than_sqrt` matches `FormalConjectures/GreensOpenProblems/44.lean` character-for-character.
  - `WeighingMatrix.IsWeighingMatrix` and `WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic` match `FormalConjectures/Wikipedia/WeighingMatrix.lean` character-for-character at `e59248cf36535a88c7294aab38b7e07d6efa4d07`.
- **Axiom & Fresh Kernel Replay (`Audit.lean` & `leanchecker`):**
  - `Audit.lean` enforces byte-for-byte declaration-skeleton parity between `Challenge.lean` and `Solution.lean` and checks that both theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `admit`, `0` `native_decide`), independently replayed via `lake env leanchecker --fresh Solution` (`rc = 0`).
