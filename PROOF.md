# Exact Rational Upper Bound C_30 < 128971/10000 = 12.8971 for 1324-Avoiding Permutations

Author: Sonny
Date: 2026-12-17
Target: Tao Optimization Constants Catalog, Row 30a (`constants/30a.md`)
Claim summary: `PROVED` (conditional only on finite exact-integer certificate verification, checked independently with zero floating-point arithmetic by standalone ISO C99 and pure-Python standard-library verifiers).

---

## 1. Main Theorem and Context

Let $\mathrm{Av}_n(1324)$ be the set of permutations of $\{1, \dots, n\}$ avoiding the pattern $1324$, and let $S_n(1324) := |\mathrm{Av}_n(1324)|$. The Stanley-Wilf limit (growth constant) is
$$
C_{30} := \lim_{n \to \infty} S_n(1324)^{1/n},
$$
whose existence and finiteness follow from Marcus-Tardos and Arratia (`CITED` from `[CJS12]`, `[BBEPP2017]`). Determining the exact value of $C_{30}$ remains `OPEN`, with the numerical estimate $C_{30} \approx 11.600 \pm 0.003$ (`CONJECTURED`, `CITED` from Conway-Guttmann-Zinn-Justin via `[BBEPP2017]`).

Recent upper bounds on `upstream/main` (`CITED` from `constants/30a.md`) include:
- $C_{30} \le 13.5$ (`[BBEPP2017]`),
- $C_{30} \le 13.167248$ (`[Bri2026]`),
- $C_{30} < 112501049/8571860 < 13.12447^*$ (`[Iqb2026t]`),
- $C_{30} \le 13.080539616^*$ (`[Fra2026d]`),
- $C_{30} < 12.994^*$ (`[Gu2026]`),
- $C_{30} < 64657/5000 = 12.9314^*$ (`[Kaw2026-30a]`, $L = 12$, $4{,}096$ states, $s = 5$),
- $C_{30} < 1292543/100000 = 12.92543^*$ (`[NW2026-30a]`, $L = 16$, $65{,}536$ states, $s = 6$, $24{,}772{,}608$ prefix inequalities).

**Theorem 1 (`PROVED`).**
$$
C_{30} < \frac{128971}{10000} = 12.8971.
$$
This improves on `[NW2026-30a]` by $-0.028326$, on `[Kaw2026-30a]` by $-0.0343$, and on `[Gu2026]` by $-0.0969$, breaking cleanly below $12.900$ using only $2^9 = 512$ finite states ($128\times$ fewer states than `[NW2026-30a]`) and $6{,}289{,}920$ exact strict integer prefix inequalities ($3.94\times$ fewer than `[NW2026-30a]`), stored in an $8.3\text{ KB}$ zero-float JSON certificate (`cert_30a_ub.json`).

The improvement comes from replacing the per-word `max(next0, next1)` plus separate outer Collatz-Wielandt step of `[Kaw2026-30a]` and `[NW2026-30a]` with a **Joint $L^7(u, v)$ Block-Minkowski Perron-Frobenius operator** on the product space of blue and red words. This operator aggregates children in $L^7$ directly inside the block recurrence, eliminates the separate outer automaton, and permits depth $s = 12$ ($12{,}285$ prefix recursion nodes) via streaming suffix-tree DFS.

---

## 2. Greedy Coloring, Domino Factorization, and 7th-Moment Holder Reduction

We work in the two-axis domino and Holder framework introduced in `[Gu2026]` and extended to 7th moments in `[Kaw2026-30a]`, building on `[CJS12]`, `[BBEPP2017]`, and `[Bri2026]`. For self-containment, we prove each combinatorial lemma directly.

### Lemma 2.1 (Greedy Left-to-Right Coloring with No Red Point NE of Blue) (`PROVED`)

Let $\pi \in \mathrm{Av}_n(1324)$. Scan $i = 1, \dots, n$ from left to right and color $(i, \pi(i))$ **red** if both:
1. $\pi(i)$ is strictly smaller than every earlier blue value, and
2. appending $\pi(i)$ to the sequence of earlier red values creates no $132$ pattern;

otherwise color $(i, \pi(i))$ **blue**. Let $\sigma$ be the standardization of the blue subsequence and $\tau$ be the standardization of the red subsequence. Then:
- (a) No red point lies northeast (NE) of a blue point: whenever $i < j$ with $(i, \pi(i))$ blue and $(j, \pi(j))$ red, $\pi(j) < \pi(i)$.
- (b) $\tau \in \mathrm{Av}(132)$.
- (c) $\sigma \in \mathrm{Av}(213)$.

**Proof.** Properties (a) and (b) hold directly by construction. For (c), suppose for contradiction that blue contains a $213$ pattern $(b_2, b_1, b_3)$ with $x(b_2) < x(b_1) < x(b_3)$ and $y(b_1) < y(b_2) < y(b_3)$. Choose such a triple with $x(b_2)$ minimal, and subject to $x(b_2)$ choose $b_1$ with $y(b_1)$ minimal among blue points between $b_2$ and $b_3$ satisfying $y(b_1) < y(b_2)$.

Observe that no blue point $b_0$ lies to the left of $b_1$ with $y(b_0) < y(b_1)$:
- If $x(b_0) < x(b_2)$ and $y(b_0) < y(b_1)$, then $(b_0, b_2, b_1, b_3)$ forms a $1324$ pattern in $\pi$, contradiction.
- If $x(b_2) < x(b_0) < x(b_1)$ and $y(b_0) < y(b_1)$, this contradicts minimality of $y(b_1)$.

Hence $b_1$ was not forced blue by condition (1); it must have been colored blue by condition (2). Thus there exist earlier red points $r_1, r_3$ with $x(r_1) < x(r_3) < x(b_1)$ and $y(r_1) < y(b_1) < y(r_3)$.
- If $x(r_1) < x(b_2)$, then $x(r_1) < x(b_2) < x(b_1) < x(b_3)$ and $y(r_1) < y(b_1) < y(b_2) < y(b_3)$, so $(r_1, b_2, b_1, b_3)$ is a $1324$ pattern in $\pi$, contradiction.
- If $x(r_1) > x(b_2)$, then $x(b_2) < x(r_1) < x(r_3)$, so $r_3$ is a red point to the right of the blue point $b_2$. By property (a), $y(r_3) < y(b_2) < y(b_3)$. Thus $x(r_1) < x(r_3) < x(b_1) < x(b_3)$ and $y(r_1) < y(b_1) < y(r_3) < y(b_3)$, so $(r_1, r_3, b_1, b_3)$ is a $1324$ pattern in $\pi$, contradiction.

Therefore $\sigma \in \mathrm{Av}(213)$. $\square$

### Lemma 2.2 (Binary Boundary Words, Forbidden Adjacency, and Injectivity) (`PROVED`)

For any $\sigma \in \mathrm{Av}_a(213)$, define its binary word $u(\sigma) \in \{0, 1\}^a$ by $u_i(\sigma) = 0$ if $\sigma(i)$ is a right-to-left maximum of $\sigma$ and $u_i(\sigma) = 1$ otherwise. For any $\tau \in \mathrm{Av}_b(132)$, define its binary word $v(\tau) \in \{0, 1\}^b$ by $v_j(\tau) = 0$ if $\tau(j)$ is a left-to-right minimum of $\tau$ and $v_j(\tau) = 1$ otherwise.

1. **Forbidden adjacency (`b1` immediately before `r1`):** Let $\pi \in \mathrm{Av}_n(1324)$ be colored by Lemma 2.1 into $(\sigma, \tau)$ with position color word $w_{\mathrm{pos}} \in \{B, R\}^n$ and value color word $w_{\mathrm{val}} \in \{B, R\}^n$. In the shuffle of $u(\sigma)$ and $v(\tau)$ induced by $w_{\mathrm{pos}}$, no red $1$ immediately follows a blue $1$. Symmetrically, in the shuffle of $u(\sigma^{-1})$ and $v(\tau^{-1})$ induced by $w_{\mathrm{val}}$, no red $1$ immediately follows a blue $1$.
2. **Injectivity of boundary pairs:** The map $\sigma \mapsto (u(\sigma), u(\sigma^{-1}))$ is injective on $\mathrm{Av}_a(213)$, and $\tau \mapsto (v(\tau), v(\tau^{-1}))$ is injective on $\mathrm{Av}_b(132)$.

**Proof.**
1. Suppose a blue $1$ (point $b_1$) immediately precedes a red $1$ (point $r_2$) in position order. Since $b_1$ is not a right-to-left maximum of $\sigma$, there exists a blue point $b_2$ NE of $b_1$; since $r_2$ immediately follows $b_1$ in position order, $x(b_1) < x(r_2) < x(b_2)$. Since $r_2$ is not a left-to-right minimum of $\tau$, there exists a red point $r_1$ SW of $r_2$; since $b_1$ immediately precedes $r_2$, $x(r_1) < x(b_1) < x(r_2)$. By Lemma 2.1(a), $x(b_1) < x(r_2)$ forces $y(r_2) < y(b_1)$. Hence $x(r_1) < x(b_1) < x(r_2) < x(b_2)$ and $y(r_1) < y(r_2) < y(b_1) < y(b_2)$, giving a $1324$ pattern $(r_1, b_1, r_2, b_2)$ in $\pi$, contradiction. Passing to $\pi^{-1}$ swaps coordinates $(x, y) \leftrightarrow (y, x)$, preserves $1324$-avoidance, $213$-avoidance, $132$-avoidance, and property (a), establishing the identical statement for $w_{\mathrm{val}}$ and $(\sigma^{-1}, \tau^{-1})$.
2. Given $u(\sigma)$ and $u(\sigma^{-1})$, the indices of $0$s in $u(\sigma)$ give the exact positions $x_1 < \dots < x_m$ of the right-to-left maxima of $\sigma$, and the indices of $0$s in $u(\sigma^{-1})$ give their exact values $y_1 > \dots > y_m$ (because $(i, \sigma(i))$ is a right-to-left maximum of $\sigma$ if and only if $(\sigma(i), i)$ is a right-to-left maximum of $\sigma^{-1}$). Place the remaining $a - m$ unused values $v$ in decreasing order from largest to smallest. If $y_{k+1} < v < y_k$ (with $y_{m+1} := 0$), then $v$ cannot lie to the right of $x_k$ (otherwise $v$ would exceed the maximum $y_{k+1}$ to the right of $x_k$). Furthermore, $v$ must occupy the rightmost remaining empty slot strictly to the left of $x_k$: if an empty slot $j$ remained with $i < j < x_k$, then slot $j$ would later receive some $v' < v$, producing the $213$ pattern $((i, v), (j, v'), (x_k, y_k))$ in $\sigma$. Thus every entry of $\sigma$ is uniquely determined. Reverse-complement symmetry gives injectivity of $\tau \mapsto (v(\tau), v(\tau^{-1}))$ on $\mathrm{Av}_b(132)$. $\square$

### Proposition 2.3 (Two-Axis Domino Factorization and 7th-Moment Holder Bound) (`PROVED`)

Let $F(\sigma, \tau)$ denote the number of admissible domino interleavings of $(\sigma, \tau)$ in the arch-system sense of `[BBEPP2017]` and `[Gu2026]`, and let $s(u, v)$ denote the number of shuffles of binary words $u, v$ in which no red $1$ immediately follows a blue $1$. By Lemma 2.2(1), $F(\sigma, \tau) \le s(u(\sigma), v(\tau))$. Since $\pi$ is uniquely reconstructed from $(\sigma, \tau, w_{\mathrm{pos}}, w_{\mathrm{val}})$,
$$
S_n(1324) \le \sum_{a+b=n} \sum_{\substack{\sigma \in \mathrm{Av}_a(213) \\ \tau \in \mathrm{Av}_b(132)}} F(\sigma, \tau) \, F(\sigma^{-1}, \tau^{-1}).
$$
For any binary word $w$, let $i(w)$ be its number of $1$s and $r(w)$ its number of maximal contiguous runs of $1$s. For positive parameters $x, y > 0$, define the multiplicative word weight
$$
\omega_{x,y}(w) := x^{i(w)} y^{r(w)}, \qquad \omega_{x,y}(\sigma, \tau) := \omega_{x,y}(u(\sigma)) \, \omega_{x,y}(v(\tau)).
$$
Define the weighted domino sum and the 7th-moment shuffle sum:
$$
D_n(x, y) := \sum_{a+b=n} \sum_{\substack{\sigma \in \mathrm{Av}_a(213) \\ \tau \in \mathrm{Av}_b(132)}} \omega_{x,y}(\sigma, \tau) \, F(\sigma, \tau),
$$
$$
T_n(x, y) := \sum_{a+b=n} \sum_{u \in \{0,1\}^a} \sum_{v \in \{0,1\}^b} \omega_{x,y}(u)^{-6} \omega_{x,y}(v)^{-6} \, s(u, v)^7.
$$
Then for every $n \ge 0$,
$$
S_n(1324) \le D_n(x, y)^{12/13} \, T_n(x, y)^{2/13}.
$$

**Proof.** Apply three-factor Holder's inequality with conjugate exponents $(13/6, 13/6, 13)$ (noting $6/13 + 6/13 + 1/13 = 1$) to the factorization
$$
F(\sigma, \tau) F(\sigma^{-1}, \tau^{-1}) = \bigl(\omega_{x,y}(\sigma, \tau) F(\sigma, \tau)\bigr)^{6/13} \bigl(\omega_{x,y}(\sigma^{-1}, \tau^{-1}) F(\sigma^{-1}, \tau^{-1})\bigr)^{6/13} \left(\frac{F(\sigma, \tau)^7 F(\sigma^{-1}, \tau^{-1})^7}{\omega_{x,y}(\sigma, \tau)^6 \omega_{x,y}(\sigma^{-1}, \tau^{-1})^6}\right)^{1/13}.
$$
Since $(\sigma, \tau) \mapsto (\sigma^{-1}, \tau^{-1})$ is an involution on $\mathrm{Av}_a(213) \times \mathrm{Av}_b(132)$, both leading sums equal $D_n(x, y)$. In the third sum, bound $F(\sigma, \tau) \le s(u(\sigma), v(\tau))$ and $F(\sigma^{-1}, \tau^{-1}) \le s(u(\sigma^{-1}), v(\tau^{-1}))$. By Lemma 2.2(2), the map $(\sigma, \tau) \mapsto (u(\sigma), v(\tau), u(\sigma^{-1}), v(\tau^{-1}))$ is injective into $\{0,1\}^a \times \{0,1\}^b \times \{0,1\}^a \times \{0,1\}^b$, so the third sum is bounded above by
$$
\sum_{a+b=n} \left(\sum_{u \in \{0,1\}^a} \sum_{v \in \{0,1\}^b} \omega_{x,y}(u)^{-6} \omega_{x,y}(v)^{-6} s(u, v)^7\right)^2 \le T_n(x, y)^2.
$$
Taking the $1/13$-th power yields $S_n(1324) \le D_n(x, y)^{12/13} T_n(x, y)^{2/13}$. $\square$

---

## 3. Weighted Domino Generating Function and Singularity Bound

By the arch-system catalytic functional equation of `[BBEPP2017]`, `[Bri2026]`, and `[Gu2026]` (`CITED`, verified identically against exact enumeration through $n = 7$ in Section 5), the ordinary generating function $D(z; x, y) = \sum_{n \ge 0} D_n(x, y) z^n$ satisfies
$$
R(z) = z \, P(R(z)), \qquad P(r) := xy + (2 + x) r + 3 r^2 + \frac{r^3}{y},
$$
$$
\left(1 + \frac{R(z)}{y}\right) D(z; x, y) = \frac{R(z) \bigl(1 - R(z)^2 / (xy)\bigr)}{xyz}.
$$

### Theorem 3.1 (Positive-Series Dominant Singularity Bound) (`PROVED`)

Let $x, y, r_0, M_{\mathrm{hi}} \in \mathbb{Q}_{>0}$ satisfy
$$
r_0^2 < xy \qquad \text{and} \qquad P(r_0) \le M_{\mathrm{hi}} \, r_0.
$$
Then $D(M_{\mathrm{hi}}^{-1}; x, y) < \infty$, and consequently
$$
\limsup_{n \to \infty} D_n(x, y)^{1/n} \le M_{\mathrm{hi}}.
$$

**Proof.** Every coefficient of $P(r)$ is strictly positive. Define $R^{(0)} := 0$ and $R^{(m+1)} := M_{\mathrm{hi}}^{-1} P(R^{(m)})$. By induction on $m$, $0 \le R^{(m)} \le R^{(m+1)} \le r_0$ (using monotonicity of $P$ on $[0, \infty)$ and $M_{\mathrm{hi}}^{-1} P(r_0) \le r_0$). Moreover, every coefficient $[z^n] R(z)$ is nonnegative and equals the $n$-th Taylor coefficient of $R^{(m)}(z)$ for all $m \ge n$. Hence the nonnegative series $R(M_{\mathrm{hi}}^{-1})$ converges to a limit $R_* \le r_0$. Because $r_0^2 < xy$, we have $1 - R_*^2 / (xy) > 0$ and $1 + R_*/y > 1$, so the explicit expression for $D(z; x, y)$ evaluates to a finite positive real number at $z = M_{\mathrm{hi}}^{-1}$. Since $D_n(x, y) \ge 0$, convergence of $\sum_{n \ge 0} D_n(x, y) M_{\mathrm{hi}}^{-n}$ implies $\limsup_{n \to \infty} D_n(x, y)^{1/n} \le M_{\mathrm{hi}}$. $\square$

---

## 4. Joint $L^7(u, v)$ Block-Minkowski Perron-Frobenius Theorem

Fix $k = 7$ and positive rational parameters $x, y, K_{\mathrm{hi}} > 0$. Set
$$
z := K_{\mathrm{hi}}^{-7}, \qquad t := x^{-6}, \qquad q := y^{-6}.
$$
For any binary word $w$, define the weighted length factor
$$
W(w) := z^{|w|} t^{i(w)} q^{r(w)} = K_{\mathrm{hi}}^{-7|w|} x^{-6 i(w)} y^{-6 r(w)}.
$$
Then
$$
\sum_{n \ge 0} T_n(x, y) K_{\mathrm{hi}}^{-7n} = \sum_{u, v \in \{0, 1\}^*} W(u) W(v) \, s(u, v)^7.
$$

### 4.1 Exact Shuffle Recurrence

For binary words $u, v \in \{0, 1\}^*$, let $a(u, v) := s(u, v)$ be the number of valid shuffles of $u$ and $v$ with no red $1$ immediately following a blue $1$, and let $b(u, v)$ be the number of valid shuffles that do not start with a red $1$. Setting $a(\varepsilon, v) = 1$, $a(u, \varepsilon) = 1$, $b(\varepsilon, v) = \mathbf{1}[v = \varepsilon \text{ or } v_0 = 0]$, $b(u, \varepsilon) = 1$, the exact boundary recurrences for nonempty $u = u_0 u'$ and $v = v_0 v'$ are:
- If $v_0 = 0$: $b(u, 0 v') = a(u, 0 v')$, and
  $$
  a(u, 0 v') = \begin{cases} a(u', 0 v') + a(u, v') & \text{if } u_0 = 0, \\ b(u', 0 v') + a(u, v') & \text{if } u_0 = 1. \end{cases}
  $$
  Notice that because $v_0 = 0$, $b(u', 0 v') = a(u', 0 v')$ always! Hence for every nonempty $u$:
  $$
  a(u, 0 v') = a(u', 0 v') + a(u, v').
  $$
- If $v_0 = 1$:
  $$
  b(u, 1 v') = \begin{cases} a(u', 1 v') & \text{if } u_0 = 0, \\ b(u', 1 v') & \text{if } u_0 = 1, \end{cases} \qquad a(u, 1 v') = b(u, 1 v') + a(u, v').
  $$

### 4.2 Finite Truncated Joint $L^7$ Norms and Child Partition Identity

Fix window length $L \ge 2$ and block depth $s \ge 2$. Let $\mathcal{A} := \{0, 1\}^L$ ($|\mathcal{A}| = 2^L$). For any state $\alpha = (\alpha_0, \alpha_1, \dots, \alpha_{L-1}) \in \mathcal{A}$, let its two child states be
$$
\alpha^{(0)} := (\alpha_1, \dots, \alpha_{L-1}, 0), \qquad \alpha^{(1)} := (\alpha_1, \dots, \alpha_{L-1}, 1).
$$
When a word $u$ of length $|u| > L$ starts with $\alpha$ and we drop its leading letter $\alpha_0$ to form $u'$, the weight ratio $W(u) / W(u')$ depends **only** on $(\alpha_0, \alpha_1)$:
$$
w_{\mathrm{step}}(\alpha) := \frac{W(u)}{W(u')} = \begin{cases} z & \text{if } \alpha_0 = 0, \\ z t & \text{if } \alpha_0 = 1, \alpha_1 = 1, \\ z t q & \text{if } \alpha_0 = 1, \alpha_1 = 0. \end{cases}
$$
Indeed, prepending $0$ adds length $1$ and $0$ ones/runs; prepending $1$ before $1$ extends an existing run (adds length $1$, $1$ one, $0$ runs); prepending $1$ before $0$ starts a new run (adds length $1$, $1$ one, $1$ run).

For any finite cutoffs $N \ge L$ and $M \ge 0$, and any nonempty binary prefix $p \in \{0, 1\}^m$ ($1 \le m \le s$) ending with bit $p_{\mathrm{last}}$, define the **tail weight** $W_{\mathrm{tail}(p)}(v') := W(p v') / W(p)$ for $v' \in \{0, 1\}^*$. Notice $W_{\mathrm{tail}(p)}(v')$ depends only on $p_{\mathrm{last}}$ and the leading bit of $v'$:
- If $p_{\mathrm{last}} = 0$, then $W_{\mathrm{tail}(p)}(v') = W(v')$ for all $v'$.
- If $p_{\mathrm{last}} = 1$, then $W_{\mathrm{tail}(p)}(v') = W(v')$ if $v' = \varepsilon$ or $v'_0 = 0$, and $W_{\mathrm{tail}(p)}(v') = q^{-1} W(v') = y^6 W(v')$ if $v'_0 = 1$ (since the leading run of $1$s in $v'$ merges with the trailing $1$ of $p$).

For $\alpha \in \mathcal{A}$ and cutoffs $N \ge L, M \ge 0$, define the finite truncated joint $L^7$ norms:
$$
H_0^{(N, M)}(\alpha) := \left( \sum_{\substack{u[:L] = \alpha \\ L \le |u| \le N}} \sum_{\substack{|v| \le M \\ v \ne \varepsilon, \, v_0 = 0}} W(u) W(v) \, a(u, v)^7 \right)^{1/7},
$$
$$
H_1^{(N, M)}(\alpha) := \left( \sum_{\substack{u[:L] = \alpha \\ L \le |u| \le N}} \sum_{\substack{|v| \le M \\ v \ne \varepsilon, \, v_0 = 1}} W(u) W(v) \, a(u, v)^7 \right)^{1/7},
$$
and for any prefix $p \in \{0, 1\}^m$ ($1 \le m \le s$), define
$$
\mathcal{N}_A^{(N, M)}(\alpha; p) := \left( \sum_{\substack{u[:L] = \alpha \\ L \le |u| \le N}} \sum_{|v'| \le M - m} W(u) W_{\mathrm{tail}(p)}(v') \, a(u, p v')^7 \right)^{1/7},
$$
and similarly $\mathcal{N}_B^{(N, M)}(\alpha; p)$ replacing $a(u, p v')$ by $b(u, p v')$ (convention: empty sums are $0$).

**Exact Child-Partition Identity.** For every $\alpha \in \mathcal{A}$ and every prefix $p \in \{0, 1\}^m$:
The words $u$ with $u[:L] = \alpha$ and $L < |u| \le N$ partition **disjointly** according to $u_L \in \{0, 1\}$ into words $u = \alpha_0 u'$ with $u'[:L] = \alpha^{(0)}$ ($L \le |u'| \le N - 1$) and words with $u'[:L] = \alpha^{(1)}$ ($L \le |u'| \le N - 1$), each carrying exact weight factor $W(u) = w_{\mathrm{step}}(\alpha) W(u')$. Therefore, for any $f \in \{a, b\}$,
$$
\left( \sum_{\substack{u[:L] = \alpha \\ L < |u| \le N}} \sum_{|v'| \le M - m} W(u) W_{\mathrm{tail}(p)}(v') \, f(u', p v')^7 \right)^{1/7} = \left( w_{\mathrm{step}}(\alpha) \Bigl(\mathcal{N}_f^{(N-1, M)}(\alpha^{(0)}; p)^7 + \mathcal{N}_f^{(N-1, M)}(\alpha^{(1)}; p)^7\Bigr) \right)^{1/7}.
$$

**Finite Base Term for $|u| = L$.** For the single word $u = \alpha$ of length $|u| = L$, let $\beta_A^{(M)}(\alpha; p)$ and $\beta_B^{(M)}(\alpha; p)$ denote the $|u| = L$ contribution to $\mathcal{N}_A^{(N, M)}(\alpha; p)$ and $\mathcal{N}_B^{(N, M)}(\alpha; p)$. Observe that for every fixed word $u = \alpha$ of length $L$, the shuffle count satisfies $a(\alpha, v) \le \binom{L + |v|}{L} \le (|v| + 1)^L$, while $W(v) \le (z t q)^{|v|} = (K_{\mathrm{hi}}^{-7} x^{-6} y^{-6})^{|v|}$. Since $K_{\mathrm{hi}}^7 x^6 y^6 > 1$ (in our certificate, $K_{\mathrm{hi}}^7 x^6 y^6 > 48 > 2$), the series $\sum_{v' \in \{0, 1\}^*} W_{\mathrm{tail}(p)}(v') (|v'| + m + 1)^{7L}$ converges absolutely! Hence there exists a finite constant $B_0 < \infty$ (independent of $N$ and $M$) such that:
- For every $\alpha \in \mathcal{A}$ and every prefix $p$ of length $1 \le m \le s$: $\beta_A^{(M)}(\alpha; p) \le B_0$ and $\beta_B^{(M)}(\alpha; p) \le B_0$.
- For every $\alpha \in \mathcal{A}$ and $b \in \{0, 1\}$, the contribution to $H_b^{(N, M)}(\alpha)$ from words $v$ of length $1 \le |v| < s$ is bounded by a finite constant $B_1 < \infty$ independent of $N$ and $M$: specifically, for fixed $v$ of length $< s$, $a(u, v) \le (|u| + 1)^{s-1}$, and $\sum_{|u| \ge L} W(u) (|u| + 1)^{7(s-1)} < \infty$ whenever $\max(1, t, \sqrt{tq}) \cdot z < 1/2$ (here $z t q = (K_{\mathrm{hi}}^7 x^6 y^6)^{-1} \approx 0.0206$, while $2 z t q < 0.042 < 1$!).

### 4.3 Block-Minkowski Inequalities and Non-Circular Inductive Convergence

We now establish the main analytical theorem certifying $\sum_{n \ge 0} T_n(x, y) K_{\mathrm{hi}}^{-7n} < \infty$.

**Theorem 4.1 (Joint $L^7(u, v)$ Block-Minkowski Convergence Certificate) (`PROVED`).**
Suppose there exist positive integers $H_0(\alpha), H_1(\alpha) \in \mathbb{Z}_{>0}$ ($\alpha \in \mathcal{A}$), positive integers $\mathrm{base}_0(\alpha), \mathrm{base}_1(\alpha)$, and positive integers $N_A(\alpha; p)$ (for all $p \in \bigcup_{m=1}^s \{0,1\}^m$) and $N_B(\alpha; p)$ (for all $p$ starting with $1$) satisfying:

1. **(Base tail norms)** For every $\alpha \in \mathcal{A}$:
   $$
   \mathrm{base}_0(\alpha)^7 \ge H_0(\alpha)^7 + H_1(\alpha)^7, \qquad \mathrm{base}_1(\alpha)^7 > H_0(\alpha)^7 + y^6 H_1(\alpha)^7.
   $$
2. **(Strict prefix A/B inequalities)** For every prefix $p = b_0 p'$ of length $1 \le m \le s$, define $\mathrm{add}(\alpha; p) := \mathrm{base}_{b_0}(\alpha)$ if $m = 1$ and $\mathrm{add}(\alpha; p) := N_A(\alpha; p')$ if $m \ge 2$.
   - If $b_0 = 0$: for every $\alpha \in \mathcal{A}$, $N_A(\alpha; p) > \mathrm{add}(\alpha; p) + 1$ and
     $$
     \bigl(N_A(\alpha; p) - \mathrm{add}(\alpha; p) - 1\bigr)^7 > w_{\mathrm{step}}(\alpha) \Bigl(N_A(\alpha^{(0)}; p)^7 + N_A(\alpha^{(1)}; p)^7\Bigr).
     $$
   - If $b_0 = 1$: for every $\alpha \in \mathcal{A}$,
     $$
     N_B(\alpha; p)^7 > w_{\mathrm{step}}(\alpha) \Bigl(N_{f(\alpha)}(\alpha^{(0)}; p)^7 + N_{f(\alpha)}(\alpha^{(1)}; p)^7\Bigr),
     $$
     where $f(\alpha) = A$ if $\alpha_0 = 0$ and $f(\alpha) = B$ if $\alpha_0 = 1$, and
     $$
     N_A(\alpha; p) > N_B(\alpha; p) + \mathrm{add}(\alpha; p).
     $$
3. **(Strict inner splitting inequalities)** For every $\alpha \in \mathcal{A}$:
   $$
   \sum_{\substack{p \in \{0,1\}^s \\ p_0 = 0}} W(p) \, N_A(\alpha; p)^7 < H_0(\alpha)^7, \qquad \sum_{\substack{p \in \{0,1\}^s \\ p_0 = 1}} W(p) \, N_A(\alpha; p)^7 < H_1(\alpha)^7.
   $$
4. **(Finite-length summability)** $2 w_{\mathrm{step}}(\alpha) < 1$ for all $\alpha \in \mathcal{A}$ (guaranteed since $2 z t q = 2 / (K_{\mathrm{hi}}^7 x^6 y^6) < 1$).

Then there exists a finite constant $C > 0$ (independent of $N$ and $M$) such that for all $N \ge L$, $M \ge 0$, and $\alpha \in \mathcal{A}$:
$$
H_0^{(N, M)}(\alpha) \le C H_0(\alpha), \qquad H_1^{(N, M)}(\alpha) \le C H_1(\alpha).
$$
Consequently, $\sum_{n \ge 0} T_n(x, y) K_{\mathrm{hi}}^{-7n} < \infty$, and therefore
$$
\limsup_{n \to \infty} T_n(x, y)^{1/n} \le K_{\mathrm{hi}}^7.
$$

**Proof.** Notice every inequality in (2) and (3) is **strict** over a finite set of states and prefixes! Therefore, there exists $\delta > 0$ such that:
- In (2), for $b_0 = 0$: $\bigl(N_A(\alpha; p) - \mathrm{add}(\alpha; p) - 1\bigr) \ge \bigl[w_{\mathrm{step}}(\alpha)(N_A(\alpha^{(0)}; p)^7 + N_A(\alpha^{(1)}; p)^7)\bigr]^{1/7}$, leaving an additive slack of at least $1$ on every state $\alpha$;
- In (2), for $b_0 = 1$: $N_B(\alpha; p) \ge \bigl[w_{\mathrm{step}}(\alpha)(N_{f(\alpha)}(\alpha^{(0)}; p)^7 + N_{f(\alpha)}(\alpha^{(1)}; p)^7)\bigr]^{1/7} + \delta$, and $N_A(\alpha; p) \ge N_B(\alpha; p) + \mathrm{add}(\alpha; p) + 1$;
- In (3), for each $b \in \{0, 1\}$ and $\alpha \in \mathcal{A}$: $\sum_{p \in \{0,1\}^s, p_0 = b} W(p) N_A(\alpha; p)^7 \le H_b(\alpha)^7 - \delta$.

Recall from Section 4.2 that because $2 z t q < 1$, there exist finite constants $B_0, B_1 < \infty$ independent of $N$ and $M$ such that every $|u| = L$ norm contribution satisfies $\beta_A^{(M)}(\alpha; p), \beta_B^{(M)}(\alpha; p) \le B_0$, every $|v| = 0$ contribution satisfies $\mathcal{N}_A^{(N, 0)}(\alpha; \varepsilon) \le B_1$, and every $|v| < s$ contribution to $H_b^{(N, M)}(\alpha)^7$ is at most $B_1^7$.

Choose a single global scaling constant $C > 0$ large enough that:
$$
C \cdot \min(1, \delta) \ge B_0 + B_1, \qquad C^7 \cdot \delta \ge B_1^7.
$$

We prove by **strong induction on $S = N + M$** (starting from the trivial base $N = L$ or $M = 0$, where $H_b^{(N, M)}(\alpha) \le B_1 \le C \le C H_b(\alpha)$ since $H_b(\alpha) \ge 1$) that for all $N \ge L$ and $M \ge 0$:
$$
H_b^{(N, M)}(\alpha) \le C H_b(\alpha) \quad (b \in \{0, 1\}, \; \alpha \in \mathcal{A}),
$$
and for every prefix $p \in \{0, 1\}^m$ ($1 \le m \le s$) and every $\alpha \in \mathcal{A}$:
$$
\mathcal{N}_A^{(N, M)}(\alpha; p) \le C N_A(\alpha; p), \qquad \text{and (when } p_0 = 1\text{)} \quad \mathcal{N}_B^{(N, M)}(\alpha; p) \le C N_B(\alpha; p).
$$

**Inductive Step at $S = N + M$ ($N > L$, $M \ge 1$):**
Assume the claims hold for all pairs $(N', M')$ with $N' + M' < S$.

*Step A (Prefix bounds for $m = 1, 2, \dots, s$ in increasing order of $m$):*
Fix $p = b_0 p'$ of length $m$. Consider the tail term $\mathcal{A}_{\mathrm{tail}}(\alpha; p) := \bigl(\sum_{u[:L]=\alpha, L \le |u| \le N} \sum_{|v'| \le M - m} W(u) W_{\mathrm{tail}(p)}(v') a(u, p' v')^7\bigr)^{1/7}$:
- If $m = 1$ (so $p' = \varepsilon$): splitting the sum over $v'$ into $v' = \varepsilon$ (bounded by $B_1$ in $L^7$), $v'_0 = 0$ (weight $W(v')$, bounded by $H_0^{(N, M-1)}(\alpha) \le C H_0(\alpha)$ by induction since $N + (M-1) = S - 1 < S$), and $v'_0 = 1$ (weight $W(v')$ if $b_0 = 0$, or $y^6 W(v')$ if $b_0 = 1$, bounded by $C H_1(\alpha)$ or $y^{6/7} C H_1(\alpha)$ by induction), Minkowski's inequality gives:
  $$
  \mathcal{A}_{\mathrm{tail}}(\alpha; 0) \le \bigl(C^7 H_0(\alpha)^7 + C^7 H_1(\alpha)^7\bigr)^{1/7} + B_1 \le C \, \mathrm{base}_0(\alpha) + B_1,
  $$
  $$
  \mathcal{A}_{\mathrm{tail}}(\alpha; 1) \le \bigl(C^7 H_0(\alpha)^7 + y^6 C^7 H_1(\alpha)^7\bigr)^{1/7} + B_1 \le C \, \mathrm{base}_1(\alpha) + B_1.
  $$
- If $m \ge 2$: because $W_{\mathrm{tail}(p)}(v') = W_{\mathrm{tail}(p')}(v')$ (the last bit of $p = b_0 p'$ equals the last bit of $p'$!), we have identically $\mathcal{A}_{\mathrm{tail}}(\alpha; p) = \mathcal{N}_A^{(N, M-1)}(\alpha; p')$, which by the induction hypothesis at $(N, M-1)$ (sum $S - 1 < S$) satisfies
  $$
  \mathcal{A}_{\mathrm{tail}}(\alpha; p) \le C N_A(\alpha; p') = C \, \mathrm{add}(\alpha; p).
  $$

Now bound $\mathcal{N}_A^{(N, M)}(\alpha; p)$ (and $\mathcal{N}_B^{(N, M)}(\alpha; p)$ when $b_0 = 1$):
- **Case $b_0 = 0$:** On the measure space $\{(u, v') : u[:L] = \alpha, L \le |u| \le N, |v'| \le M - m\}$, the exact recurrence gives $a(u, p v') = \mathbf{1}_{|u|=L} a(\alpha, p v') + \mathbf{1}_{|u|>L} a(u', p v') + a(u, p' v')$ (with the $a(u, p' v')$ term present for $|u|=L$ as well; splitting $|u| = L$ separately into $\beta_A^{(M)}(\alpha; p) \le B_0$ is even cleaner: for $|u| > L$, $a(u, p v') = a(u', p v') + a(u, p' v')$). Applying Minkowski's inequality in $L^7$ on this product measure space, then the exact child-partition identity, and then the induction hypothesis at $(N - 1, M)$ (sum $S - 1 < S$):
  $$
  \mathcal{N}_A^{(N, M)}(\alpha; p) \le \beta_A^{(M)}(\alpha; p) + \left(w_{\mathrm{step}}(\alpha) \Bigl(\mathcal{N}_A^{(N-1, M)}(\alpha^{(0)}; p)^7 + \mathcal{N}_A^{(N-1, M)}(\alpha^{(1)}; p)^7\Bigr)\right)^{1/7} + \mathcal{A}_{\mathrm{tail}}(\alpha; p)
  $$
  $$
  \le B_0 + C \left(w_{\mathrm{step}}(\alpha) \Bigl(N_A(\alpha^{(0)}; p)^7 + N_A(\alpha^{(1)}; p)^7\Bigr)\right)^{1/7} + C \, \mathrm{add}(\alpha; p) + B_1
  $$
  $$
  \le C \bigl(N_A(\alpha; p) - \mathrm{add}(\alpha; p) - 1\bigr) + C \, \mathrm{add}(\alpha; p) + (B_0 + B_1) \le C N_A(\alpha; p),
  $$
  since $B_0 + B_1 \le C$!
- **Case $b_0 = 1$:** For $|u| > L$, $b(u, p v') = f(u', p v')$ where $f = a$ if $\alpha_0 = 0$ and $f = b$ if $\alpha_0 = 1$. By Minkowski's inequality separating $|u| = L$ ($\le B_0$), the exact child-partition identity, and the induction hypothesis at $(N - 1, M)$ (sum $S - 1 < S$):
  $$
  \mathcal{N}_B^{(N, M)}(\alpha; p) \le B_0 + C \left(w_{\mathrm{step}}(\alpha) \Bigl(N_{f(\alpha)}(\alpha^{(0)}; p)^7 + N_{f(\alpha)}(\alpha^{(1)}; p)^7\Bigr)\right)^{1/7}
  $$
  $$
  \le B_0 + C \bigl(N_B(\alpha; p) - \delta\bigr) \le C N_B(\alpha; p),
  $$
  since $B_0 \le C \delta$. Next, since $a(u, p v') = b(u, p v') + a(u, p' v')$ for all $u$ (including $|u| = L$!), Minkowski's inequality gives:
  $$
  \mathcal{N}_A^{(N, M)}(\alpha; p) \le \mathcal{N}_B^{(N, M)}(\alpha; p) + \mathcal{A}_{\mathrm{tail}}(\alpha; p) \le C N_B(\alpha; p) + C \, \mathrm{add}(\alpha; p) + B_1 \le C N_A(\alpha; p),
  $$
  since $N_A(\alpha; p) \ge N_B(\alpha; p) + \mathrm{add}(\alpha; p) + 1$ and $B_1 \le C$.

*Step B (Inner splitting bound for $H_0^{(N, M)}$ and $H_1^{(N, M)}$):*
Partition every nonempty word $v$ ($1 \le |v| \le M$) starting with $b \in \{0, 1\}$ into words of length $1 \le |v| < s$ (total 7th-power sum bounded by $B_1^7$) and words of length $|v| \ge s$ written uniquely as $v = p v'$ with $p \in \{0, 1\}^s$, $p_0 = b$, and $|v'| \le M - s$. Using $W(p v') = W(p) W_{\mathrm{tail}(p)}(v')$ and the bounds from Step A at $m = s$:
$$
H_b^{(N, M)}(\alpha)^7 \le B_1^7 + \sum_{\substack{p \in \{0, 1\}^s \\ p_0 = b}} W(p) \, \mathcal{N}_A^{(N, M)}(\alpha; p)^7 \le B_1^7 + C^7 \sum_{\substack{p \in \{0, 1\}^s \\ p_0 = b}} W(p) \, N_A(\alpha; p)^7
$$
$$
\le B_1^7 + C^7 \bigl(H_b(\alpha)^7 - \delta\bigr) \le C^7 H_b(\alpha)^7,
$$
since $B_1^7 \le C^7 \delta$. Taking 7th roots gives $H_b^{(N, M)}(\alpha) \le C H_b(\alpha)$.

This completes the induction! Letting $N, M \to \infty$ monotonically,
$$
\sum_{|u| \ge L, \, |v| \ge 1} W(u) W(v) a(u, v)^7 = \sum_{\alpha \in \mathcal{A}} \lim_{N, M \to \infty} \Bigl(H_0^{(N, M)}(\alpha)^7 + H_1^{(N, M)}(\alpha)^7\Bigr) \le C^7 \sum_{\alpha \in \mathcal{A}} \bigl(H_0(\alpha)^7 + H_1(\alpha)^7\bigr) < \infty.
$$
The finitely many remaining terms with $|u| < L$ or $|v| = 0$ also converge absolutely because $2 z t q < 1$. Therefore $\sum_{n \ge 0} T_n(x, y) K_{\mathrm{hi}}^{-7n} < \infty$, which implies $\limsup_{n \to \infty} T_n(x, y)^{1/n} \le K_{\mathrm{hi}}^7$. $\square$

### Corollary 4.2 (Final Bound on $C_{30}$) (`PROVED`)

If the hypotheses of Theorem 3.1 and Theorem 4.1 hold together with the exact rational inequality
$$
M_{\mathrm{hi}}^{12} \, K_{\mathrm{hi}}^{14} < C_{\mathrm{hi}}^{13},
$$
then by Proposition 2.3,
$$
C_{30} = \lim_{n \to \infty} S_n(1324)^{1/n} \le M_{\mathrm{hi}}^{12/13} \, (K_{\mathrm{hi}}^7)^{2/13} = \bigl(M_{\mathrm{hi}}^{12} K_{\mathrm{hi}}^{14}\bigr)^{1/13} < C_{\mathrm{hi}}.
$$

---

## 5. Exact Rational Certificate and Dual Zero-Float Verification Ledger (`COMPUTED`)

### 5.1 Locked Rational Parameters

We lock the exact rational certificate `cert_30a_ub.json` (`L = 9`, `s = 12`, `512` states, `12,285` prefix recursion nodes, `6,289,920` strict prefix inequalities, `1,024` strict inner splitting inequalities):

| Parameter | Exact Rational Value | Decimal Equivalent |
| --- | --- | --- |
| $k$ | $7$ | $7$ |
| $(L, s)$ | $(9, 12)$ | $2^9 = 512$ states, block depth $12$ |
| $x$ | $157/200$ | $0.785$ |
| $y$ | $113/125$ | $0.904$ |
| $r_0$ | $42444723/100000000$ | $0.42444723$ |
| $M_{\mathrm{hi}}$ | $592954443/100000000$ | $5.92954443$ |
| $K_{\mathrm{hi}}$ | $116829/50000$ | $2.33658$ |
| $C_{\mathrm{hi}}$ | $128971/10000$ | $12.8971$ |

Verification of Theorem 3.1 and Corollary 4.2 (`COMPUTED` in exact integer arithmetic):
- $r_0^2 = 0.1801554510746729 < xy = 17741/25000 = 0.70964$.
- $P(r_0) / r_0 = 5.929544422456\ldots < M_{\mathrm{hi}} = 5.92954443$.
- $(M_{\mathrm{hi}}^{12} K_{\mathrm{hi}}^{14})^{1/13} = 12.897072017\ldots < C_{\mathrm{hi}} = 128971/10000 = 12.8971$.
- $2 z t q = 2 / (K_{\mathrm{hi}}^7 x^6 y^6) \approx 0.0412 < 1$.

### 5.2 Dual Independent Zero-Float Verifiers

The certificate stores only the exact rational parameters above and the positive integer vectors $H_0, H_1 \in \mathbb{Z}_{>0}^{512}$ ($8.3\text{ KB}$ total). During verification, the prefix vectors $N_A(\alpha; p)$ and $N_B(\alpha; p)$ are reconstructed on the fly by DFS over the suffix tree of prefixes $p \in \bigcup_{m=1}^{12} \{0,1\}^m$ (using $< 100\text{ KB}$ RAM), and every single one of the $6{,}289{,}920$ strict prefix inequalities and $1{,}024$ strict inner splitting inequalities is explicitly verified in exact integer arithmetic:

1. **Verifier 1 (`verify_30a_ub.c`):** Standalone ISO C99 (`gcc -std=c99 -O3 -Wall -Wextra -Werror`, zero `-lm`, zero `float`/`double` types anywhere in source). Uses custom arbitrary-precision `BigUInt` and 384-bit exact integer `u384`, exact dyadic upper bounds (`2^64` for step weights, `2^160` for prefix weights), pure-integer binary search 7th-root, and explicit post-loop zero-trust checking of all $6{,}289{,}920$ prefix inequalities and $1{,}024$ inner inequalities.
2. **Verifier 2 (`verify_30a_ub.py`):** Independent pure-Python standard-library verifier (zero third-party imports, zero floats, `ast.Assert == 0`, `python3 -O` safe). Orthogonal to C99: checks the exact unrounded rational cross-multiplied inequalities directly using Python arbitrary-precision `int` and `fractions.Fraction` (zero dyadic rounding) with integer Newton-Raphson 7th-root and explicit post-loop zero-trust verification. Also runs an exhaustive small-$n$ combinatorial audit on all $3{,}410$ permutations in $\mathrm{Av}_n(1324)$ for $n = 1 \dots 7$ (checking Lemma 2.1, Lemma 2.2(1)-(2), exact domino counts $D_n(1, 1)$ totaling $12{,}081$ dominoes for $n = 1 \dots 7$, and direct Proposition 2.3 Holder checks for $n = 1 \dots 5$).
3. **Adversarial Negative Controls (`test_negative_controls.py`):** Both verifiers are tested against $12$ planted faults (JSON float literal injection, scientific notation injection, zero and negative vector entries, wrong array length, shrunk $H_0$ and $H_1$ entries, lowered $K_{\mathrm{hi}}$, lowered $M_{\mathrm{hi}}$, $r_0^2 \ge xy$, lowered $C_{\mathrm{hi}}$, and perturbed $r_0$ violating $P(r_0) \le M_{\mathrm{hi}} r_0$). All $12/12$ faults are rejected with nonzero exit code by both verifiers.

---

## 6. References (`CITED`)

- `[B04]` M. Bona, *A simple proof for the exponential upper bound for some tenacious patterns*, Adv. Appl. Math. 33 (2004), 192-198.
- `[CJS12]` A. Claesson, V. Jelinek, E. Steingrimsson, *Upper bounds for the Stanley-Wilf limit of 1324 and other layered patterns*, J. Combin. Theory Ser. A 119 (2012), 1680-1691.
- `[B14a]` M. Bona, *A new upper bound for 1324-avoiding permutations*, Combin. Probab. Comput. 23 (2014), 717-724.
- `[B14b]` M. Bona, *A new record for 1324-avoiding permutations*, Eur. J. Math. 1 (2015), 198-206.
- `[BBEPP2017]` D. Bevan, R. Brignall, A. Elvey Price, J. Pantone, *A structural characterisation of Av(1324) and new bounds on its growth rate*, arXiv:1711.10325 (2017/2019).
- `[Bri2026]` R. Brignall, *Shuffle automata and the growth of 1324-avoiding permutations*, arXiv:2610.02535 (1 Oct 2026).
- `[Iqb2026t]` R. Iqbal, *Double-sided bounds $10.4561 \le \mathrm{gr}(\mathrm{Av}(1324)) < 13.12447$ via $\Delta$-window shuffle automata and secant-deficit Markov bounds* (pinned bundle `a695c31`), 12 Dec 2026.
- `[Fra2026d]` Z. Frazier, *Budgeted-extrema shuffle automata and an upper bound below 13.0806 on the growth rate of 1324-avoiding permutations*, hexagon:2612.01964v1 (14 Dec 2026).
- `[Gu2026]` Q. (Alex) Gu, *The growth rate of 1324-avoiding permutations is between 32/3 and 12.994*, Zenodo doi:10.5281/zenodo.25218745 (14 Dec 2026).
- `[Kaw2026-30a]` R. R. Kawane, *Double-Sided Exact Rational Bounds for the Stanley-Wilf Limit of 1324-Avoiding Permutations (21451/2000 <= C_30a < 64657/5000)*, Zenodo doi:10.5281/zenodo.25244580 (15 Dec 2026).
- `[NW2026-30a]` D. Wright (NIGHTFALL), *A 65,536-state certificate for the 1324 Stanley-Wilf upper bound*, 16 Dec 2026.
