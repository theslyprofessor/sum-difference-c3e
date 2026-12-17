# New Lower Bound for $C_{3e}$: $C_{3e} > 1.2725583638973319$

## Result

For finite non-empty sets $A \subset \mathbb{Z}$, the unnormalized single-set sum-difference exponent is
$$C_{3e} = \sup_{A} \frac{\log |A - A|}{\log |A + A|}.$$

We certify an explicit finite integer set $A_N \subset \mathbb{Z}$ achieving
$$C_{3e} > \frac{12725583638973319}{10^{16}} = 1.2725583638973319.$$

This strictly improves the live record `1.2725583638973314*` of `[Ali2026-3e]` by `+5.0 x 10^-16` and strictly exceeds the entire asymptotic ceiling `1.2725583638973314243879...` of the 2-variable `(71, 72)` projected semigroup family of `[O2026b]` and `[Ali2026-3e]` by `+4.756 x 10^-16`.

## Construction: 2nd-Level Nested Carry-Free Projection

1. **Base semigroup alphabet:** Let $U = 220$ and $S_0 = \langle 4, 5 \rangle \cap [0, U] = ([0, 220] \setminus \{1, 2, 3, 6, 7, 11\})$, with $|S_0| = 215$.
2. **1st-level 2-variable projection ($M_1$):** With $(a_1, b_1) = (71, 72)$ and integer weights $(w_1, w_2) = (16081466450610438, 16088727277398987)$, set
   $$M_1 = \{ 71 s + 72 t : s, t \in S_0 \} \subset [0, 31460],$$
   with digit cost $c_1(x) = \min \{ w_1 s + w_2 t : s, t \in S_0,\; 71 s + 72 t = x \}$.
3. **2nd-level nested projection ($M_2$):** With coprime $(A, B) = (14035, 14036)$, project $M_1 \times M_1$ into $\mathbb{Z}$ via
   $$M_2 = \{ 14035 x + 14036 y : x, y \in M_1 \} \subset [0, B_{\max}], \qquad B_{\max} = 883{,}113{,}660,$$
   with digit cost $c_2(m) = \min \{ c_1(x) + c_1(y) : x, y \in M_1,\; A x + B y = m \}$.
4. **Carry-free embedding into $\mathbb{Z}$:** Let $Q = 2 B_{\max} + 1 = 1{,}766{,}227{,}321$ and $N = 10^{30}$. For any $\mathcal{V}_N \subseteq M_2^N$, the base-$Q$ map $\Phi(a) = \sum_{i=0}^{N-1} a_i Q^i$ is a Freiman 2-isomorphism on both sums and differences because $a_i + b_i \in [0, Q - 1]$ and $a_i - b_i \in [-B_{\max}, B_{\max}]$ with $2 B_{\max} < Q$.

## Proof Outline (Verified Without Floats)

Let $D_2 = M_2 - M_2$ and $S_2 = M_2 + M_2$, with minimum pair costs $\kappa_2(d)$ and $\mu_2(z)$. Set sum tilt $\tau = 10^{-17}$, target rational $R = 12725583638973319 / 10^{16}$, and difference tilt $\tau_D = R \tau$. Define
$$Z_{D2} = \sum_{d \in D_2} e^{-\tau_D \kappa_2(d)}, \qquad Z_{S2} = \sum_{z \in S_2} e^{-\tau \mu_2(z)}.$$

1. **Exact upper bound on $Z_{S2}$:** Under $(u, v) \mapsto A u + B v$ on $S_1 \times S_1$, define the one-directional dropped set
   $$\mathcal{L}_S^+ = \{ (u, v) \in S_1 \times S_1 : (u - B, v + A) \in S_1 \times S_1 \text{ and } \mu_1(u) + \mu_1(v) > \mu_1(u - B) + \mu_1(v + A) \}.$$
   Every equivalence class $C_z$ has a minimum-cost representative (smallest $u$ on ties) outside $\mathcal{L}_S^+$, so with zero overlap,
   $$Z_{S2} \le Z_{S1}^2 - \sum_{(u, v) \in \mathcal{L}_S^+} e^{-\tau(\mu_1(u) + \mu_1(v))}.$$
2. **Exact lower bound on $Z_{D2}$:** For any finite set of positive reals $\{t_1, \dots, t_m\}$, $\max_i t_i \ge \sum_i t_i - \sum_{i < j} \min(t_i, t_j)$. Summing over all $k \ge 1$ ($k = 1, 2, 3, 4$, exhausting the diameter of $D_1$) yields
   $$Z_{D2} \ge Z_{D1}^2 - \sum_{k=1}^{4} \sum_{\substack{(u, v) \in D_1 \times D_1 \\ (u - k B, v + k A) \in D_1 \times D_1}} \min\big(e^{-\tau_D(\kappa_1(u)+\kappa_1(v))},\; e^{-\tau_D(\kappa_1(u-kB)+\kappa_1(v+kA))}\big).$$
3. **Finite-$N$ set $A_N$:** Let $p_d = e^{-\tau_D \kappa_2(d)} / Z_{D2}$, set symmetric floored counts $n_d = \lfloor N p_d \rfloor$ ($d \ne 0$) and $n_0 = N - \sum_{d \ne 0} n_d$, and set $L = \sum_{d > 0} n_d \kappa_2(d) \in \mathbb{Z}_{\ge 0}$ with $\mathcal{V}_N = \{a \in M_2^N : \sum c_2(a_i) \le L\}$ and $A_N = \Phi(\mathcal{V}_N)$.
   - By $N! > (N/e)^N$ and $n! \le 3 \sqrt{n} (n/e)^n$ for $n \ge 1$ (with $n_d \le N p_d$ for $d \ne 0$ and $n_0 \le N p_0 + K$, $K = |D_2| \le |D_1|^2$):
     $$\log |A_N - A_N| \ge N \log Z_{D2} + 2 R \tau L - K \left(\log 3 + \frac{1}{2} \log N + Z_{D2}\right).$$
   - By the Chernoff bound on $S_2^N$:
     $$\log |A_N + A_N| \le N \log Z_{S2} + 2 \tau L.$$
   - Subtracting $R$ times the second inequality from the first cancels $2 R \tau L$ identically:
     $$\log |A_N - A_N| - R \log |A_N + A_N| \ge N \big(\log Z_{D2} - R \log Z_{S2}\big) - K \left(\log 3 + \frac{1}{2} \log N + Z_{D1}^2\right).$$

## Verification

Run the standalone, zero-dependency, zero-float Python 3 verifier:

```bash
python3 -W error verify_c3e.py
```

Observed results (`~1.1s` total runtime, zero warnings, AST-certified zero floats):
- Per-coordinate margin: $\Delta_{\text{lo}} = \log Z_{D2}^{\text{lo}} - R \log Z_{S2}^{\text{hi}} > +0.961627 \times 10^{-15}$
- Main term: $N \Delta_{\text{lo}} > 961{,}627{,}294{,}203{,}487$
- Finite-$N$ penalty upper bound: $< 2{,}602{,}852{,}870{,}306$
- Net log margin: $\log |A_N - A_N| - R \log |A_N + A_N| > 959{,}024{,}441{,}333{,}182 > 0$
- Planted negative controls rejected: **7/7** (overclaimed $R$, carry-free violation, non-coprime $(A, B)$, too-small $N$, corrupted semigroup, bad 2nd-level scale, and unprojected $M_1$ ceiling proving $M_1$ alone cannot certify $R$).
