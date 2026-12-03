# Two-Adic Valuations, Central-Factorial Pisano Cycles, Riccati Logarithmic Derivatives, and Wieferich Supercongruences for OEIS A334856

This repository contains a complete, self-contained Lean 4 formalization resolving Peter Bala's September 6, 2026 three-part $2$-adic valuation conjecture for [OEIS sequence A334856](https://oeis.org/A334856) (introduced by Ilya Gutkovskiy on May 13, 2020), together with the companion 24-page AMS paper in [`paper/oeis_a334856.pdf`](paper/oeis_a334856.pdf) ([LaTeX source](paper/oeis_a334856.tex)).

## Main Results

Let $A(x) = \sum_{n \ge 1} a(n) x^n / n! \in \mathbb{Q}[[x]]$ denote the unique formal power series satisfying $A(x) = \sin(x \exp(A(x)))$, embedded in the one-parameter family $A_c(x) = \sin(x \exp(c A_c(x)))$ ($c \in \mathbb{Z}$) and the exponential-sine polynomials $P_n(z) = n! [x^n] \exp(z \sin x) \in \mathbb{Z}[z]$ with $P_n(c n) = c n a_c(n)$ and $a(n) = a_1(n)$:

1. **Formal Lagrange inversion and uniqueness** (`egfParam_functional_eq`, `egf_functional_eq`, `a_eq_factorial_mul_coeff_exp_sin`, `a_eq_sum_sinBell`, `a293021_eq_mul_a`, `a_initial_values`): $A_c(x)$ is the unique solution of $A_c(x) = \sin(x \exp(c A_c(x)))$ with left inverse $\arcsin(x) \exp(-c x)$, giving $a(n) = (n - 1)! [x^n] \exp(n \sin x) = \mathrm{A293021}(n)/n$ (cf. Bala, *Notes on A334856*, Proposition 1).
2. **Central-factorial expansions and Pisano cycles** (`expSinPoly_two_mul`, `aParam_two_mul`, `a_two_mul`, `altCentralSum_mod_four_fib`, `altCentralSum_mod_eight`): expansion of $P_{2m}(2w)$ and $a_c(2m)$ in the even central factorial numbers $T(2m, 2k)$ ([OEIS A036969](https://oeis.org/A036969)), establishing $\sigma(m) = \sum_{k=1}^m (-1)^{k-1} T(2m, 2k) \equiv F_m - F_{m-1} \pmod{4}$ and the exact period-$6$ cycle $(1, 0, 5, 1, 2, 7)$ modulo $8$.
3. **Complete even-index $2$-adic valuations and odd parts** (`padicValInt_two_aParam_even`, `padicValInt_two_a_eight_mul_add_four`, `padicValInt_two_a_eight_mul_add_two`, `padicValInt_two_a_eight_mul_add_six`, `padicValInt_two_a_eight_mul`, `padicValInt_two_a_even`, `a_even_odd_part_congruences`, `oeis_a334856`): exact formula for $v_2(a_c(2m))$ for all $c \ne 0$ and $m \ge 1$, proving $v_2(a(8n + 4)) = 8n + 4$, $v_2(a(8n + 2)) = 8n + p(n)$ ($p(n) = 2$ if $n \equiv 1 \pmod{3}$, else $1$), and $v_2(a(8n + 6)) = 8n + q(n)$ ($q(n) = 6$ if $n \equiv 2 \pmod{3}$, else $5$) for all $n \ge 0$, $v_2(a(8n)) = 8n + 1 + v_2(n)$ for all $n \ge 1$, and explicit modulo-$4$, modulo-$8$, and modulo-$16n^2$ odd-part congruences.
4. **Two-adic Riccati ODE, modulo-$24$ odd-index law, and parity slope dichotomy** (`riccatiSeries_ode`, `isTwoInt_coeff_riccatiSeries`, `expSinPoly_odd_two_adic`, `padicValInt_two_a_odd`, `padicValInt_two_a002017_odd`, `padicValInt_two_a_six_mul_add_one`, `parity_slope_dichotomy`): $u_z = (\log(\cos x \cosh(z \sin x)))'$ satisfies $u_z' = (z^2 \cos^2 x - 1 - 3 \tan^2 x) - 3 (\tan x) u_z - u_z^2$ with $2$-integral Taylor coefficients; for every odd $z \in \mathbb{Z}$ and odd $n \ge 1$, $2^{e(n)} \mid P_n(z)$ where $e(n) = v_2((n - 1)!) - v_2(\lfloor (n - 1)/3 \rfloor!)$, with exact equality $v_2(P_n(z)) = e(n)$ (and $P_n(z) \ne 0$) if and only if $n \bmod 24 \in \{1, 5, 7, 9, 11, 13, 19, 21\}$ (covering both A334856 and [OEIS A002017](https://oeis.org/A002017)).
5. **Composite modulo-$n^4$ and base-$3$ Wieferich prime-power supercongruences** (`a_odd_mod_fourth_and_sq`, `a_prime_pow_ge_seven`, `a_eleven_pow_wieferich`, `a_five_pow`, `a_three_pow`, `bala_prime_pow_supercongruences`, `a_even_dvd_and_prime_add_one`): $a(2m + 1) \equiv (-1)^m (1 - (2m + 1)^2 (3^{2m} - 1)/8) \pmod{(2m + 1)^4}$ for all $m \ge 0$; sharpening of Bala's Proposition 2 to modulo $p^{4r+1}$ for $p = 3$ and every prime $p \ge 7$ (with base-$3$ Wieferich characterization, exemplified by $v_{11}(a(11^r) - (-1)^r) = 2r + 2$) and modulo $5^{4r}$ for $p = 5$; plus $2m \mid a(2m)$ and $a(p + 1) \equiv 1 + (-1)^{(p-1)/2} \pmod{p}$ for odd primes $p \ge 3$.

## Repository Layout

- `OeisA334856.lean` (6,116 lines): Self-contained formalization (namespace `OeisA334856`, 28 public definitions and 36 exported theorems, 7 Mathlib imports) with zero `sorry`, zero `decide` or `native_decide`, zero heartbeat overrides, and exclusively standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` (512 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution interface verifying all 36 exported theorems via [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/oeis_a334856.tex`, `paper/oeis_a334856.pdf`: Self-contained 24-page AMS paper aligned declaration-by-declaration with `OeisA334856.lean`.
- `formalization.yaml`: Machine-readable project and theorem-alignment metadata (`v0.4` schema).

## Building and Verification

Using [elan](https://github.com/leanprover/elan) with the pinned toolchain in `lean-toolchain` (`leanprover/lean4:v4.35.0-rc2`):

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License, Version 2.0](LICENSE).
