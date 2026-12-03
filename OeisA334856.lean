module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact 2-Adic Valuations, Riccati Parity Dichotomy, and Wieferich Supercongruences for OEIS A334856

Let `{a(n)}_{n ≥ 1}` be the integer sequence OEIS A334856 (Ilya Gutkovskiy, May 13, 2020) whose
exponential generating function `A(x) = ∑_{n ≥ 1} a(n) x^n / n!` satisfies the functional
equation `A(x) = sin(x * exp(A(x)))`, equivalently the compositional inverse of
`arcsin(x) * exp(-x)`. We resolve unconditionally all three 2-adic valuation conjectures posed
by Peter Bala (Sep. 6, 2026) and establish a complete 2-adic and odd-prime arithmetic theory:

1. **Formal Lagrange inversion and one-parameter family**: For every integer `c`, the unique
   formal power series `A_c(x) = ∑_{n ≥ 1} a_c(n) x^n / n!` satisfying
   `A_c(x) = sin(x * exp(c * A_c(x)))` is the two-sided compositional inverse of
   `arcsin(x) * exp(-c * x)`, has integer coefficients `a_c(n)`, and satisfies
   `c * a_c(n) = (n - 1)! * [x^n] exp(c * n * sin(x))` (in particular
   `a(n) = (n - 1)! * [x^n] exp(n * sin(x)) = P_n(n) / n` where
   `P_n(z) = n! * [x^n] exp(z * sin(x))`, with `P_n(1) = A002017(n)` and `P_n(n) = A293021(n)`).
2. **Central-factorial representation and modulo-4/8 Pisano laws**: For every `m ≥ 1`,
   `a(2m) = (-1)^(m - 1) * 2^(2m - 1) * ∑_{k = 1}^m (-1)^(k - 1) * T(2m, 2k) * m^(2k - 1)`,
   where `T(2m, 2k)` are the central factorial numbers of the second kind (OEIS A036969), and
   `∑_{k = 1}^m (-1)^(k - 1) * T(2m, 2k)` obeys the Fibonacci congruence `F_m - F_{m - 1}` mod 4
   and the exact period-6 cycle `(1, 0, 5, 1, 2, 7)` modulo 8.
3. **Complete even-index 2-adic valuation and exact odd parts**: Proves all three of Bala's
   conjectures (`8n + 4`, `8n + 2`, `8n + 6`, extended to `n = 0`), the fourth branch
   `v_2(a(8n)) = 8n + 1 + v_2(n)` (`n ≥ 1`), the unified formula for all even `M ≥ 2` and all
   `a_c(2m)` (`c ≠ 0`), and the exact odd-part congruences modulo 8, 4, and `16 n^2`.
4. **2-adic Riccati logarithmic-derivative theorem and odd-index valuation law**: For every odd
   integer `z`, `u_z(x) = (d/dx) log(cos(x) * cosh(z * sin(x)))` satisfies the odd Riccati
   differential equation `u_z' = (z^2 cos^2 x - 1 - 3 tan^2 x) - 3 tan(x) u_z - u_z^2` and hence
   has 2-integral coefficients. Divided-power exponential reduction shows that for every odd
   `n ≥ 1` and every odd `z`, `v_2(P_n(z)) ≥ v_2((n - 1)!) - v_2(⌊(n - 1) / 3⌋!)` with exact
   equality if and only if `n mod 24 ∈ {1, 5, 7, 9, 11, 13, 19, 21}` (simultaneously for
   `a(n)` and `A002017(n)`), yielding a sharp parity dichotomy (slope `1` vs. slope `2/3`).
5. **Composite modulo-`n^4` and odd-prime modulo-`p^(4r + 1)` Wieferich supercongruences**:
   Proves `a(2m + 1) ≡ (-1)^m * (1 - (2m + 1)^2 * (3^(2m) - 1) / 8) (mod (2m + 1)^4)` for all
   `m ≥ 0`, refines Bala's prime-power supercongruences to `mod p^(4r + 1)` (`p ≥ 7`, with exact
   valuation `2r + v_p(3^(p - 1) - 1)` and base-3 Wieferich enhancement as at `p = 11`),
   `mod 5^(4r)` (`p = 5`), and `mod 3^(4r + 1)` (`p = 3`), together with `a(2m) ≡ 0 (mod 2m)`
   and `a(p + 1) ≡ 1 + (-1)^((p - 1) / 2) (mod p)` for every odd prime `p`.
-/

@[expose] public section

namespace OeisA334856

/-! ## Section 1. Public Definitions and Formal Power Series Foundations -/

/-- Formal composition of a power series `F` with a power series `g` of zero constant term. -/
noncomputable def compSeries (F g : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k F * PowerSeries.coeff n (g ^ k)

/-- Formal derivative `(d/dx) (∑ c_n x^n) = ∑ (n + 1) c_{n + 1} x^n` on `PowerSeries ℚ`. -/
noncomputable def derivSeries (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f

/-- Formal exponential power series `exp(x) = ∑_{n ≥ 0} x^n / n!`. -/
noncomputable def expSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => 1 / (n.factorial : ℚ)

/-- Formal sine power series `sin(x) = ∑_{j ≥ 0} (-1)^j x^{2j+1} / (2j+1)!`. -/
noncomputable def sinSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n % 2 = 1 then (-1 : ℚ) ^ (n / 2) / (n.factorial : ℚ) else 0

/-- Formal cosine power series `cos(x) = ∑_{j ≥ 0} (-1)^j x^{2j} / (2j)!`. -/
noncomputable def cosSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n % 2 = 0 then (-1 : ℚ) ^ (n / 2) / (n.factorial : ℚ) else 0

/-- Formal arcsine power series `arcsin(x) = ∑_{j ≥ 0} C(2j, j) x^{2j+1} / (4^j (2j + 1))`. -/
noncomputable def arcsinSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n % 2 = 1 then
      ((Nat.choose (2 * (n / 2)) (n / 2) : ℕ) : ℚ) /
        ((4 : ℚ) ^ (n / 2) * (n : ℚ))
    else 0

/-- Formal hyperbolic cosine power series `cosh(x) = ∑_{j ≥ 0} x^{2j} / (2j)!`. -/
noncomputable def coshSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % 2 = 0 then 1 / (n.factorial : ℚ) else 0

/-- Formal hyperbolic sine power series `sinh(x) = ∑_{j ≥ 0} x^{2j+1} / (2j+1)!`. -/
noncomputable def sinhSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % 2 = 1 then 1 / (n.factorial : ℚ) else 0

/-- Formal multiplicative inverse `(1 + (f - 1))⁻¹ = ∑_{k ≥ 0} (-1)^k (f - 1)^k` of a power
series `f` with unit constant term `1`. -/
noncomputable def invOneSeries (f : PowerSeries ℚ) : PowerSeries ℚ :=
  compSeries (PowerSeries.mk fun k => (-1 : ℚ) ^ k) (f - 1)

/-- Formal tangent power series `tan(x) = sin(x) / cos(x)`. -/
noncomputable def tanSeries : PowerSeries ℚ :=
  sinSeries * invOneSeries cosSeries

/-- Formal logarithm `log(f) = ∑_{k ≥ 1} (-1)^{k-1} (f - 1)^k / k` for `f` with `f(0) = 1`. -/
noncomputable def logOneSeries (f : PowerSeries ℚ) : PowerSeries ℚ :=
  compSeries
    (PowerSeries.mk fun k => if k = 0 then 0 else (-1 : ℚ) ^ (k - 1) / (k : ℚ))
    (f - 1)

/-- The auxiliary even series `G_z(x) = cos(x) * cosh(z * sin(x)) = (1 / z) (d/dx) sinh(z sin x)`
whose coefficients satisfy `[x^{2m + 1}] exp(z sin x) = z * [x^{2m}] G_z(x) / (2m + 1)`. -/
noncomputable def cosCoshSeries (z : ℤ) : PowerSeries ℚ :=
  cosSeries * compSeries coshSeries (PowerSeries.C (z : ℚ) * sinSeries)

/-- The odd logarithmic derivative `u_z(x) = (d/dx) log(cos(x) * cosh(z * sin(x)))`. -/
noncomputable def riccatiSeries (z : ℤ) : PowerSeries ℚ :=
  derivSeries (cosCoshSeries z) * invOneSeries (cosCoshSeries z)

/-- Integer sine-Bell array `S(k, n) = n! * [x^n] (sin(x)^k / k!)`, defined by structural
recursion on `k` via `(d/dx) (sin(x)^{k+1} / (k + 1)!) = cos(x) * sin(x)^k / k!`. -/
def sinBell : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | k + 1, n + 1 =>
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : ℤ) ^ j * (Nat.choose n (2 * j) : ℤ) * sinBell k (n - 2 * j)

/-- Integer polynomial sequence `P_n(z) = n! * [x^n] exp(z * sin(x)) = ∑_{k = 0}^n S(k, n) z^k`. -/
def expSinPoly (n : ℕ) (z : ℤ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), sinBell k n * z ^ k

/-- One-parameter integer sequence `a_c(n) = (n - 1)! * [x^{n - 1}] (cos(x) * exp(c n sin(x)))`
(`n ≥ 1`, `a_c(0) = 0`), whose e.g.f. satisfies `A_c(x) = sin(x * exp(c * A_c(x)))`. -/
def aParam (c : ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 =>
      ∑ j ∈ Finset.range (m / 2 + 1),
        (-1 : ℤ) ^ j * (Nat.choose m (2 * j) : ℤ) *
          expSinPoly (m - 2 * j) (c * ((m + 1 : ℕ) : ℤ))

/-- The OEIS A334856 sequence `a(n)` (`n ≥ 1`, with `a(0) = 0`), satisfying
`a(n) = (n - 1)! * [x^n] exp(n * sin(x))` and e.g.f. `A(x) = sin(x * exp(A(x)))`. -/
def a (n : ℕ) : ℤ :=
  aParam 1 n

/-- The OEIS A002017 sequence `P_n(1) = n! * [x^n] exp(sin(x))`. -/
def a002017 (n : ℕ) : ℤ :=
  expSinPoly n 1

/-- The OEIS A293021 sequence `P_n(n) = n! * [x^n] exp(n * sin(x)) = n * a(n)`. -/
def a293021 (n : ℕ) : ℤ :=
  expSinPoly n (n : ℤ)

/-- Exponential generating function `A_c(x) = ∑_{n ≥ 1} a_c(n) x^n / n!` of `aParam c`. -/
noncomputable def egfParam (c : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (aParam c n : ℚ) / (n.factorial : ℚ)

/-- Exponential generating function `A(x) = ∑_{n ≥ 1} a(n) x^n / n!` of OEIS A334856. -/
noncomputable def egf : PowerSeries ℚ :=
  egfParam 1

/-- Central factorial numbers of the second kind `T(2m, 2k)` (OEIS A036969), indexed by `(m, k)`
and satisfying `T(2(m + 1), 2(k + 1)) = T(2m, 2k) + (k + 1)^2 * T(2m, 2(k + 1))`. -/
def centralFact : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, k + 1 => centralFact m k + (k + 1) ^ 2 * centralFact m (k + 1)

/-- Alternating row sum `∑_{k = 1}^m (-1)^{k - 1} T(2m, 2k)` of the even central factorial
triangle. -/
def altCentralSum (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 m, (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ)

/-- Peter Bala's period-3 sequence `p(n)` (`[2, 1, 1, 2, 1, 1, ...]` for `n ≥ 1`). -/
def pSeq (n : ℕ) : ℕ :=
  if n % 3 = 1 then 2 else 1

/-- Peter Bala's period-3 sequence `q(n)` (`[5, 6, 5, 5, 6, 5, ...]` for `n ≥ 1`). -/
def qSeq (n : ℕ) : ℕ :=
  if n % 3 = 2 then 6 else 5

/-- Predicate saying that a rational number is 2-integral (has odd reduced denominator). -/
def IsTwoInt (q : ℚ) : Prop :=
  q.den % 2 = 1

/-- The eight odd residue classes modulo 24 on which the universal odd-index 2-adic lower bound
`v_2((n - 1)!) - v_2(⌊(n - 1) / 3⌋!)` is attained with equality. -/
def oddExactClasses : Finset ℕ :=
  {1, 5, 7, 9, 11, 13, 19, 21}

/-- Sum of binary digits `s_2(n)` of a natural number `n`. -/
def binaryDigitSum (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

/-! ## Section 2. Formal Power Series Calculus and Algebraic Lagrange Inversion -/

private lemma coeff_mul_range (n : ℕ) (f g : PowerSeries ℚ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma coeff_pow_eq_zero_of_lt {g : PowerSeries ℚ} (hg : PowerSeries.coeff 0 g = 0) :
    ∀ {k n : ℕ}, n < k → PowerSeries.coeff n (g ^ k) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, n, h => by
      rw [pow_succ, coeff_mul_range]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases hik : i < k
      · rw [coeff_pow_eq_zero_of_lt hg hik, zero_mul]
      · have hni : n - i = 0 := by omega
        rw [hni, hg, mul_zero]

private lemma coeff_compSeries_le {F g : PowerSeries ℚ} (hg : PowerSeries.coeff 0 g = 0)
    {n N : ℕ} (hN : n ≤ N) :
    PowerSeries.coeff n (compSeries F g) =
      ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff k F * PowerSeries.coeff n (g ^ k) := by
  rw [compSeries, PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun k hk hkn => ?_
  rw [Finset.mem_range] at hk hkn
  rw [coeff_pow_eq_zero_of_lt hg (by omega), mul_zero]

private lemma coeff_zero_compSeries (F g : PowerSeries ℚ) (_hg : PowerSeries.coeff 0 g = 0) :
    PowerSeries.coeff 0 (compSeries F g) = PowerSeries.coeff 0 F := by
  rw [compSeries, PowerSeries.coeff_mk, Finset.sum_range_one, pow_zero,
    PowerSeries.coeff_one, if_pos rfl, mul_one]

private lemma compSeries_id_right (F : PowerSeries ℚ) : compSeries F PowerSeries.X = F := by
  ext n
  rw [compSeries, PowerSeries.coeff_mk, Finset.sum_eq_single n]
  · rw [PowerSeries.coeff_X_pow, if_pos rfl, mul_one]
  · intro k _ hkn; rw [PowerSeries.coeff_X_pow, if_neg hkn.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

private lemma compSeries_add (F₁ F₂ g : PowerSeries ℚ) :
    compSeries (F₁ + F₂) g = compSeries F₁ g + compSeries F₂ g := by
  ext n
  simp only [compSeries, PowerSeries.coeff_mk, map_add, add_mul, Finset.sum_add_distrib]

private lemma compSeries_C_mul (c : ℚ) (F g : PowerSeries ℚ) :
    compSeries (PowerSeries.C c * F) g = PowerSeries.C c * compSeries F g := by
  ext n
  simp only [compSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, mul_assoc,
    Finset.mul_sum]

private lemma compSeries_sub (F₁ F₂ g : PowerSeries ℚ) :
    compSeries (F₁ - F₂) g = compSeries F₁ g - compSeries F₂ g := by
  ext n
  simp only [compSeries, PowerSeries.coeff_mk, map_sub, sub_mul, Finset.sum_sub_distrib]

private lemma compSeries_neg (F g : PowerSeries ℚ) :
    compSeries (-F) g = -compSeries F g := by
  ext n
  simp only [compSeries, PowerSeries.coeff_mk, map_neg, neg_mul, Finset.sum_neg_distrib]

private lemma compSeries_one (g : PowerSeries ℚ) : compSeries 1 g = 1 := by
  ext n
  rw [compSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [PowerSeries.coeff_one, hk]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

private lemma compSeries_X {g : PowerSeries ℚ} (hg : PowerSeries.coeff 0 g = 0) :
    compSeries PowerSeries.X g = g := by
  ext n
  cases n with
  | zero => simp [compSeries, hg]
  | succ m =>
      rw [compSeries, PowerSeries.coeff_mk, Finset.sum_eq_single 1]
      · simp
      · intro k _ hk
        simp [PowerSeries.coeff_X, hk]
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma compSeries_mul (F₁ F₂ : PowerSeries ℚ) {g : PowerSeries ℚ}
    (hg : PowerSeries.coeff 0 g = 0) :
    compSeries (F₁ * F₂) g = compSeries F₁ g * compSeries F₂ g := by
  ext n
  rw [compSeries, PowerSeries.coeff_mk, coeff_mul_range]
  have lhs_eq :
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (F₁ * F₂) * PowerSeries.coeff n (g ^ k) =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          PowerSeries.coeff a F₁ * PowerSeries.coeff b F₂ *
            PowerSeries.coeff n (g ^ (a + b)) := by
    calc
      ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (F₁ * F₂) * PowerSeries.coeff n (g ^ k)
          = ∑ k ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
              PowerSeries.coeff a F₁ * PowerSeries.coeff (k - a) F₂ *
                PowerSeries.coeff n (g ^ k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [coeff_mul_range, Finset.sum_mul]
      _ = ∑ a ∈ Finset.range (n + 1), ∑ k ∈ Finset.Ico a (n + 1),
            PowerSeries.coeff a F₁ * PowerSeries.coeff (k - a) F₂ *
              PowerSeries.coeff n (g ^ k) := by
            rw [Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
              omega
            · intro p₁ _ p₂ _ h
              rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
              simp only [Sigma.mk.injEq, heq_eq_eq] at h
              rw [h.1, h.2]
            · intro q hq
              simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq
              exact ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
            · intro _ _; rfl
      _ = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
            PowerSeries.coeff a F₁ * PowerSeries.coeff b F₂ *
              PowerSeries.coeff n (g ^ (a + b)) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.mem_range] at ha
            have hsh :
                ∑ k ∈ Finset.Ico a (n + 1),
                    PowerSeries.coeff a F₁ * PowerSeries.coeff (k - a) F₂ *
                      PowerSeries.coeff n (g ^ k) =
                  ∑ b ∈ Finset.range (n + 1 - a),
                    PowerSeries.coeff a F₁ * PowerSeries.coeff b F₂ *
                      PowerSeries.coeff n (g ^ (a + b)) := by
              refine Finset.sum_bij (fun k _ => k - a) ?_ ?_ ?_ ?_
              · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
              · intro k₁ hk₁ k₂ hk₂ h
                rw [Finset.mem_Ico] at hk₁ hk₂; omega
              · intro b hb; rw [Finset.mem_range] at hb
                exact ⟨a + b, Finset.mem_Ico.mpr (by omega), by omega⟩
              · intro k hk; rw [Finset.mem_Ico] at hk
                rw [show a + (k - a) = k from by omega]
            rw [hsh]
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun b hb hba => ?_
            rw [Finset.mem_range] at hb hba
            rw [coeff_pow_eq_zero_of_lt hg (by omega), mul_zero]
  rw [lhs_eq]
  calc
    ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        PowerSeries.coeff a F₁ * PowerSeries.coeff b F₂ * PowerSeries.coeff n (g ^ (a + b))
        = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
            ∑ i ∈ Finset.range (n + 1),
              (PowerSeries.coeff a F₁ * PowerSeries.coeff i (g ^ a)) *
                (PowerSeries.coeff b F₂ * PowerSeries.coeff (n - i) (g ^ b)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [pow_add, coeff_mul_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i ∈ Finset.range (n + 1),
          (∑ a ∈ Finset.range (n + 1), PowerSeries.coeff a F₁ * PowerSeries.coeff i (g ^ a)) *
            (∑ b ∈ Finset.range (n + 1),
              PowerSeries.coeff b F₂ * PowerSeries.coeff (n - i) (g ^ b)) := by
          trans ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (n + 1),
            ∑ b ∈ Finset.range (n + 1),
              (PowerSeries.coeff a F₁ * PowerSeries.coeff i (g ^ a)) *
                (PowerSeries.coeff b F₂ * PowerSeries.coeff (n - i) (g ^ b))
          · trans ∑ a ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
              ∑ b ∈ Finset.range (n + 1),
                (PowerSeries.coeff a F₁ * PowerSeries.coeff i (g ^ a)) *
                  (PowerSeries.coeff b F₂ * PowerSeries.coeff (n - i) (g ^ b))
            · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (n + 1),
          PowerSeries.coeff i (compSeries F₁ g) *
            PowerSeries.coeff (n - i) (compSeries F₂ g) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [coeff_compSeries_le hg (by omega : i ≤ n),
            coeff_compSeries_le hg (by omega : n - i ≤ n)]

private lemma compSeries_pow (F : PowerSeries ℚ) {g : PowerSeries ℚ}
    (hg : PowerSeries.coeff 0 g = 0) :
    ∀ k : ℕ, compSeries (F ^ k) g = compSeries F g ^ k
  | 0 => by simp [compSeries_one]
  | k + 1 => by rw [pow_succ, compSeries_mul _ _ hg, compSeries_pow F hg k, pow_succ]

private lemma compSeries_assoc (F : PowerSeries ℚ) {g h : PowerSeries ℚ}
    (hg : PowerSeries.coeff 0 g = 0) (hh : PowerSeries.coeff 0 h = 0) :
    compSeries (compSeries F g) h = compSeries F (compSeries g h) := by
  have hgh : PowerSeries.coeff 0 (compSeries g h) = 0 := by
    rw [coeff_zero_compSeries _ _ hh, hg]
  ext n
  conv_lhs => rw [compSeries, PowerSeries.coeff_mk]
  conv_rhs => rw [compSeries, PowerSeries.coeff_mk]
  calc
    ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff j (compSeries F g) * PowerSeries.coeff n (h ^ j)
        = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff k F * PowerSeries.coeff j (g ^ k) *
              PowerSeries.coeff n (h ^ j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [coeff_compSeries_le hg (by omega : j ≤ n), Finset.sum_mul]
    _ = ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k F *
            (∑ j ∈ Finset.range (n + 1),
              PowerSeries.coeff j (g ^ k) * PowerSeries.coeff n (h ^ j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [mul_assoc, Finset.mul_sum]
    _ = ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k F * PowerSeries.coeff n (compSeries g h ^ k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← compSeries_pow g hh k, compSeries, PowerSeries.coeff_mk]

private lemma compSeries_congr_trunc (F : PowerSeries ℚ) {g₁ g₂ : PowerSeries ℚ} {N : ℕ}
    (h : ∀ m ≤ N, PowerSeries.coeff m g₁ = PowerSeries.coeff m g₂) :
    ∀ m ≤ N, PowerSeries.coeff m (compSeries F g₁) = PowerSeries.coeff m (compSeries F g₂) := by
  have hpow : ∀ k m, m ≤ N → PowerSeries.coeff m (g₁ ^ k) = PowerSeries.coeff m (g₂ ^ k) := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro m hm
        rw [pow_succ, pow_succ, coeff_mul_range, coeff_mul_range]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [ih i (by omega), h (m - i) (by omega)]
  intro m hm
  rw [compSeries, PowerSeries.coeff_mk, compSeries, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun k _ => by rw [hpow k m hm]

private lemma mul_invOneSeries {f : PowerSeries ℚ} (hf : PowerSeries.coeff 0 f = 1) :
    f * invOneSeries f = 1 := by
  have hg : PowerSeries.coeff 0 (f - 1) = 0 := by
    rw [map_sub, hf, PowerSeries.coeff_one, if_pos rfl, sub_self]
  have hgeom :
      (1 + PowerSeries.X) * PowerSeries.mk (fun k => (-1 : ℚ) ^ k) = (1 : PowerSeries ℚ) := by
    ext n
    cases n with
    | zero => simp [coeff_mul_range]
    | succ m =>
        rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one,
          if_neg (Nat.succ_ne_zero m), pow_succ]
        ring
  have hc := congr_arg (fun P => compSeries P (f - 1)) hgeom
  rw [compSeries_mul _ _ hg, compSeries_add, compSeries_one, compSeries_X hg] at hc
  simpa only [invOneSeries, show (1 : PowerSeries ℚ) + (f - 1) = f from by ring] using hc

private lemma coeff_derivSeries (n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (derivSeries f) = ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f :=
  PowerSeries.coeff_mk n _

private lemma eq_of_derivSeries_eq {f g : PowerSeries ℚ}
    (h0 : PowerSeries.coeff 0 f = PowerSeries.coeff 0 g)
    (hd : derivSeries f = derivSeries g) : f = g := by
  ext n
  cases n with
  | zero => exact h0
  | succ m =>
      have hm := congr_arg (PowerSeries.coeff m) hd
      simp only [coeff_derivSeries] at hm
      have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      exact mul_left_cancel₀ hne hm

private lemma derivSeries_add (f g : PowerSeries ℚ) :
    derivSeries (f + g) = derivSeries f + derivSeries g := by
  ext n; simp only [coeff_derivSeries, map_add, mul_add]

private lemma derivSeries_sub (f g : PowerSeries ℚ) :
    derivSeries (f - g) = derivSeries f - derivSeries g := by
  ext n; simp only [coeff_derivSeries, map_sub, mul_sub]

private lemma derivSeries_neg (f : PowerSeries ℚ) :
    derivSeries (-f) = -derivSeries f := by
  ext n; simp only [coeff_derivSeries, map_neg, mul_neg]

private lemma derivSeries_C (c : ℚ) : derivSeries (PowerSeries.C c) = 0 := by
  ext n; simp [coeff_derivSeries]

private lemma derivSeries_one : derivSeries 1 = 0 := derivSeries_C 1

private lemma derivSeries_X : derivSeries PowerSeries.X = 1 := by
  ext n
  cases n with
  | zero => simp [coeff_derivSeries]
  | succ m => simp [coeff_derivSeries, PowerSeries.coeff_X]

private lemma derivSeries_C_mul (c : ℚ) (f : PowerSeries ℚ) :
    derivSeries (PowerSeries.C c * f) = PowerSeries.C c * derivSeries f := by
  ext n; simp only [coeff_derivSeries, PowerSeries.coeff_C_mul]; ring

private lemma derivSeries_mul (f g : PowerSeries ℚ) :
    derivSeries (f * g) = derivSeries f * g + f * derivSeries g := by
  ext n
  rw [map_add, coeff_derivSeries, coeff_mul_range, coeff_mul_range, coeff_mul_range]
  simp only [coeff_derivSeries]
  have h1 :
      ∑ i ∈ Finset.range (n + 1),
          ((i + 1 : ℕ) : ℚ) * PowerSeries.coeff (i + 1) f * PowerSeries.coeff (n - i) g =
        ∑ i ∈ Finset.range (n + 2),
          (i : ℚ) * PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g := by
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
  have h2 :
      ∑ i ∈ Finset.range (n + 1),
          PowerSeries.coeff i f *
            (((n - i + 1 : ℕ) : ℚ) * PowerSeries.coeff (n - i + 1) g) =
        ∑ i ∈ Finset.range (n + 2),
          (((n + 1 - i : ℕ) : ℚ)) * PowerSeries.coeff i f *
            PowerSeries.coeff (n + 1 - i) g := by
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show n - i + 1 = n + 1 - i from by omega]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hcast : (i : ℚ) + ((n + 1 - i : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show i + (n + 1 - i) = n + 1 from by omega)
  calc
    ((n + 1 : ℕ) : ℚ) * (PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g)
        = ((i : ℚ) + ((n + 1 - i : ℕ) : ℚ)) *
            (PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g) := by rw [hcast]
    _ = (i : ℚ) * PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g +
          ((n + 1 - i : ℕ) : ℚ) * PowerSeries.coeff i f *
            PowerSeries.coeff (n + 1 - i) g := by ring

private lemma derivSeries_pow (f : PowerSeries ℚ) :
    ∀ k : ℕ, derivSeries (f ^ k) = PowerSeries.C (k : ℚ) * f ^ (k - 1) * derivSeries f
  | 0 => by simp [derivSeries_one]
  | k + 1 => by
      induction k with
      | zero => simp [pow_one, pow_zero]
      | succ m ih =>
          rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ f (m + 1), derivSeries_mul, ih]
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
          rw [show f ^ (m + 1) = f ^ m * f from pow_succ f m]
          ring

private lemma derivSeries_invOneSeries {f : PowerSeries ℚ} (hf : PowerSeries.coeff 0 f = 1) :
    derivSeries (invOneSeries f) = -(derivSeries f * invOneSeries f ^ 2) := by
  have h := congr_arg derivSeries (mul_invOneSeries hf)
  rw [derivSeries_mul, derivSeries_one] at h
  have hmul := congr_arg (· * invOneSeries f) h
  simp only [zero_mul, add_mul] at hmul
  have h1 : f * derivSeries (invOneSeries f) * invOneSeries f = derivSeries (invOneSeries f) := by
    calc
      f * derivSeries (invOneSeries f) * invOneSeries f
          = derivSeries (invOneSeries f) * (f * invOneSeries f) := by ring
      _ = derivSeries (invOneSeries f) := by rw [mul_invOneSeries hf, mul_one]
  rw [h1] at hmul
  calc
    derivSeries (invOneSeries f)
        = (derivSeries f * invOneSeries f * invOneSeries f + derivSeries (invOneSeries f)) -
            derivSeries f * invOneSeries f ^ 2 := by ring
    _ = -(derivSeries f * invOneSeries f ^ 2) := by rw [hmul]; ring

private lemma derivSeries_compSeries (F : PowerSeries ℚ) {g : PowerSeries ℚ}
    (hg : PowerSeries.coeff 0 g = 0) :
    derivSeries (compSeries F g) = compSeries (derivSeries F) g * derivSeries g := by
  ext n
  rw [coeff_derivSeries, coeff_compSeries_le hg (le_refl (n + 1)), Finset.mul_sum,
    Finset.sum_range_succ']
  simp only [pow_zero, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), mul_zero, add_zero]
  have hstep :
      ∑ k ∈ Finset.range (n + 1),
          ((n + 1 : ℕ) : ℚ) *
            (PowerSeries.coeff (k + 1) F * PowerSeries.coeff (n + 1) (g ^ (k + 1))) =
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (derivSeries F) * PowerSeries.coeff n (g ^ k * derivSeries g) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdk := congr_arg (PowerSeries.coeff n) (derivSeries_pow g (k + 1))
    simp only [coeff_derivSeries, Nat.add_sub_cancel, mul_assoc,
      PowerSeries.coeff_C_mul] at hdk
    rw [coeff_derivSeries]
    calc
      ((n + 1 : ℕ) : ℚ) *
          (PowerSeries.coeff (k + 1) F * PowerSeries.coeff (n + 1) (g ^ (k + 1)))
          = PowerSeries.coeff (k + 1) F *
              (((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) (g ^ (k + 1))) := by ring
      _ = PowerSeries.coeff (k + 1) F *
            (((k + 1 : ℕ) : ℚ) * PowerSeries.coeff n (g ^ k * derivSeries g)) := by rw [hdk]
      _ = ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) F *
            PowerSeries.coeff n (g ^ k * derivSeries g) := by ring
  rw [hstep, coeff_mul_range]
  calc
    ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (derivSeries F) * PowerSeries.coeff n (g ^ k * derivSeries g)
        = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
            PowerSeries.coeff k (derivSeries F) * PowerSeries.coeff i (g ^ k) *
              PowerSeries.coeff (n - i) (derivSeries g) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [coeff_mul_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff k (derivSeries F) * PowerSeries.coeff i (g ^ k)) *
            PowerSeries.coeff (n - i) (derivSeries g) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    _ = ∑ i ∈ Finset.range (n + 1),
          PowerSeries.coeff i (compSeries (derivSeries F) g) *
            PowerSeries.coeff (n - i) (derivSeries g) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [coeff_compSeries_le hg (by omega : i ≤ n)]

private lemma derivSeries_expSeries : derivSeries expSeries = expSeries := by
  ext n
  rw [coeff_derivSeries, expSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    Nat.factorial_succ, Nat.cast_mul]
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp

private lemma derivSeries_sinSeries : derivSeries sinSeries = cosSeries := by
  ext n
  rw [coeff_derivSeries, sinSeries, cosSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hn : n % 2 = 0
  · have h1 : (n + 1) % 2 = 1 := by omega
    have h2 : (n + 1) / 2 = n / 2 := by omega
    rw [if_pos h1, if_pos hn, h2, Nat.factorial_succ, Nat.cast_mul]
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp
  · have h1 : (n + 1) % 2 ≠ 1 := by omega
    rw [if_neg h1, if_neg hn, mul_zero]

private lemma derivSeries_cosSeries : derivSeries cosSeries = -sinSeries := by
  ext n
  rw [coeff_derivSeries, map_neg, cosSeries, sinSeries, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  by_cases hn : n % 2 = 1
  · have h1 : (n + 1) % 2 = 0 := by omega
    have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
    rw [if_pos h1, if_pos hn, h2, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    rw [if_neg h1, if_neg hn, mul_zero, neg_zero]

private lemma derivSeries_coshSeries : derivSeries coshSeries = sinhSeries := by
  ext n
  rw [coeff_derivSeries, coshSeries, sinhSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hn : n % 2 = 1
  · have h1 : (n + 1) % 2 = 0 := by omega
    rw [if_pos h1, if_pos hn, Nat.factorial_succ, Nat.cast_mul]
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    rw [if_neg h1, if_neg hn, mul_zero]

private lemma derivSeries_sinhSeries : derivSeries sinhSeries = coshSeries := by
  ext n
  rw [coeff_derivSeries, sinhSeries, coshSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hn : n % 2 = 0
  · have h1 : (n + 1) % 2 = 1 := by omega
    rw [if_pos h1, if_pos hn, Nat.factorial_succ, Nat.cast_mul]
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp
  · have h1 : (n + 1) % 2 ≠ 1 := by omega
    rw [if_neg h1, if_neg hn, mul_zero]

private lemma expSeries_eq_cosh_add_sinh : expSeries = coshSeries + sinhSeries := by
  ext n
  rw [map_add, expSeries, coshSeries, sinhSeries, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hn : n % 2 = 0
  · have h1 : n % 2 ≠ 1 := by omega
    rw [if_pos hn, if_neg h1, add_zero]
  · have h1 : n % 2 = 1 := by omega
    rw [if_neg hn, if_pos h1, zero_add]

private lemma coeff_zero_expSeries : PowerSeries.coeff 0 expSeries = 1 := by simp [expSeries]
private lemma coeff_zero_sinSeries : PowerSeries.coeff 0 sinSeries = 0 := by simp [sinSeries]
private lemma coeff_zero_cosSeries : PowerSeries.coeff 0 cosSeries = 1 := by simp [cosSeries]
private lemma coeff_zero_coshSeries : PowerSeries.coeff 0 coshSeries = 1 := by simp [coshSeries]
private lemma coeff_zero_sinhSeries : PowerSeries.coeff 0 sinhSeries = 0 := by simp [sinhSeries]
private lemma coeff_zero_arcsinSeries : PowerSeries.coeff 0 arcsinSeries = 0 := by
  simp [arcsinSeries]

private lemma sin_sq_add_cos_sq : sinSeries ^ 2 + cosSeries ^ 2 = 1 := by
  refine eq_of_derivSeries_eq ?_ ?_
  · rw [map_add, sq, sq, coeff_mul_range, coeff_mul_range, Finset.sum_range_one,
      Finset.sum_range_one, Nat.sub_zero, coeff_zero_sinSeries, coeff_zero_cosSeries,
      PowerSeries.coeff_one,
      if_pos rfl]; ring
  · rw [derivSeries_add, derivSeries_pow, derivSeries_pow, derivSeries_sinSeries,
      derivSeries_cosSeries, derivSeries_one]
    change PowerSeries.C ((2 : ℕ) : ℚ) * sinSeries ^ 1 * cosSeries +
      PowerSeries.C ((2 : ℕ) : ℚ) * cosSeries ^ 1 * -sinSeries = 0
    rw [pow_one, pow_one]; ring

private lemma cosh_sq_sub_sinh_sq : coshSeries ^ 2 - sinhSeries ^ 2 = 1 := by
  refine eq_of_derivSeries_eq ?_ ?_
  · rw [map_sub, sq, sq, coeff_mul_range, coeff_mul_range, Finset.sum_range_one,
      Finset.sum_range_one, Nat.sub_zero, coeff_zero_coshSeries, coeff_zero_sinhSeries,
      PowerSeries.coeff_one,
      if_pos rfl]; ring
  · rw [derivSeries_sub, derivSeries_pow, derivSeries_pow, derivSeries_coshSeries,
      derivSeries_sinhSeries, derivSeries_one]
    change PowerSeries.C ((2 : ℕ) : ℚ) * coshSeries ^ 1 * sinhSeries -
      PowerSeries.C ((2 : ℕ) : ℚ) * sinhSeries ^ 1 * coshSeries = 0
    rw [pow_one, pow_one]; ring

private lemma exp_eq_of_ode {f g : PowerSeries ℚ} (hg : PowerSeries.coeff 0 g = 0)
    (hf0 : PowerSeries.coeff 0 f = 1) (hfd : derivSeries f = f * derivSeries g) :
    f = compSeries expSeries g := by
  have heneg : PowerSeries.coeff 0 (-g) = 0 := by rw [map_neg, hg, neg_zero]
  have hprod : derivSeries (f * compSeries expSeries (-g)) = 0 := by
    rw [derivSeries_mul, hfd, derivSeries_compSeries _ heneg, derivSeries_expSeries,
      derivSeries_neg]
    ring
  have hconst : f * compSeries expSeries (-g) = 1 := by
    refine eq_of_derivSeries_eq ?_ (hprod.trans derivSeries_one.symm)
    rw [coeff_mul_range]
    rw [Finset.sum_range_one, Nat.sub_zero, hf0, coeff_zero_compSeries _ _ heneg,
      coeff_zero_expSeries, PowerSeries.coeff_one, if_pos rfl, mul_one]
  have hself : compSeries expSeries g * compSeries expSeries (-g) = 1 := by
    refine eq_of_derivSeries_eq ?_ ?_
    · rw [coeff_mul_range]
      rw [Finset.sum_range_one, Nat.sub_zero, coeff_zero_compSeries _ _ hg,
        coeff_zero_compSeries _ _ heneg, coeff_zero_expSeries, PowerSeries.coeff_one,
        if_pos rfl, mul_one]
    · rw [derivSeries_mul, derivSeries_compSeries _ hg, derivSeries_compSeries _ heneg,
        derivSeries_expSeries, derivSeries_neg, derivSeries_one]
      ring
  calc
    f = f * (compSeries expSeries (-g) * compSeries expSeries g) := by
        rw [mul_comm (compSeries expSeries (-g)), hself, mul_one]
    _ = (f * compSeries expSeries (-g)) * compSeries expSeries g := by ring
    _ = compSeries expSeries g := by rw [hconst, one_mul]

private lemma compSeries_expSeries_add {f g : PowerSeries ℚ}
    (hf : PowerSeries.coeff 0 f = 0) (hg : PowerSeries.coeff 0 g = 0) :
    compSeries expSeries (f + g) = compSeries expSeries f * compSeries expSeries g := by
  have hfg : PowerSeries.coeff 0 (f + g) = 0 := by rw [map_add, hf, hg, add_zero]
  symm
  refine exp_eq_of_ode hfg ?_ ?_
  · rw [coeff_mul_range]
    rw [Finset.sum_range_one, Nat.sub_zero, coeff_zero_compSeries _ _ hf,
      coeff_zero_compSeries _ _ hg, coeff_zero_expSeries, mul_one]
  · rw [derivSeries_mul, derivSeries_compSeries _ hf, derivSeries_compSeries _ hg,
      derivSeries_expSeries, derivSeries_add]
    ring

private lemma compSeries_expSeries_zero : compSeries expSeries 0 = 1 := by
  ext n
  cases n with
  | zero => simp [compSeries, coeff_zero_expSeries]
  | succ m =>
      rw [compSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        if_neg (Nat.succ_ne_zero m)]
      refine Finset.sum_eq_zero fun k _ => ?_
      cases k with
      | zero => simp [PowerSeries.coeff_one]
      | succ j => simp [zero_pow (Nat.succ_ne_zero j)]

private lemma compSeries_expSeries_mul_neg {g : PowerSeries ℚ} (hg : PowerSeries.coeff 0 g = 0) :
    compSeries expSeries g * compSeries expSeries (-g) = 1 := by
  have heneg : PowerSeries.coeff 0 (-g) = 0 := by rw [map_neg, hg, neg_zero]
  rw [← compSeries_expSeries_add hg heneg, add_neg_cancel, compSeries_expSeries_zero]

private lemma compSeries_expSeries_nat_mul {g : PowerSeries ℚ} (hg : PowerSeries.coeff 0 g = 0) :
    ∀ k : ℕ, compSeries expSeries (PowerSeries.C (k : ℚ) * g) = compSeries expSeries g ^ k
  | 0 => by simp [compSeries_expSeries_zero]
  | k + 1 => by
      have hkg : PowerSeries.coeff 0 (PowerSeries.C (k : ℚ) * g) = 0 := by
        rw [PowerSeries.coeff_C_mul, hg, mul_zero]
      rw [Nat.cast_add, Nat.cast_one, map_add, map_one, add_mul, one_mul,
        compSeries_expSeries_add hkg hg, compSeries_expSeries_nat_mul hg k, pow_succ]

private lemma derivSeries_logOneSeries {f : PowerSeries ℚ} (hf : PowerSeries.coeff 0 f = 1) :
    derivSeries (logOneSeries f) = derivSeries f * invOneSeries f := by
  have hg : PowerSeries.coeff 0 (f - 1) = 0 := by
    rw [map_sub, hf, PowerSeries.coeff_one, if_pos rfl, sub_self]
  rw [logOneSeries, derivSeries_compSeries _ hg]
  have hd :
      derivSeries
          (PowerSeries.mk fun k => if k = 0 then 0 else (-1 : ℚ) ^ (k - 1) / (k : ℚ)) =
        PowerSeries.mk fun k => (-1 : ℚ) ^ k := by
    ext n
    rw [coeff_derivSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp
  have hdf : derivSeries (f - 1) = derivSeries f := by
    rw [derivSeries_sub, derivSeries_one, sub_zero]
  rw [hd, hdf, invOneSeries, mul_comm]

private lemma exp_logOneSeries {f : PowerSeries ℚ} (hf : PowerSeries.coeff 0 f = 1) :
    compSeries expSeries (logOneSeries f) = f := by
  have hlog0 : PowerSeries.coeff 0 (logOneSeries f) = 0 := by
    have hg : PowerSeries.coeff 0 (f - 1) = 0 := by
      rw [map_sub, hf, PowerSeries.coeff_one, if_pos rfl, sub_self]
    rw [logOneSeries, coeff_zero_compSeries _ _ hg, PowerSeries.coeff_mk, if_pos rfl]
  symm
  refine exp_eq_of_ode hlog0 hf ?_
  rw [derivSeries_logOneSeries hf]
  calc
    derivSeries f = derivSeries f * (f * invOneSeries f) := by
        rw [mul_invOneSeries hf, mul_one]
    _ = f * (derivSeries f * invOneSeries f) := by ring

private lemma derivSeries_arcsin_ode :
    (1 - PowerSeries.X ^ 2) * derivSeries (derivSeries arcsinSeries) =
      PowerSeries.X * derivSeries arcsinSeries := by
  set D := derivSeries arcsinSeries
  have hD : ∀ n : ℕ, PowerSeries.coeff n D =
      if n % 2 = 0 then ((Nat.choose n (n / 2) : ℕ) : ℚ) / (4 : ℚ) ^ (n / 2) else 0 := by
    intro n
    rw [coeff_derivSeries, arcsinSeries, PowerSeries.coeff_mk]
    by_cases hn : n % 2 = 0
    · have h1 : (n + 1) % 2 = 1 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      have h3 : 2 * (n / 2) = n := by omega
      rw [if_pos h1, if_pos hn, h2, h3]
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp
    · have h1 : (n + 1) % 2 ≠ 1 := by omega
      rw [if_neg h1, if_neg hn, mul_zero]
  ext n
  have hlhs :
      PowerSeries.coeff n ((1 - PowerSeries.X ^ 2) * derivSeries D) =
        PowerSeries.coeff n (derivSeries D) -
          (if 2 ≤ n then PowerSeries.coeff (n - 2) (derivSeries D) else 0) := by
    rw [sub_mul, one_mul, map_sub]
    congr 1
    cases n with
    | zero => simp [sq, mul_assoc]
    | succ m =>
        cases m with
        | zero => simp [sq, mul_assoc]
        | succ k => simp [sq, mul_assoc]
  rw [hlhs]
  cases n with
  | zero =>
      simp [coeff_derivSeries, hD, PowerSeries.coeff_zero_X, coeff_mul_range]
  | succ m =>
      rw [PowerSeries.coeff_succ_X_mul]
      by_cases hm : m % 2 = 0
      · set j := m / 2
        have hmj : m = 2 * j := by omega
        rw [hmj]
        have he1 : (2 * j + 2) % 2 = 0 := by omega
        have he2 : (2 * j) % 2 = 0 := by omega
        have hd1 : (2 * j + 2) / 2 = j + 1 := by omega
        have hd2 : (2 * j) / 2 = j := by omega
        have hstep :
            ((2 * j + 2 : ℕ) : ℚ) *
                (((Nat.choose (2 * j + 2) (j + 1) : ℕ) : ℚ) / (4 : ℚ) ^ (j + 1)) =
              ((2 * j + 1 : ℕ) : ℚ) *
                (((Nat.choose (2 * j) j : ℕ) : ℚ) / (4 : ℚ) ^ j) := by
          have hnat :
              (j + 1) * Nat.choose (2 * j + 2) (j + 1) =
                2 * (2 * j + 1) * Nat.choose (2 * j) j := by
            have h1 : Nat.choose (2 * j + 2) (j + 1) * (j + 1) =
                (2 * j + 2) * Nat.choose (2 * j + 1) j := by
              have := Nat.add_one_mul_choose_eq (2 * j + 1) j; linarith
            have h2 : Nat.choose (2 * j + 1) j * (j + 1) =
                (2 * j + 1) * Nat.choose (2 * j) j := by
              have hsym : Nat.choose (2 * j + 1) j = Nat.choose (2 * j + 1) (j + 1) := by
                simpa [show j + (j + 1) = 2 * j + 1 from by ring] using
                  (Nat.choose_symm_add (a := j) (b := j + 1))
              rw [hsym, ← Nat.add_one_mul_choose_eq (2 * j) j]
            have h3 : (j + 1) * ((j + 1) * Nat.choose (2 * j + 2) (j + 1)) =
                (j + 1) * (2 * (2 * j + 1) * Nat.choose (2 * j) j) := by nlinarith
            exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) h3
          have hq :
              ((j + 1 : ℕ) : ℚ) * ((Nat.choose (2 * j + 2) (j + 1) : ℕ) : ℚ) =
                2 * ((2 * j + 1 : ℕ) : ℚ) * ((Nat.choose (2 * j) j : ℕ) : ℚ) := by
            exact_mod_cast hnat
          rw [pow_succ]
          have h4 : (4 : ℚ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
          field_simp
          push_cast at hq ⊢
          linarith
        cases hj : j with
        | zero =>
            have h0 := hstep
            rw [hj] at h0
            simp only [Nat.mul_zero, zero_add, show ¬(2 ≤ 1) from by omega, if_false,
              sub_zero, coeff_derivSeries, hD] at h0 ⊢
            norm_num at h0 ⊢
        | succ r =>
            have hge : 2 ≤ 2 * (r + 1) + 1 := by omega
            have hsub3 : 2 * (r + 1) + 1 - 2 = 2 * r + 1 := by omega
            have h11 : PowerSeries.coeff (2 * (r + 1) + 1) (derivSeries D) =
                ((2 * (r + 1) + 2 : ℕ) : ℚ) * PowerSeries.coeff (2 * (r + 1) + 2) D := by
              rw [coeff_derivSeries]
            have h12 : PowerSeries.coeff (2 * r + 1) (derivSeries D) =
                ((2 * (r + 1) : ℕ) : ℚ) * PowerSeries.coeff (2 * (r + 1)) D := by
              rw [coeff_derivSeries, show 2 * r + 1 + 1 = 2 * (r + 1) from by ring]
            have hr1 : (2 * (r + 1) + 2) % 2 = 0 := by omega
            have hr2 : (2 * (r + 1)) % 2 = 0 := by omega
            have hrd1 : (2 * (r + 1) + 2) / 2 = r + 2 := by omega
            have hrd2 : (2 * (r + 1)) / 2 = r + 1 := by omega
            have hsr := hstep
            rw [hj] at hsr
            rw [if_pos hge, hsub3, h11, h12, hD, hD, if_pos hr1, if_pos hr2,
              hrd1, hrd2, hsr]
            push_cast; ring
      · have h1 : (m + 2) % 2 ≠ 0 := by omega
        rw [coeff_derivSeries, hD, if_neg h1, mul_zero, hD, if_neg hm]
        cases m with
        | zero => omega
        | succ k =>
            have hge : 2 ≤ k + 2 := by omega
            have h2 : (k + 2 - 2 + 1) % 2 ≠ 0 := by omega
            rw [if_pos hge, coeff_derivSeries, hD, if_neg h2, mul_zero, sub_zero]

private lemma compSeries_arcsin_sin : compSeries arcsinSeries sinSeries = PowerSeries.X := by
  set D := derivSeries arcsinSeries
  have hW : compSeries D sinSeries * cosSeries = 1 := by
    refine eq_of_derivSeries_eq ?_ ?_
    · rw [coeff_mul_range]
      simp [D, coeff_zero_compSeries _ _ coeff_zero_sinSeries, coeff_derivSeries,
        arcsinSeries, coeff_zero_cosSeries]
    · have hode := congr_arg (fun P => compSeries P sinSeries) derivSeries_arcsin_ode
      rw [compSeries_mul _ _ coeff_zero_sinSeries, compSeries_mul _ _ coeff_zero_sinSeries,
        compSeries_sub, compSeries_one, compSeries_pow _ coeff_zero_sinSeries,
        compSeries_X coeff_zero_sinSeries] at hode
      have hcos2 : 1 - sinSeries ^ 2 = cosSeries ^ 2 := by
        rw [← sin_sq_add_cos_sq]; ring
      rw [hcos2] at hode
      rw [derivSeries_mul, derivSeries_compSeries _ coeff_zero_sinSeries,
        derivSeries_sinSeries, derivSeries_cosSeries, derivSeries_one]
      calc
        compSeries (derivSeries D) sinSeries * cosSeries * cosSeries +
            compSeries D sinSeries * -sinSeries
            = cosSeries ^ 2 * compSeries (derivSeries D) sinSeries -
                sinSeries * compSeries D sinSeries := by ring
        _ = 0 := by rw [hode, sub_self]
  refine eq_of_derivSeries_eq ?_ ?_
  · rw [coeff_zero_compSeries _ _ coeff_zero_sinSeries, coeff_zero_arcsinSeries,
      PowerSeries.coeff_zero_X]
  · rw [derivSeries_compSeries _ coeff_zero_sinSeries, derivSeries_sinSeries,
      derivSeries_X, hW]

private lemma compSeries_left_cancel {F g₁ g₂ : PowerSeries ℚ}
    (hF0 : PowerSeries.coeff 0 F = 0) (hF1 : PowerSeries.coeff 1 F ≠ 0)
    (hg₁ : PowerSeries.coeff 0 g₁ = 0) (hg₂ : PowerSeries.coeff 0 g₂ = 0)
    (heq : compSeries F g₁ = compSeries F g₂) : g₁ = g₂ := by
  have hall : ∀ N : ℕ, ∀ m ≤ N, PowerSeries.coeff m g₁ = PowerSeries.coeff m g₂ := by
    intro N
    induction N with
    | zero =>
        intro m hm
        have hm0 : m = 0 := by omega
        rw [hm0, hg₁, hg₂]
    | succ n ih =>
        intro m hm
        by_cases hmn : m ≤ n
        · exact ih m hmn
        · have hme : m = n + 1 := by omega
          rw [hme]
          have hpow : ∀ k : ℕ, 2 ≤ k →
              PowerSeries.coeff (n + 1) (g₁ ^ k) = PowerSeries.coeff (n + 1) (g₂ ^ k) := by
            intro k hk
            induction k with
            | zero => omega
            | succ r ihr =>
                cases r with
                | zero => omega
                | succ s =>
                    rw [pow_succ g₁, pow_succ g₂, coeff_mul_range, coeff_mul_range]
                    refine Finset.sum_congr rfl fun i hi => ?_
                    rw [Finset.mem_range] at hi
                    by_cases hi0 : i = 0
                    · rw [hi0, coeff_pow_eq_zero_of_lt hg₁ (Nat.succ_pos s),
                        coeff_pow_eq_zero_of_lt hg₂ (Nat.succ_pos s), zero_mul, zero_mul]
                    · by_cases hin : i = n + 1
                      · rw [hin, Nat.sub_self, hg₁, hg₂, mul_zero, mul_zero]
                      · have h1 :
                            PowerSeries.coeff i (g₁ ^ (s + 1)) =
                              PowerSeries.coeff i (g₂ ^ (s + 1)) := by
                          clear ihr
                          have hpow : ∀ q m : ℕ, m ≤ n →
                              PowerSeries.coeff m (g₁ ^ (q + 1)) =
                                PowerSeries.coeff m (g₂ ^ (q + 1)) := by
                            intro q
                            induction q with
                            | zero => intro m hm; simpa using ih m hm
                            | succ t iht =>
                                intro m hm
                                rw [pow_succ g₁, pow_succ g₂, coeff_mul_range, coeff_mul_range]
                                refine Finset.sum_congr rfl fun j hj => ?_
                                rw [Finset.mem_range] at hj
                                rw [iht j (by omega), ih (m - j) (by omega)]
                          exact hpow s i (by omega)
                        rw [h1, ih (n + 1 - i) (by omega)]
          have hc := congr_arg (PowerSeries.coeff (n + 1)) heq
          rw [compSeries, PowerSeries.coeff_mk, compSeries, PowerSeries.coeff_mk] at hc
          have hsplit : ∀ g : PowerSeries ℚ,
              ∑ k ∈ Finset.range (n + 2),
                  PowerSeries.coeff k F * PowerSeries.coeff (n + 1) (g ^ k) =
                PowerSeries.coeff 1 F * PowerSeries.coeff (n + 1) g +
                  ∑ k ∈ Finset.Ico 2 (n + 2),
                    PowerSeries.coeff k F * PowerSeries.coeff (n + 1) (g ^ k) := by
            intro g
            have h01 : Finset.range (n + 2) = insert 0 (insert 1 (Finset.Ico 2 (n + 2))) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
            simp [hF0, pow_one]
          rw [hsplit g₁, hsplit g₂] at hc
          have htail :
              ∑ k ∈ Finset.Ico 2 (n + 2),
                  PowerSeries.coeff k F * PowerSeries.coeff (n + 1) (g₁ ^ k) =
                ∑ k ∈ Finset.Ico 2 (n + 2),
                  PowerSeries.coeff k F * PowerSeries.coeff (n + 1) (g₂ ^ k) :=
            Finset.sum_congr rfl fun k hk => by
              rw [hpow k (Finset.mem_Ico.mp hk).1]
          rw [htail] at hc
          exact mul_left_cancel₀ hF1 (add_right_cancel hc)
  ext n
  exact hall n n (le_refl n)

private lemma sum_range_filter_eq {α : Type*} [AddCommMonoid α] (N : ℕ) (p : ℕ → Prop)
    [DecidablePred p] (f : ℕ → α) (hz : ∀ i ∈ Finset.range N, ¬p i → f i = 0) :
    ∑ i ∈ Finset.range N, f i = ∑ i ∈ (Finset.range N).filter p, f i := by
  symm
  refine Finset.sum_subset (Finset.filter_subset p _) fun i hi hnp => ?_
  rw [Finset.mem_filter] at hnp
  exact hz i hi (fun hp => hnp ⟨hi, hp⟩)

private lemma sum_range_even_only (m : ℕ) (f : ℕ → ℚ)
    (hodd : ∀ r ∈ Finset.range (m + 1), r % 2 ≠ 0 → f r = 0) :
    ∑ r ∈ Finset.range (m + 1), f r = ∑ j ∈ Finset.range (m / 2 + 1), f (2 * j) := by
  rw [sum_range_filter_eq (m + 1) (fun r => r % 2 = 0) f hodd]
  symm
  refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_range]; omega
  · intro j₁ _ j₂ _ h; omega
  · intro r hr; rw [Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨r / 2, Finset.mem_range.mpr (by omega), by omega⟩

private lemma sum_range_odd_only (m : ℕ) (f : ℕ → ℚ)
    (heven : ∀ i ∈ Finset.range (2 * m + 1), i % 2 = 0 → f i = 0) :
    ∑ i ∈ Finset.range (2 * m + 1), f i = ∑ j ∈ Finset.range m, f (2 * j + 1) := by
  rw [sum_range_filter_eq (2 * m + 1) (fun i => i % 2 = 1) f
    (fun i hi h => heven i hi (by omega))]
  symm
  refine Finset.sum_bij (fun j _ => 2 * j + 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_range]; omega
  · intro j₁ _ j₂ _ h; omega
  · intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨i / 2, Finset.mem_range.mpr (by omega), by omega⟩

private lemma coeff_sinSeries_pow (k n : ℕ) :
    PowerSeries.coeff n (sinSeries ^ k) =
      ((k.factorial : ℕ) : ℚ) * (sinBell k n : ℚ) / ((n.factorial : ℕ) : ℚ) := by
  induction k generalizing n with
  | zero =>
      cases n with
      | zero => simp [sinBell]
      | succ m => simp [sinBell, PowerSeries.coeff_one]
  | succ k ih =>
      cases n with
      | zero =>
          rw [pow_succ, coeff_mul_range]
          simp [sinBell, coeff_zero_sinSeries]
      | succ m =>
          have hd := congr_arg (PowerSeries.coeff m) (derivSeries_pow sinSeries (k + 1))
          rw [coeff_derivSeries, derivSeries_sinSeries] at hd
          simp only [Nat.add_sub_cancel, mul_assoc, PowerSeries.coeff_C_mul] at hd
          rw [coeff_mul_range] at hd
          have hsum :
              ∑ i ∈ Finset.range (m + 1),
                  PowerSeries.coeff i (sinSeries ^ k) * PowerSeries.coeff (m - i) cosSeries =
                (((k.factorial : ℕ) : ℚ) / ((m.factorial : ℕ) : ℚ)) *
                  (sinBell (k + 1) (m + 1) : ℚ) := by
            have hswap :
                ∑ i ∈ Finset.range (m + 1),
                    PowerSeries.coeff i (sinSeries ^ k) *
                      PowerSeries.coeff (m - i) cosSeries =
                  ∑ r ∈ Finset.range (m + 1),
                    PowerSeries.coeff r cosSeries *
                      PowerSeries.coeff (m - r) (sinSeries ^ k) := by
              rw [← coeff_mul_range, mul_comm, coeff_mul_range]
            rw [hswap, sinBell, Int.cast_sum, Finset.mul_sum]
            have heven :
                ∑ r ∈ Finset.range (m + 1),
                    PowerSeries.coeff r cosSeries *
                      PowerSeries.coeff (m - r) (sinSeries ^ k) =
                  ∑ j ∈ Finset.range (m / 2 + 1),
                    PowerSeries.coeff (2 * j) cosSeries *
                      PowerSeries.coeff (m - 2 * j) (sinSeries ^ k) := by
              refine sum_range_even_only m _ fun r _ hre => ?_
              rw [cosSeries, PowerSeries.coeff_mk, if_neg hre, zero_mul]
            rw [heven]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            have hle : 2 * j ≤ m := by omega
            have hev : (2 * j) % 2 = 0 := by omega
            have hdiv : 2 * j / 2 = j := by omega
            rw [cosSeries, PowerSeries.coeff_mk, if_pos hev, hdiv, ih (m - 2 * j)]
            have hch :
                ((Nat.choose m (2 * j) : ℕ) : ℚ) =
                  ((m.factorial : ℕ) : ℚ) /
                    (((2 * j).factorial : ℕ) : ℚ) /
                    (((m - 2 * j).factorial : ℕ) : ℚ) := by
              have hmul := Nat.choose_mul_factorial_mul_factorial hle
              have hq :
                  ((Nat.choose m (2 * j) : ℕ) : ℚ) *
                      (((2 * j).factorial : ℕ) : ℚ) *
                      (((m - 2 * j).factorial : ℕ) : ℚ) =
                    ((m.factorial : ℕ) : ℚ) := by exact_mod_cast hmul
              have hf1 : (((2 * j).factorial : ℕ) : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have hf2 : (((m - 2 * j).factorial : ℕ) : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              field_simp
              linarith
            push_cast
            rw [hch]
            have hfm : ((m.factorial : ℕ) : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hf1 : (((2 * j).factorial : ℕ) : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hf2 : (((m - 2 * j).factorial : ℕ) : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp
          rw [hsum] at hd
          have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hfm : ((m.factorial : ℕ) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          rw [Nat.factorial_succ k, Nat.factorial_succ m, Nat.cast_mul, Nat.cast_mul]
          field_simp at hd ⊢
          linarith

/-- Coefficient formula for `exp(z * sin(x))`: `n! * [x^n] exp(z * sin(x)) = P_n(z)`. -/
theorem coeff_exp_mul_sin (z : ℤ) (n : ℕ) :
    PowerSeries.coeff n (compSeries expSeries (PowerSeries.C (z : ℚ) * sinSeries)) =
      (expSinPoly n z : ℚ) / ((n.factorial : ℕ) : ℚ) := by
  rw [compSeries, PowerSeries.coeff_mk, expSinPoly, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, coeff_sinSeries_pow, expSeries,
    PowerSeries.coeff_mk]
  have hfk : ((k.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfn : ((n.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast
  field_simp

/-- Differential recurrence `P_{m + 1}(z) = z * ∑_{j = 0}^{⌊m/2⌋} (-1)^j C(m, 2j) P_{m - 2j}(z)`,
expressed equivalently via `[x^m] (cos(x) * exp(z * sin(x)))`. -/
theorem coeff_cos_mul_exp_sin (z : ℤ) (m : ℕ) :
    PowerSeries.coeff m
        (cosSeries * compSeries expSeries (PowerSeries.C (z : ℚ) * sinSeries)) =
      (∑ j ∈ Finset.range (m / 2 + 1),
          (-1 : ℤ) ^ j * (Nat.choose m (2 * j) : ℤ) * expSinPoly (m - 2 * j) z : ℤ) /
        ((m.factorial : ℕ) : ℚ) := by
  rw [coeff_mul_range, Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  have heven :
      ∑ r ∈ Finset.range (m + 1),
          PowerSeries.coeff r cosSeries *
            PowerSeries.coeff (m - r)
              (compSeries expSeries (PowerSeries.C (z : ℚ) * sinSeries)) =
        ∑ j ∈ Finset.range (m / 2 + 1),
          PowerSeries.coeff (2 * j) cosSeries *
            PowerSeries.coeff (m - 2 * j)
              (compSeries expSeries (PowerSeries.C (z : ℚ) * sinSeries)) := by
    refine sum_range_even_only m _ fun r _ hre => ?_
    rw [cosSeries, PowerSeries.coeff_mk, if_neg hre, zero_mul]
  rw [heven]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hle : 2 * j ≤ m := by omega
  have hev : (2 * j) % 2 = 0 := by omega
  have hdiv : 2 * j / 2 = j := by omega
  rw [cosSeries, PowerSeries.coeff_mk, if_pos hev, hdiv, coeff_exp_mul_sin]
  have hmul :
      ((Nat.choose m (2 * j) : ℕ) : ℚ) *
          (((2 * j).factorial : ℕ) : ℚ) *
          (((m - 2 * j).factorial : ℕ) : ℚ) =
        ((m.factorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hfm : ((m.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf1 : (((2 * j).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (((m - 2 * j).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp
  rw [← hmul]
  ring

/-- Polynomial identity `P_n(c * n) = c * n * a_c(n)` for every `c ∈ ℤ` and `n ≥ 1`. -/
theorem expSinPoly_eq_mul_aParam (c : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    expSinPoly n (c * (n : ℤ)) = c * (n : ℤ) * aParam c n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  set z : ℤ := c * ((m + 1 : ℕ) : ℤ)
  have h0 : PowerSeries.coeff 0 (PowerSeries.C (z : ℚ) * sinSeries) = 0 := by
    rw [PowerSeries.coeff_C_mul, coeff_zero_sinSeries, mul_zero]
  have hd := congr_arg (PowerSeries.coeff m)
    (derivSeries_compSeries expSeries h0)
  rw [coeff_derivSeries, derivSeries_expSeries, derivSeries_C_mul, derivSeries_sinSeries,
    show compSeries expSeries (PowerSeries.C (z : ℚ) * sinSeries) *
        (PowerSeries.C (z : ℚ) * cosSeries) =
      PowerSeries.C (z : ℚ) *
        (cosSeries * compSeries expSeries (PowerSeries.C (z : ℚ) * sinSeries)) from by ring,
    PowerSeries.coeff_C_mul, coeff_exp_mul_sin, coeff_cos_mul_exp_sin] at hd
  have hfac : (((m + 1).factorial : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) * ((m.factorial : ℕ) : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hfm : ((m.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [hfac] at hd
  have hq : (expSinPoly (m + 1) z : ℚ) = (z : ℚ) * (aParam c (m + 1) : ℚ) := by
    simp only [aParam]
    field_simp at hd
    exact hd
  exact_mod_cast hq

/-- Relation `A293021(n) = n * a(n)` and `P_n(n) = n * a(n)` for every `n ≥ 1`. -/
theorem a293021_eq_mul_a (n : ℕ) (hn : 1 ≤ n) :
    a293021 n = (n : ℤ) * a n := by
  simpa [a293021, a] using expSinPoly_eq_mul_aParam 1 n hn

/-- Bala's Proposition 1: `a(n) = (n - 1)! * [x^n] exp(n * sin(x))` for every `n ≥ 1`. -/
theorem a_eq_factorial_mul_coeff_exp_sin (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) =
      (((n - 1).factorial : ℕ) : ℚ) *
        PowerSeries.coeff n (compSeries expSeries (PowerSeries.C (n : ℚ) * sinSeries)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show ((((m + 1 : ℕ) : ℚ))) = (((m + 1 : ℕ) : ℤ) : ℚ) from by simp,
    coeff_exp_mul_sin, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
  have heq : (expSinPoly (m + 1) ((m + 1 : ℕ) : ℤ) : ℚ) =
      ((m + 1 : ℕ) : ℚ) * (a (m + 1) : ℚ) := by
    exact_mod_cast a293021_eq_mul_a (m + 1) (by omega)
  rw [heq]
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hfm : ((m.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

/-- Expansion `a(n) = ∑_{k = 1}^n S(k, n) * n^{k - 1}` for every `n ≥ 1`. -/
theorem a_eq_sum_sinBell (n : ℕ) (hn : 1 ≤ n) :
    a n = ∑ k ∈ Finset.Icc 1 n, sinBell k n * (n : ℤ) ^ (k - 1) := by
  have hne : (n : ℤ) ≠ 0 := by omega
  refine mul_left_cancel₀ hne ?_
  rw [← a293021_eq_mul_a n hn, a293021, expSinPoly]
  have h0 : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hsb0 : sinBell 0 n = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rfl
  rw [h0, Finset.sum_insert (by simp), hsb0, zero_mul, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [show j + 1 - 1 = j from rfl, pow_succ]; ring

private noncomputable def lagrangeUSeq (c : ℤ) : ℕ → ℕ → ℚ
  | 0 => fun _ => 0
  | N + 1 =>
      let prev := PowerSeries.mk (lagrangeUSeq c N)
      let rhs := PowerSeries.X *
        compSeries expSeries (PowerSeries.C (c : ℚ) * compSeries sinSeries prev)
      fun k => if k ≤ N + 1 then PowerSeries.coeff k rhs else 0

private lemma lagrangeUSeq_agree (c : ℤ) :
    ∀ N M : ℕ, N ≤ M → ∀ k ≤ N, lagrangeUSeq c M k = lagrangeUSeq c N k
  | 0, M, _, k, hk => by
      have hk0 : k = 0 := by omega
      subst hk0
      cases M with
      | zero => rfl
      | succ r => simp [lagrangeUSeq]
  | N + 1, M, hNM, k, hk => by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
      have hNr : N ≤ r := by omega
      simp only [lagrangeUSeq, if_pos hk, if_pos (by omega : k ≤ r + 1)]
      cases k with
      | zero => simp
      | succ j =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
          have hjN : j ≤ N := by omega
          have hprev : ∀ m ≤ N,
              PowerSeries.coeff m (PowerSeries.mk (lagrangeUSeq c r)) =
                PowerSeries.coeff m (PowerSeries.mk (lagrangeUSeq c N)) := by
            intro m hm
            simp only [PowerSeries.coeff_mk]
            exact lagrangeUSeq_agree c N r hNr m hm
          have hsin : ∀ m ≤ N,
              PowerSeries.coeff m
                  (PowerSeries.C (c : ℚ) *
                    compSeries sinSeries (PowerSeries.mk (lagrangeUSeq c r))) =
                PowerSeries.coeff m
                  (PowerSeries.C (c : ℚ) *
                    compSeries sinSeries (PowerSeries.mk (lagrangeUSeq c N))) := by
            intro m hm
            simp only [PowerSeries.coeff_C_mul]
            rw [compSeries_congr_trunc sinSeries hprev m hm]
          exact compSeries_congr_trunc expSeries hsin j hjN

private lemma exists_lagrangeU (c : ℤ) :
    ∃ U : PowerSeries ℚ, PowerSeries.coeff 0 U = 0 ∧
      U = PowerSeries.X *
        compSeries expSeries (PowerSeries.C (c : ℚ) * compSeries sinSeries U) := by
  let U : PowerSeries ℚ := PowerSeries.mk fun n => lagrangeUSeq c n n
  refine ⟨U, by simp [U, lagrangeUSeq], ?_⟩
  ext n
  cases n with
  | zero => simp [U, lagrangeUSeq]
  | succ m =>
      have hU : PowerSeries.coeff (m + 1) U = lagrangeUSeq c (m + 1) (m + 1) := by
        simp [U]
      rw [hU, PowerSeries.coeff_succ_X_mul]
      simp only [lagrangeUSeq, le_refl, if_true, PowerSeries.coeff_succ_X_mul]
      have hprev : ∀ k ≤ m,
          PowerSeries.coeff k (PowerSeries.mk (lagrangeUSeq c m)) = PowerSeries.coeff k U := by
        intro k hk
        simp only [U, PowerSeries.coeff_mk]
        exact lagrangeUSeq_agree c k m hk k (le_refl k)
      have hsin : ∀ k ≤ m,
          PowerSeries.coeff k
              (PowerSeries.C (c : ℚ) *
                compSeries sinSeries (PowerSeries.mk (lagrangeUSeq c m))) =
            PowerSeries.coeff k
              (PowerSeries.C (c : ℚ) * compSeries sinSeries U) := by
        intro k hk
        simp only [PowerSeries.coeff_C_mul]
        rw [compSeries_congr_trunc sinSeries hprev k hk]
      exact compSeries_congr_trunc expSeries hsin m (le_refl m)

/-- Algebraic Lagrange inversion and e.g.f. characterization for the full one-parameter family
`a_c(n)`: `A_c(x) = sin(x * exp(c * A_c(x)))`, `A_c(x)` is the unique solution in
`PowerSeries ℚ`, and `arcsin(A_c(x)) * exp(-c * A_c(x)) = x`. -/
theorem egfParam_functional_eq (c : ℤ) :
    egfParam c =
        compSeries sinSeries
          (PowerSeries.X * compSeries expSeries (PowerSeries.C (c : ℚ) * egfParam c)) ∧
      (∀ B : PowerSeries ℚ,
        B = compSeries sinSeries
              (PowerSeries.X * compSeries expSeries (PowerSeries.C (c : ℚ) * B)) →
          B = egfParam c) ∧
      compSeries
          (arcsinSeries * compSeries expSeries (PowerSeries.C (-(c : ℚ)) * PowerSeries.X))
          (egfParam c) = PowerSeries.X := by
  obtain ⟨U, hU0, hUeq⟩ := exists_lagrangeU c
  set B := compSeries sinSeries U
  have hB0 : PowerSeries.coeff 0 B = 0 := by
    rw [coeff_zero_compSeries _ _ hU0, coeff_zero_sinSeries]
  have hBfe :
      B = compSeries sinSeries
            (PowerSeries.X * compSeries expSeries (PowerSeries.C (c : ℚ) * B)) := by
    simpa only [B] using congr_arg (compSeries sinSeries) hUeq
  set g : PowerSeries ℚ := PowerSeries.C (c : ℚ) * sinSeries
  have hg0 : PowerSeries.coeff 0 g = 0 := by
    simp only [g, PowerSeries.coeff_C_mul, coeff_zero_sinSeries, mul_zero]
  have hng0 : PowerSeries.coeff 0 (-g) = 0 := by rw [map_neg, hg0, neg_zero]
  set E : PowerSeries ℚ := compSeries expSeries g
  set H : PowerSeries ℚ := compSeries expSeries (-g)
  have hEH : E * H = 1 := compSeries_expSeries_mul_neg hg0
  set G : PowerSeries ℚ := PowerSeries.X * H
  have hG0 : PowerSeries.coeff 0 G = 0 := by simp [G]
  have hG1 : PowerSeries.coeff 1 G ≠ 0 := by
    rw [PowerSeries.coeff_succ_X_mul, coeff_zero_compSeries _ _ hng0, coeff_zero_expSeries]
    exact one_ne_zero
  have hGU : compSeries G U = PowerSeries.X := by
    rw [compSeries_mul _ _ hU0, compSeries_X hU0, compSeries_assoc _ hng0 hU0]
    have harg : compSeries (-g) U = -(PowerSeries.C (c : ℚ) * B) := by
      simp only [g, B, compSeries_neg, compSeries_C_mul]
    rw [harg]
    have hcB0 : PowerSeries.coeff 0 (PowerSeries.C (c : ℚ) * B) = 0 := by
      rw [PowerSeries.coeff_C_mul, hB0, mul_zero]
    calc
      U * compSeries expSeries (-(PowerSeries.C (c : ℚ) * B))
          = PowerSeries.X *
              (compSeries expSeries (PowerSeries.C (c : ℚ) * B) *
                compSeries expSeries (-(PowerSeries.C (c : ℚ) * B))) := by
            conv_lhs => arg 1; rw [hUeq]
            rw [mul_assoc]
      _ = PowerSeries.X := by rw [compSeries_expSeries_mul_neg hcB0, mul_one]
  have hUG : compSeries U G = PowerSeries.X := by
    have hUG0 : PowerSeries.coeff 0 (compSeries U G) = 0 := by
      rw [coeff_zero_compSeries _ _ hG0, hU0]
    refine compSeries_left_cancel hG0 hG1 hUG0 PowerSeries.coeff_zero_X ?_
    rw [← compSeries_assoc G hU0 hG0, hGU, compSeries_X hG0, compSeries_id_right]
  have hBG : compSeries B G = sinSeries := by
    simp only [B]
    rw [compSeries_assoc sinSeries hU0 hG0, hUG, compSeries_id_right]
  have hBA : B = egfParam c := by
    ext n
    cases n with
    | zero => simp [hB0, egfParam, aParam]
    | succ m =>
        set N := m + 1
        have hdBG := congr_arg (fun P => E ^ N * derivSeries P) hBG
        rw [derivSeries_compSeries _ hG0, derivSeries_sinSeries] at hdBG
        have hcN := congr_arg (PowerSeries.coeff m) hdBG
        have hrhs :
            PowerSeries.coeff m (E ^ N * cosSeries) =
              ((N : ℕ) : ℚ) * PowerSeries.coeff N (egfParam c) := by
          have hEN : E ^ N =
              compSeries expSeries (PowerSeries.C ((c * (N : ℤ) : ℤ) : ℚ) * sinSeries) := by
            rw [← compSeries_expSeries_nat_mul hg0 N]
            simp only [g, Int.cast_mul, Int.cast_natCast, map_mul]
            congr 1; ring
          rw [mul_comm, hEN, coeff_cos_mul_exp_sin, egfParam, PowerSeries.coeff_mk]
          simp only [N, aParam, Nat.factorial_succ, Nat.cast_mul]
          have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hfm : ((m.factorial : ℕ) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          field_simp
        have hlhs :
            PowerSeries.coeff m (E ^ N * (compSeries (derivSeries B) G * derivSeries G)) =
              ((N : ℕ) : ℚ) * PowerSeries.coeff N B := by
          have hrew :
              PowerSeries.coeff m (E ^ N * (compSeries (derivSeries B) G * derivSeries G)) =
                ∑ k ∈ Finset.range (m + 1),
                  PowerSeries.coeff k (derivSeries B) *
                    PowerSeries.coeff m (E ^ N * G ^ k * derivSeries G) := by
            rw [show E ^ N * (compSeries (derivSeries B) G * derivSeries G) =
                compSeries (derivSeries B) G * (E ^ N * derivSeries G) from by ring,
              coeff_mul_range]
            calc
              ∑ i ∈ Finset.range (m + 1),
                  PowerSeries.coeff i (compSeries (derivSeries B) G) *
                    PowerSeries.coeff (m - i) (E ^ N * derivSeries G)
                  = ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
                      PowerSeries.coeff k (derivSeries B) * PowerSeries.coeff i (G ^ k) *
                        PowerSeries.coeff (m - i) (E ^ N * derivSeries G) := by
                    refine Finset.sum_congr rfl fun i hi => ?_
                    rw [Finset.mem_range] at hi
                    rw [coeff_compSeries_le hG0 (by omega : i ≤ m), Finset.sum_mul]
              _ = ∑ k ∈ Finset.range (m + 1),
                    PowerSeries.coeff k (derivSeries B) *
                      (∑ i ∈ Finset.range (m + 1),
                        PowerSeries.coeff i (G ^ k) *
                          PowerSeries.coeff (m - i) (E ^ N * derivSeries G)) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun k _ => by
                      simp only [mul_assoc, Finset.mul_sum]
              _ = ∑ k ∈ Finset.range (m + 1),
                    PowerSeries.coeff k (derivSeries B) *
                      PowerSeries.coeff m (E ^ N * G ^ k * derivSeries G) := by
                    refine Finset.sum_congr rfl fun k _ => by
                      rw [← coeff_mul_range, show G ^ k * (E ^ N * derivSeries G) =
                        E ^ N * G ^ k * derivSeries G from by ring]
          rw [hrew, Finset.sum_eq_single m]
          · have hGm : E ^ N * G ^ m = PowerSeries.X ^ m * E := by
              simp only [G, N, mul_pow]
              calc
                E ^ (m + 1) * (PowerSeries.X ^ m * H ^ m)
                    = PowerSeries.X ^ m * E * (E * H) ^ m := by rw [pow_succ, mul_pow]; ring
                _ = PowerSeries.X ^ m * E := by rw [hEH, one_pow, mul_one]
            have hshift : ∀ f : PowerSeries ℚ,
                PowerSeries.coeff m (PowerSeries.X ^ m * f) = PowerSeries.coeff 0 f := by
              intro f
              clear * -
              induction m with
              | zero => simp
              | succ r ihr =>
                  rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, ihr]
            have hG1v : PowerSeries.coeff 1 G = 1 := by
              rw [PowerSeries.coeff_succ_X_mul, coeff_zero_compSeries _ _ hng0,
                coeff_zero_expSeries]
            rw [hGm, mul_assoc, hshift, coeff_mul_range, Finset.sum_range_one, Nat.sub_zero,
              coeff_zero_compSeries _ _ hg0, coeff_zero_expSeries,
              coeff_derivSeries 0 G, hG1v, coeff_derivSeries m B]
            simp [N]
          · intro k hk hkm
            rw [Finset.mem_range] at hk
            set d := m - k
            have hd1 : 1 ≤ d := by omega
            have hmk : m = k + d := by omega
            have hGk : E ^ N * G ^ k = PowerSeries.X ^ k * E ^ (d + 1) := by
              simp only [G, N, mul_pow]
              have hN : m + 1 = k + (d + 1) := by omega
              rw [hN, pow_add]
              calc
                E ^ k * E ^ (d + 1) * (PowerSeries.X ^ k * H ^ k)
                    = PowerSeries.X ^ k * E ^ (d + 1) * (E * H) ^ k := by rw [mul_pow]; ring
                _ = PowerSeries.X ^ k * E ^ (d + 1) := by rw [hEH, one_pow, mul_one]
            have hshift : ∀ (j r : ℕ) (f : PowerSeries ℚ),
                PowerSeries.coeff (j + r) (PowerSeries.X ^ j * f) = PowerSeries.coeff r f := by
              intro j
              induction j with
              | zero => simp
              | succ s ihs =>
                  intro r f
                  rw [pow_succ', mul_assoc, Nat.succ_add, PowerSeries.coeff_succ_X_mul, ihs]
            have hres : PowerSeries.coeff d (E ^ (d + 1) * derivSeries G) = 0 := by
              have hdG : derivSeries G = H + PowerSeries.X * derivSeries H := by
                rw [derivSeries_mul, derivSeries_X, one_mul]
              have hEHd : E * derivSeries H = -(derivSeries E * H) := by
                have h0 := congr_arg derivSeries hEH
                rw [derivSeries_mul, derivSeries_one] at h0
                calc
                  E * derivSeries H
                      = (derivSeries E * H + E * derivSeries H) - derivSeries E * H := by ring
                  _ = -(derivSeries E * H) := by rw [h0]; ring
              have hEd : derivSeries (E ^ d) =
                  PowerSeries.C (d : ℚ) * E ^ (d - 1) * derivSeries E := derivSeries_pow E d
              have hcomb :
                  PowerSeries.C (d : ℚ) * (E ^ (d + 1) * derivSeries G) =
                    PowerSeries.C (d : ℚ) * E ^ d -
                      PowerSeries.X * derivSeries (E ^ d) := by
                rw [hdG, hEd]
                obtain ⟨s, hds⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
                rw [hds, show s + 1 - 1 = s from rfl, show s + 1 + 1 = s + 2 from rfl]
                calc
                  PowerSeries.C ((s + 1 : ℕ) : ℚ) *
                      (E ^ (s + 2) * (H + PowerSeries.X * derivSeries H))
                      = PowerSeries.C ((s + 1 : ℕ) : ℚ) * E ^ (s + 1) * (E * H) +
                        PowerSeries.C ((s + 1 : ℕ) : ℚ) * PowerSeries.X * E ^ (s + 1) *
                          (E * derivSeries H) := by
                        rw [show E ^ (s + 2) = E ^ (s + 1) * E from pow_succ _ _]; ring
                  _ = PowerSeries.C ((s + 1 : ℕ) : ℚ) * E ^ (s + 1) -
                        PowerSeries.X *
                          (PowerSeries.C ((s + 1 : ℕ) : ℚ) * E ^ s * derivSeries E) *
                          (E * H) ^ 2 := by
                        have h1 : PowerSeries.C ((s + 1 : ℕ) : ℚ) * E ^ (s + 1) * (E * H) =
                            PowerSeries.C ((s + 1 : ℕ) : ℚ) * E ^ (s + 1) := by
                          rw [hEH, mul_one]
                        have h2 : PowerSeries.C ((s + 1 : ℕ) : ℚ) * PowerSeries.X *
                              E ^ (s + 1) * (E * derivSeries H) =
                            -(PowerSeries.X *
                              (PowerSeries.C ((s + 1 : ℕ) : ℚ) * E ^ s * derivSeries E) *
                              (E * H) ^ 2) := by
                          have h3 : E * derivSeries H = -(derivSeries E * H) * (E * H) := by
                            rw [hEHd, hEH, mul_one]
                          rw [h3, pow_succ E s]; ring
                        rw [h1, h2]; ring
                  _ = PowerSeries.C ((s + 1 : ℕ) : ℚ) * E ^ (s + 1) -
                        PowerSeries.X *
                          (PowerSeries.C ((s + 1 : ℕ) : ℚ) * E ^ s * derivSeries E) := by
                        rw [hEH, one_pow, mul_one]
              obtain ⟨s, hds⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
              have hds' : d = s + 1 := hds
              have hc := congr_arg (PowerSeries.coeff (s + 1)) (hds' ▸ hcomb)
              rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul,
                PowerSeries.coeff_succ_X_mul, coeff_derivSeries, sub_self] at hc
              have hne : ((s + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
              have hc0 : ((s + 1 : ℕ) : ℚ) *
                  PowerSeries.coeff (s + 1) (E ^ (s + 1 + 1) * derivSeries G) =
                  ((s + 1 : ℕ) : ℚ) * 0 := by rw [mul_zero]; exact hc
              rw [hds']; exact mul_left_cancel₀ hne hc0
            rw [hGk, mul_assoc, hmk, hshift, hres, mul_zero]
          · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
        rw [hlhs, hrhs] at hcN
        have hNne : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        exact mul_left_cancel₀ hNne hcN
  have hfe :
      egfParam c =
        compSeries sinSeries
          (PowerSeries.X * compSeries expSeries (PowerSeries.C (c : ℚ) * egfParam c)) := by
    rwa [← hBA]
  refine ⟨hfe, ?_, ?_⟩
  · intro D hD
    have hall : ∀ N : ℕ, ∀ k ≤ N,
        PowerSeries.coeff k D = PowerSeries.coeff k (egfParam c) := by
      intro N
      induction N with
      | zero =>
          intro k hk
          have hk0 : k = 0 := by omega
          subst hk0
          rw [hD, hfe, coeff_zero_compSeries _ _ (by simp),
            coeff_zero_compSeries _ _ (by simp)]
      | succ n ih =>
          intro k hk
          by_cases hkn : k ≤ n
          · exact ih k hkn
          · have hke : k = n + 1 := by omega
            subst hke
            have harg : ∀ j ≤ n + 1,
                PowerSeries.coeff j
                    (PowerSeries.X *
                      compSeries expSeries (PowerSeries.C (c : ℚ) * D)) =
                  PowerSeries.coeff j
                    (PowerSeries.X *
                      compSeries expSeries (PowerSeries.C (c : ℚ) * egfParam c)) := by
              intro j hj
              cases j with
              | zero => simp
              | succ r =>
                  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
                  have hrn : r ≤ n := by omega
                  refine compSeries_congr_trunc expSeries (fun i hi => ?_) r (le_refl r)
                  simp only [PowerSeries.coeff_C_mul]
                  rw [ih i (by omega)]
            rw [hD, hfe]
            exact compSeries_congr_trunc sinSeries harg (n + 1) (le_refl _)
    ext n
    exact hall n n (le_refl n)
  · rw [← hBA, compSeries_mul _ _ hB0]
    have harc : compSeries arcsinSeries B = U := by
      simp only [B]
      rw [← compSeries_assoc arcsinSeries coeff_zero_sinSeries hU0, compSeries_arcsin_sin,
        compSeries_X hU0]
    have hexp :
        compSeries (compSeries expSeries (PowerSeries.C (-(c : ℚ)) * PowerSeries.X)) B =
          compSeries expSeries (-(PowerSeries.C (c : ℚ) * B)) := by
      have h0 : PowerSeries.coeff 0 (PowerSeries.C (-(c : ℚ)) * PowerSeries.X) = 0 := by simp
      rw [compSeries_assoc _ h0 hB0, compSeries_C_mul, compSeries_X hB0, map_neg, neg_mul]
    have hcB0 : PowerSeries.coeff 0 (PowerSeries.C (c : ℚ) * B) = 0 := by
      rw [PowerSeries.coeff_C_mul, hB0, mul_zero]
    rw [harc, hexp]
    calc
      U * compSeries expSeries (-(PowerSeries.C (c : ℚ) * B))
          = PowerSeries.X *
              (compSeries expSeries (PowerSeries.C (c : ℚ) * B) *
                compSeries expSeries (-(PowerSeries.C (c : ℚ) * B))) := by
            conv_lhs => arg 1; rw [hUeq]
            rw [mul_assoc]
      _ = PowerSeries.X := by rw [compSeries_expSeries_mul_neg hcB0, mul_one]

/-- Specialization to OEIS A334856 (`c = 1`): `A(x) = sin(x * exp(A(x)))` holds, uniquely
characterizes `egf`, and `A(x)` is the compositional inverse of `arcsin(x) * exp(-x)`. -/
theorem egf_functional_eq :
    egf = compSeries sinSeries (PowerSeries.X * compSeries expSeries egf) ∧
      (∀ B : PowerSeries ℚ,
        B = compSeries sinSeries (PowerSeries.X * compSeries expSeries B) → B = egf) ∧
      compSeries (arcsinSeries * compSeries expSeries (-PowerSeries.X)) egf =
        PowerSeries.X := by
  have h := egfParam_functional_eq 1
  simpa [egf] using h

/-- Exact verification of the initial values `a(1)` through `a(10)` of OEIS A334856:
`[1, 2, 8, 48, 376, 3552, 38072, 433664, 4677184, 29762560]`. -/
theorem a_initial_values :
    a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 8 ∧ a 4 = 48 ∧ a 5 = 376 ∧
      a 6 = 3552 ∧ a 7 = 38072 ∧ a 8 = 433664 ∧ a 9 = 4677184 ∧ a 10 = 29762560 := by
  have hval : ∀ n : ℕ, 1 ≤ n →
      a n = ∑ k ∈ Finset.Icc 1 n, sinBell k n * (n : ℤ) ^ (k - 1) := a_eq_sum_sinBell
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [a, aParam, expSinPoly, sinBell, Finset.sum_range_succ, Nat.choose]

/-! ## Section 3. Central-Factorial Representation, Pisano Laws, and Complete Even-Index `v_2` -/

private lemma centralFact_eq_zero_of_gt : ∀ {m k : ℕ}, m < k → centralFact m k = 0
  | 0, _ + 1, _ => rfl
  | m + 1, k + 1, h => by
      simp only [centralFact, centralFact_eq_zero_of_gt (by omega : m < k),
        centralFact_eq_zero_of_gt (by omega : m < k + 1), mul_zero, add_zero]

private lemma centralFact_diag : ∀ m : ℕ, centralFact m m = 1
  | 0 => rfl
  | m + 1 => by
      simp [centralFact, centralFact_diag m, centralFact_eq_zero_of_gt (Nat.lt_succ_self m)]

private lemma centralFact_one : ∀ m : ℕ, 1 ≤ m → centralFact m 1 = 1
  | 1, _ => rfl
  | m + 2, _ => by
      rw [show centralFact (m + 2) 1 = centralFact (m + 1) 0 + 1 ^ 2 * centralFact (m + 1) 1
        from rfl, centralFact_one (m + 1) (by omega)]
      simp [centralFact]

private noncomputable def halfSinPow (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (1 / (((2 * k).factorial : ℕ) : ℚ)) *
    (PowerSeries.C 2 * compSeries sinSeries (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X)) ^
      (2 * k)

private lemma deriv2_halfSinPow (k : ℕ) :
    derivSeries (derivSeries (halfSinPow (k + 1))) =
      halfSinPow k - PowerSeries.C ((((k + 1) ^ 2 : ℕ) : ℚ)) * halfSinPow (k + 1) := by
  set h : PowerSeries ℚ := PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X
  have hh0 : PowerSeries.coeff 0 h = 0 := by simp [h]
  set s : PowerSeries ℚ := compSeries sinSeries h
  set c : PowerSeries ℚ := compSeries cosSeries h
  have hdh : derivSeries h = PowerSeries.C (1 / 2 : ℚ) := by
    rw [derivSeries_C_mul, derivSeries_X, mul_one]
  have hds : derivSeries s = PowerSeries.C (1 / 2 : ℚ) * c := by
    rw [derivSeries_compSeries _ hh0, derivSeries_sinSeries, hdh, mul_comm]
  have hdc : derivSeries c = -(PowerSeries.C (1 / 2 : ℚ) * s) := by
    rw [derivSeries_compSeries _ hh0, derivSeries_cosSeries, compSeries_neg, hdh]; ring
  have hc2 : c ^ 2 = 1 - s ^ 2 := by
    have h1 := congr_arg (fun P => compSeries P h) sin_sq_add_cos_sq
    rw [compSeries_add, compSeries_pow _ hh0, compSeries_pow _ hh0, compSeries_one] at h1
    rw [← h1]; ring
  set t : PowerSeries ℚ := PowerSeries.C 2 * s
  have hdt : derivSeries t = c := by
    rw [derivSeries_C_mul, hds, ← mul_assoc, ← map_mul]; norm_num
  have h1 :
      derivSeries (halfSinPow (k + 1)) =
        PowerSeries.C (1 / (((2 * k + 1).factorial : ℕ) : ℚ)) * (t ^ (2 * k + 1) * c) := by
    simp only [halfSinPow, show 2 * (k + 1) = 2 * k + 2 from by ring]
    rw [derivSeries_C_mul, derivSeries_pow, hdt]
    simp only [t, s, h, show 2 * k + 2 - 1 = 2 * k + 1 from rfl]
    have hfac : (((2 * k + 2).factorial : ℕ) : ℚ) =
        ((2 * k + 2 : ℕ) : ℚ) * (((2 * k + 1).factorial : ℕ) : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_assoc]
    congr 1; congr 1
    rw [hfac]
    have hne1 : ((2 * k + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : (((2 * k + 1).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  rw [h1, derivSeries_C_mul, derivSeries_mul, derivSeries_pow, hdt, hdc]
  simp only [Nat.add_sub_cancel]
  have h4c2 : PowerSeries.C 4 * c ^ 2 = PowerSeries.C 4 - t ^ 2 := by
    rw [hc2]; simp only [t, mul_pow, ← map_pow]; norm_num; ring
  have hts : t * (PowerSeries.C (1 / 2 : ℚ) * s) = PowerSeries.C (1 / 4 : ℚ) * t ^ 2 := by
    simp only [t, sq]
    calc
      PowerSeries.C 2 * s * (PowerSeries.C (1 / 2 : ℚ) * s)
          = PowerSeries.C (2 * (1 / 2 : ℚ)) * (s * s) := by simp only [map_mul]; ring
      _ = PowerSeries.C ((1 / 4 : ℚ) * (2 * 2)) * (s * s) := by norm_num
      _ = PowerSeries.C (1 / 4 : ℚ) * (PowerSeries.C 2 * s * (PowerSeries.C 2 * s)) := by
          simp only [map_mul]; ring
  have hfac1 : (((2 * k + 1).factorial : ℕ) : ℚ) =
      ((2 * k + 1 : ℕ) : ℚ) * (((2 * k).factorial : ℕ) : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfac2 : (((2 * k + 2).factorial : ℕ) : ℚ) =
      ((2 * k + 2 : ℕ) : ℚ) * (((2 * k + 1).factorial : ℕ) : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfk0 : (((2 * k).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfk1 : (((2 * k + 1).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfk2 : ((2 * k + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcA :
      (1 / (((2 * k + 1).factorial : ℕ) : ℚ)) * ((2 * k + 1 : ℕ) : ℚ) =
        1 / (((2 * k).factorial : ℕ) : ℚ) := by
    rw [hfac1]; field_simp
  have hcB :
      (1 / (((2 * k + 1).factorial : ℕ) : ℚ)) * (((2 * k + 1 : ℕ) : ℚ) * (1 / 4 : ℚ) + 1 / 4) =
        (((k + 1) ^ 2 : ℕ) : ℚ) * (1 / (((2 * k + 2).factorial : ℕ) : ℚ)) := by
    rw [hfac2]; field_simp; push_cast; ring
  have hcsq : c * c = 1 - PowerSeries.C (1 / 4 : ℚ) * t ^ 2 := by
    rw [← sq, hc2]
    simp only [t, mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    norm_num
  calc
    PowerSeries.C (1 / (((2 * k + 1).factorial : ℕ) : ℚ)) *
        (PowerSeries.C ((2 * k + 1 : ℕ) : ℚ) * t ^ (2 * k) * c * c +
          t ^ (2 * k + 1) * -(PowerSeries.C (1 / 2 : ℚ) * s))
        = PowerSeries.C (1 / (((2 * k + 1).factorial : ℕ) : ℚ)) *
            (PowerSeries.C ((2 * k + 1 : ℕ) : ℚ) * t ^ (2 * k) * (c * c) -
              t ^ (2 * k) * (t * (PowerSeries.C (1 / 2 : ℚ) * s))) := by
          rw [show t ^ (2 * k + 1) = t ^ (2 * k) * t from pow_succ _ _]; ring
    _ = PowerSeries.C ((1 / (((2 * k + 1).factorial : ℕ) : ℚ)) * ((2 * k + 1 : ℕ) : ℚ)) *
          t ^ (2 * k) -
        PowerSeries.C
          ((1 / (((2 * k + 1).factorial : ℕ) : ℚ)) *
            (((2 * k + 1 : ℕ) : ℚ) * (1 / 4 : ℚ) + 1 / 4)) *
          t ^ (2 * (k + 1)) := by
          rw [hcsq, hts, show 2 * (k + 1) = 2 * k + 2 from by ring, pow_add]
          simp only [map_add, map_mul]
          ring
    _ = halfSinPow k - PowerSeries.C ((((k + 1) ^ 2 : ℕ) : ℚ)) * halfSinPow (k + 1) := by
          rw [hcA, hcB, map_mul, mul_assoc]; rfl

private lemma coeff_even_halfSinPow : ∀ m k : ℕ,
    PowerSeries.coeff (2 * m) (halfSinPow k) =
      (-1 : ℚ) ^ (m - k) * (centralFact m k : ℚ) / (((2 * m).factorial : ℕ) : ℚ)
  | 0, 0 => by simp [halfSinPow, centralFact]
  | 0, k + 1 => by
      simp only [centralFact, Nat.cast_zero, mul_zero, zero_div, halfSinPow,
        PowerSeries.coeff_C_mul]
      have h0 : PowerSeries.coeff 0
          (PowerSeries.C 2 *
            compSeries sinSeries (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X)) = 0 := by
        rw [PowerSeries.coeff_C_mul, coeff_zero_compSeries _ _ (by simp),
          coeff_zero_sinSeries, mul_zero]
      rw [coeff_pow_eq_zero_of_lt h0 (by omega), mul_zero]
  | m + 1, 0 => by simp [halfSinPow, centralFact, PowerSeries.coeff_one]
  | m + 1, k + 1 => by
      have hd := congr_arg (PowerSeries.coeff (2 * m)) (deriv2_halfSinPow k)
      rw [coeff_derivSeries, coeff_derivSeries, map_sub, PowerSeries.coeff_C_mul,
        coeff_even_halfSinPow m k, coeff_even_halfSinPow m (k + 1)] at hd
      have hfac : (((2 * (m + 1)).factorial : ℕ) : ℚ) =
          ((2 * m + 1 : ℕ) : ℚ) * ((2 * m + 2 : ℕ) : ℚ) * (((2 * m).factorial : ℕ) : ℚ) := by
        rw [show 2 * (m + 1) = 2 * m + 2 from by ring, Nat.factorial_succ,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
        ring
      have hne1 : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne2 : ((2 * m + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfm : (((2 * m).factorial : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      by_cases hkm : m < k
      · have h1 : centralFact m k = 0 := centralFact_eq_zero_of_gt hkm
        have h2 : centralFact m (k + 1) = 0 := centralFact_eq_zero_of_gt (by omega)
        have h3 : centralFact (m + 1) (k + 1) = 0 := centralFact_eq_zero_of_gt (by omega)
        simp only [h1, h2, h3, Nat.cast_zero, mul_zero, zero_div, sub_self] at hd ⊢
        have hd' : ((2 * m + 1 : ℕ) : ℚ) *
            (((2 * m + 2 : ℕ) : ℚ) * PowerSeries.coeff (2 * m + 2) (halfSinPow (k + 1))) = 0 :=
          hd
        have hzero : PowerSeries.coeff (2 * m + 2) (halfSinPow (k + 1)) = 0 :=
          mul_left_cancel₀ hne2 (mul_left_cancel₀ hne1 (by simpa only [mul_zero] using hd'))
        simpa only [show 2 * (m + 1) = 2 * m + 2 from by ring] using hzero
      · have hle : k ≤ m := by omega
        have hterm2 :
            (-1 : ℚ) ^ (m - (k + 1)) * (centralFact m (k + 1) : ℚ) =
              -((-1 : ℚ) ^ (m - k) * (centralFact m (k + 1) : ℚ)) := by
          by_cases hkeq : k = m
          · subst hkeq
            simp [centralFact_eq_zero_of_gt (Nat.lt_succ_self k)]
          · have hsub : m - k = m - (k + 1) + 1 := by omega
            rw [hsub, pow_succ]; ring
        have hfm0 : (((2 * m).factorial : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h22 : 2 * m + 2 = 2 * (m + 1) := by ring
        rw [Nat.succ_sub_succ, centralFact, hfac, eq_div_iff
          (mul_ne_zero (mul_ne_zero hne1 hne2) hfm0)]
        rw [show (2 * m + 1 + 1 : ℕ) = 2 * (m + 1) from by ring, hterm2] at hd
        have hmul : PowerSeries.coeff (2 * (m + 1)) (halfSinPow (k + 1)) *
            (((2 * m + 1 : ℕ) : ℚ) * ((2 * m + 2 : ℕ) : ℚ) *
              (((2 * m).factorial : ℕ) : ℚ)) =
            (((2 * m + 1 : ℕ) : ℚ) * (((2 * (m + 1) : ℕ) : ℚ) *
              PowerSeries.coeff (2 * (m + 1)) (halfSinPow (k + 1)))) *
              (((2 * m).factorial : ℕ) : ℚ) := by rw [h22]; ring
        rw [hmul, hd]
        push_cast; field_simp; ring

private lemma coeff_even_sinSeries_pow (m k : ℕ) :
    PowerSeries.coeff (2 * m) (sinSeries ^ (2 * k)) =
      (-1 : ℚ) ^ (m - k) * (2 : ℚ) ^ (2 * m - 2 * k) *
        (((2 * k).factorial : ℕ) : ℚ) * (centralFact m k : ℚ) /
        (((2 * m).factorial : ℕ) : ℚ) := by
  by_cases hkm : m < k
  · rw [centralFact_eq_zero_of_gt hkm, coeff_pow_eq_zero_of_lt coeff_zero_sinSeries (by omega)]
    simp
  · have hle : k ≤ m := by omega
    have hsc :
        PowerSeries.coeff (2 * m) (halfSinPow k) =
          (1 / (((2 * k).factorial : ℕ) : ℚ)) * (2 : ℚ) ^ (2 * k) *
            (1 / 2 : ℚ) ^ (2 * m) * PowerSeries.coeff (2 * m) (sinSeries ^ (2 * k)) := by
      have hscale : ∀ (f : PowerSeries ℚ) (n : ℕ),
          PowerSeries.coeff n (compSeries f (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X)) =
            (1 / 2 : ℚ) ^ n * PowerSeries.coeff n f := by
        intro f n
        rw [compSeries, PowerSeries.coeff_mk, Finset.sum_eq_single n]
        · rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
            if_pos rfl, mul_one, mul_comm]
        · intro j _ hjn
          rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
            if_neg (Ne.symm hjn), mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
      simp only [halfSinPow, mul_pow, ← map_pow, PowerSeries.coeff_C_mul]
      rw [← compSeries_pow sinSeries (by simp), hscale]
      ring
    rw [coeff_even_halfSinPow] at hsc
    have hfk : (((2 * k).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfm : (((2 * m).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2sub : (2 : ℚ) ^ (2 * m) = (2 : ℚ) ^ (2 * m - 2 * k) * (2 : ℚ) ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    have h2k : (2 : ℚ) ^ (2 * k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2m : (2 : ℚ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsc' :
        (-1 : ℚ) ^ (m - k) * (centralFact m k : ℚ) *
            (((2 * k).factorial : ℕ) : ℚ) * (2 : ℚ) ^ (2 * m) =
          (2 : ℚ) ^ (2 * k) * PowerSeries.coeff (2 * m) (sinSeries ^ (2 * k)) *
            (((2 * m).factorial : ℕ) : ℚ) := by
      have h1 : (-1 : ℚ) ^ (m - k) * (centralFact m k : ℚ) /
            (((2 * m).factorial : ℕ) : ℚ) =
          ((2 : ℚ) ^ (2 * k) * PowerSeries.coeff (2 * m) (sinSeries ^ (2 * k))) /
            ((((2 * k).factorial : ℕ) : ℚ) * (2 : ℚ) ^ (2 * m)) := by
        rw [hsc, one_div_pow]; field_simp
      rw [div_eq_div_iff hfm (mul_ne_zero hfk h2m)] at h1
      linarith
    field_simp
    rw [h2sub] at hsc'
    have hcancel :
        (2 : ℚ) ^ (2 * k) *
          (PowerSeries.coeff (2 * m) (sinSeries ^ (2 * k)) * (((2 * m).factorial : ℕ) : ℚ)) =
        (2 : ℚ) ^ (2 * k) *
          ((-1 : ℚ) ^ (m - k) * (2 : ℚ) ^ (2 * m - 2 * k) *
            (((2 * k).factorial : ℕ) : ℚ) * (centralFact m k : ℚ)) := by
      linarith [hsc']
    exact mul_left_cancel₀ h2k hcancel

private lemma coeff_even_sinSeries_odd_pow (m k : ℕ) :
    PowerSeries.coeff (2 * m) (sinSeries ^ (2 * k + 1)) = 0 := by
  have hodd : ∀ j n : ℕ, n % 2 = 0 → PowerSeries.coeff n (sinSeries ^ (2 * j + 1)) = 0 := by
    intro j
    induction j with
    | zero =>
        intro n hn
        rw [pow_one, sinSeries, PowerSeries.coeff_mk, if_neg (by omega)]
    | succ j ih =>
        intro n hn
        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 from by ring, pow_add, coeff_mul_range]
        refine Finset.sum_eq_zero fun i hi => ?_
        by_cases hie : i % 2 = 0
        · rw [ih i hie, zero_mul]
        · have h2 : PowerSeries.coeff (n - i) (sinSeries ^ 2) = 0 := by
            rw [sq, coeff_mul_range]
            refine Finset.sum_eq_zero fun r hr => ?_
            rw [Finset.mem_range] at hi hr
            by_cases hre : r % 2 = 0
            · rw [sinSeries, PowerSeries.coeff_mk, if_neg (by omega), zero_mul]
            · have hnr : (n - i - r) % 2 ≠ 1 := by omega
              conv_lhs => rhs; rw [sinSeries, PowerSeries.coeff_mk, if_neg hnr]
              rw [mul_zero]
          rw [h2, mul_zero]
  exact hodd k (2 * m) (by omega)

/-- Central-factorial representation of `P_{2m}(2w)` for all `m ≥ 1` and `w ∈ ℤ`:
`P_{2m}(2w) = (-1)^{m - 1} * 2^{2m} * ∑_{k = 1}^m (-1)^{k - 1} T(2m, 2k) w^{2k}`. -/
theorem expSinPoly_two_mul (m : ℕ) (hm : 1 ≤ m) (w : ℤ) :
    expSinPoly (2 * m) (2 * w) =
      (-1 : ℤ) ^ (m - 1) * (2 : ℤ) ^ (2 * m) *
        ∑ k ∈ Finset.Icc 1 m, (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * w ^ (2 * k) := by
  have hc := coeff_exp_mul_sin (2 * w) (2 * m)
  rw [compSeries, PowerSeries.coeff_mk] at hc
  have heven :
      ∑ r ∈ Finset.range (2 * m + 1),
          PowerSeries.coeff r expSeries *
            PowerSeries.coeff (2 * m) ((PowerSeries.C ((2 * w : ℤ) : ℚ) * sinSeries) ^ r) =
        ∑ k ∈ Finset.Icc 1 m,
          PowerSeries.coeff (2 * k) expSeries *
            PowerSeries.coeff (2 * m)
              ((PowerSeries.C ((2 * w : ℤ) : ℚ) * sinSeries) ^ (2 * k)) := by
    rw [sum_range_filter_eq (2 * m + 1) (fun r => 1 ≤ r ∧ r % 2 = 0) _ (fun r _ h => by
      by_cases hr0 : r = 0
      · subst hr0; simp [PowerSeries.coeff_one, show 2 * m ≠ 0 from by omega]
      · have hre : r % 2 ≠ 0 := fun he => h ⟨by omega, he⟩
        rw [show r = 2 * (r / 2) + 1 from by omega, mul_pow, ← map_pow,
          PowerSeries.coeff_C_mul, coeff_even_sinSeries_odd_pow, mul_zero, mul_zero])]
    symm
    refine Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_filter, Finset.mem_range]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro r hr; rw [Finset.mem_filter, Finset.mem_range] at hr
      exact ⟨r / 2, Finset.mem_Icc.mpr (by omega), by omega⟩
  rw [heven] at hc
  have hsum :
      ∑ k ∈ Finset.Icc 1 m,
          PowerSeries.coeff (2 * k) expSeries *
            PowerSeries.coeff (2 * m)
              ((PowerSeries.C ((2 * w : ℤ) : ℚ) * sinSeries) ^ (2 * k)) =
        ((-1 : ℚ) ^ (m - 1) * (2 : ℚ) ^ (2 * m) *
          ∑ k ∈ Finset.Icc 1 m,
            (-1 : ℚ) ^ (k - 1) * (centralFact m k : ℚ) * (w : ℚ) ^ (2 * k)) /
          (((2 * m).factorial : ℕ) : ℚ) := by
    rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [expSeries, PowerSeries.coeff_mk, mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
      coeff_even_sinSeries_pow]
    have h2pow : (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (2 * m - 2 * k) = (2 : ℚ) ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    have hsgn : (-1 : ℚ) ^ (m - 1) * (-1 : ℚ) ^ (k - 1) = (-1 : ℚ) ^ (m - k) := by
      have heq : (m - 1) + (k - 1) = (m - k) + 2 * (k - 1) := by omega
      rw [← pow_add, heq, pow_add, pow_mul]; norm_num
    have hfk : (((2 * k).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfm : (((2 * m).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    rw [mul_pow, ← hsgn]
    have hfk0 : (((2 * k).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfm0 : (((2 * m).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    rw [show (2 : ℚ) ^ (2 * m) = (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (2 * m - 2 * k) from h2pow.symm]
    ring
  rw [hsum] at hc
  have hfm : (((2 * m).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq :
      (expSinPoly (2 * m) (2 * w) : ℚ) =
        (-1 : ℚ) ^ (m - 1) * (2 : ℚ) ^ (2 * m) *
          ∑ k ∈ Finset.Icc 1 m,
            (-1 : ℚ) ^ (k - 1) * (centralFact m k : ℚ) * (w : ℚ) ^ (2 * k) :=
    div_left_inj' hfm |>.mp hc.symm
  exact_mod_cast hq

/-- Central-factorial formula for `a_c(2m)` (`c ≠ 0`, `m ≥ 1`):
`a_c(2m) = (-1)^{m - 1} * 2^{2m - 1} * ∑_{k = 1}^m (-1)^{k - 1} T(2m, 2k) (c m)^{2k - 1}`. -/
theorem aParam_two_mul (c : ℤ) (hc : c ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    aParam c (2 * m) =
      (-1 : ℤ) ^ (m - 1) * (2 : ℤ) ^ (2 * m - 1) *
        ∑ k ∈ Finset.Icc 1 m,
          (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * (c * (m : ℤ)) ^ (2 * k - 1) := by
  have hne : c * ((2 * m : ℕ) : ℤ) ≠ 0 := mul_ne_zero hc (by omega)
  refine mul_left_cancel₀ hne ?_
  rw [← expSinPoly_eq_mul_aParam c (2 * m) (by omega),
    show c * ((2 * m : ℕ) : ℤ) = 2 * (c * (m : ℤ)) from by push_cast; ring,
    expSinPoly_two_mul m hm (c * (m : ℤ))]
  have h2 : (2 : ℤ) ^ (2 * m) = 2 * (2 : ℤ) ^ (2 * m - 1) := by
    conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 from by omega, pow_succ']
  rw [h2]
  calc
    (-1 : ℤ) ^ (m - 1) * (2 * (2 : ℤ) ^ (2 * m - 1)) *
        ∑ k ∈ Finset.Icc 1 m,
          (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * (c * (m : ℤ)) ^ (2 * k)
        = (-1 : ℤ) ^ (m - 1) * (2 * (2 : ℤ) ^ (2 * m - 1)) *
            ((c * (m : ℤ)) * ∑ k ∈ Finset.Icc 1 m,
              (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) *
                (c * (m : ℤ)) ^ (2 * k - 1)) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hpw : (c * (m : ℤ)) ^ (2 * k) =
              (c * (m : ℤ)) * (c * (m : ℤ)) ^ (2 * k - 1) := by
            conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 from by omega, pow_succ']
          rw [hpw]; ring
    _ = 2 * (c * (m : ℤ)) *
          ((-1 : ℤ) ^ (m - 1) * (2 : ℤ) ^ (2 * m - 1) *
            ∑ k ∈ Finset.Icc 1 m,
              (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) *
                (c * (m : ℤ)) ^ (2 * k - 1)) := by ring

/-- Central-factorial formula for the even terms `a(2m)` of OEIS A334856 (`m ≥ 1`):
`a(2m) = (-1)^{m - 1} * 2^{2m - 1} * ∑_{k = 1}^m (-1)^{k - 1} T(2m, 2k) m^{2k - 1}`. -/
theorem a_two_mul (m : ℕ) (hm : 1 ≤ m) :
    a (2 * m) =
      (-1 : ℤ) ^ (m - 1) * (2 : ℤ) ^ (2 * m - 1) *
        ∑ k ∈ Finset.Icc 1 m,
          (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * (m : ℤ) ^ (2 * k - 1) := by
  simpa [a] using aParam_two_mul 1 one_ne_zero m hm

private def cfSlice (r m : ℕ) : ℤ :=
  ∑ k ∈ (Finset.Icc 1 m).filter (fun k => k % 4 = r), (centralFact m k : ℤ)

private lemma cfSlice_step (m : ℕ) (hm : 1 ≤ m) :
    cfSlice 0 (m + 1) ≡ cfSlice 3 m [ZMOD 8] ∧
      cfSlice 1 (m + 1) ≡ cfSlice 0 m + cfSlice 1 m [ZMOD 8] ∧
      cfSlice 2 (m + 1) ≡ cfSlice 1 m + 4 * cfSlice 2 m [ZMOD 8] ∧
      cfSlice 3 (m + 1) ≡ cfSlice 2 m + cfSlice 3 m [ZMOD 8] := by
  have hrec : ∀ r : ℕ, r < 4 →
      cfSlice r (m + 1) =
        (if r = 1 then (centralFact m 0 : ℤ) else 0) +
          ∑ j ∈ (Finset.Icc 1 m).filter (fun j => j % 4 = (r + 3) % 4),
            (centralFact m j : ℤ) +
          ∑ k ∈ (Finset.Icc 1 m).filter (fun k => k % 4 = r),
            ((k ^ 2 : ℕ) : ℤ) * (centralFact m k : ℤ) := by
    intro r hr
    simp only [cfSlice]
    have hsplit :
        ∑ k ∈ (Finset.Icc 1 (m + 1)).filter (fun k => k % 4 = r),
            (centralFact (m + 1) k : ℤ) =
          ∑ k ∈ (Finset.Icc 1 (m + 1)).filter (fun k => k % 4 = r),
            (centralFact m (k - 1) : ℤ) +
          ∑ k ∈ (Finset.Icc 1 (m + 1)).filter (fun k => k % 4 = r),
            ((k ^ 2 : ℕ) : ℤ) * (centralFact m k : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [centralFact]
    rw [hsplit]
    have hfirst :
        ∑ k ∈ (Finset.Icc 1 (m + 1)).filter (fun k => k % 4 = r),
            (centralFact m (k - 1) : ℤ) =
          (if r = 1 then (centralFact m 0 : ℤ) else 0) +
            ∑ j ∈ (Finset.Icc 1 m).filter (fun j => j % 4 = (r + 3) % 4),
              (centralFact m j : ℤ) := by
      by_cases hr1 : r = 1
      · subst hr1
        have h1 : (Finset.Icc 1 (m + 1)).filter (fun k => k % 4 = 1) =
            insert 1 ((Finset.Icc 2 (m + 1)).filter (fun k => k % 4 = 1)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [h1, Finset.sum_insert (by simp), if_pos rfl, Nat.sub_self]
        congr 1
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Icc] at hj
          exact ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by omega⟩,
            by omega⟩
        · intro _ _; rfl
      · rw [if_neg hr1, zero_add]
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Icc] at hj
          exact ⟨j + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by omega⟩,
            by omega⟩
        · intro _ _; rfl
    rw [hfirst]
    congr 1
    symm
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
    · intro k hk hkn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk hkn
      have hkm : k = m + 1 := by omega
      rw [hkm, centralFact_eq_zero_of_gt (Nat.lt_succ_self m), Nat.cast_zero, mul_zero]
  have hcm0 : (centralFact m 0 : ℤ) = 0 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0); rfl
  have hsq : ∀ (r c : ℕ), (∀ k : ℕ, k % 4 = r → (8 : ℤ) ∣ ((k ^ 2 : ℕ) : ℤ) - (c : ℤ)) →
      (8 : ℤ) ∣
        (∑ k ∈ (Finset.Icc 1 m).filter (fun k => k % 4 = r),
            ((k ^ 2 : ℕ) : ℤ) * (centralFact m k : ℤ)) -
          (c : ℤ) * cfSlice r m := by
    intro r c hc
    simp only [cfSlice, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k hk => ?_
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (hc k (Finset.mem_filter.mp hk).2) _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd, hrec 0 (by omega)]
    simp only [hcm0, zero_add]
    have hd := hsq 0 0 fun k hk => by
      have h0 : k = 4 * (k / 4) := by omega
      refine ⟨2 * ((k / 4 : ℕ) : ℤ) ^ 2, ?_⟩
      conv_lhs => rw [h0]
      push_cast; ring
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hd
    obtain ⟨u, hu⟩ := hd
    have hsum0 : ∑ k ∈ (Finset.Icc 1 m).filter (fun k => k % 4 = 0),
        ((k ^ 2 : ℕ) : ℤ) * (centralFact m k : ℤ) = 8 * u := by
      simpa using hu
    rw [if_neg (by omega : (0 : ℕ) ≠ 1), zero_add, hsum0]
    exact ⟨-u, by simp only [cfSlice]; ring⟩
  · rw [Int.modEq_iff_dvd, hrec 1 (by omega)]
    have hd := hsq 1 1 fun k hk => by
      have h1 : k = 4 * (k / 4) + 1 := by omega
      refine ⟨2 * ((k / 4 : ℕ) : ℤ) ^ 2 + ((k / 4 : ℕ) : ℤ), ?_⟩
      conv_lhs => rw [h1]
      push_cast; ring
    simp only [Nat.cast_one, one_mul] at hd
    obtain ⟨u, hu⟩ := hd
    simp only [hcm0, if_true, zero_add]
    exact ⟨-u, by simp only [cfSlice] at hu ⊢; linarith⟩
  · rw [Int.modEq_iff_dvd, hrec 2 (by omega)]
    have hd := hsq 2 4 fun k hk => by
      have h2 : k = 4 * (k / 4) + 2 := by omega
      refine ⟨2 * ((k / 4 : ℕ) : ℤ) ^ 2 + 2 * ((k / 4 : ℕ) : ℤ), ?_⟩
      conv_lhs => rw [h2]
      push_cast; ring
    obtain ⟨u, hu⟩ := hd
    simp only [Nat.cast_ofNat] at hu
    rw [if_neg (by omega : (2 : ℕ) ≠ 1), show (2 + 3) % 4 = 1 from rfl, zero_add]
    exact ⟨-u, by simp only [cfSlice] at hu ⊢; linarith⟩
  · rw [Int.modEq_iff_dvd, hrec 3 (by omega)]
    have hd := hsq 3 1 fun k hk => by
      have h3 : k = 4 * (k / 4) + 3 := by omega
      refine ⟨2 * ((k / 4 : ℕ) : ℤ) ^ 2 + 3 * ((k / 4 : ℕ) : ℤ) + 1, ?_⟩
      conv_lhs => rw [h3]
      push_cast; ring
    simp only [Nat.cast_one, one_mul] at hd
    obtain ⟨u, hu⟩ := hd
    rw [if_neg (by omega : (3 : ℕ) ≠ 1), show (3 + 3) % 4 = 2 from rfl, zero_add]
    exact ⟨-u, by simp only [cfSlice] at hu ⊢; linarith⟩

private lemma altCentralSum_eq_cfSlice (m : ℕ) :
    altCentralSum m = (cfSlice 1 m + cfSlice 3 m) - (cfSlice 0 m + cfSlice 2 m) := by
  simp only [altCentralSum, cfSlice]
  have hpart : ∀ k ∈ Finset.Icc 1 m,
      (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) =
        (if k % 4 = 1 then (centralFact m k : ℤ) else 0) +
          (if k % 4 = 3 then (centralFact m k : ℤ) else 0) -
          ((if k % 4 = 0 then (centralFact m k : ℤ) else 0) +
            (if k % 4 = 2 then (centralFact m k : ℤ) else 0)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 from by omega) with
      h | h | h | h
    · have ho : Odd (k - 1) := ⟨(k - 1) / 2, by omega⟩
      simp [h, ho.neg_one_pow]
    · have he : Even (k - 1) := ⟨(k - 1) / 2, by omega⟩
      simp [h, he.neg_one_pow]
    · have ho : Odd (k - 1) := ⟨(k - 1) / 2, by omega⟩
      simp [h, ho.neg_one_pow]
    · have he : Even (k - 1) := ⟨(k - 1) / 2, by omega⟩
      simp [h, he.neg_one_pow]
  rw [Finset.sum_congr rfl hpart]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_filter]

/-- Modulo-4 Fibonacci law for the alternating central-factorial row sum:
`∑_{k = 1}^m (-1)^{k - 1} T(2m, 2k) ≡ F_m - F_{m - 1} (mod 4)` for all `m ≥ 1`. -/
theorem altCentralSum_mod_four_fib (m : ℕ) (hm : 1 ≤ m) :
    altCentralSum m ≡ (Nat.fib m : ℤ) - (Nat.fib (m - 1) : ℤ) [ZMOD 4] := by
  have hpair : ∀ n : ℕ, 1 ≤ n →
      cfSlice 1 n + cfSlice 3 n ≡ (Nat.fib n : ℤ) [ZMOD 4] ∧
        cfSlice 0 n + cfSlice 2 n ≡ (Nat.fib (n - 1) : ℤ) [ZMOD 4] := by
    intro n hn
    induction n with
    | zero => omega
    | succ r ihr =>
        cases r with
        | zero =>
            have h0 : cfSlice 0 1 = 0 := by
              simp [cfSlice, Finset.Icc_self, Finset.filter_singleton]
            have h1 : cfSlice 1 1 = 1 := by
              simp [cfSlice, Finset.Icc_self, Finset.filter_singleton, centralFact]
            have h2 : cfSlice 2 1 = 0 := by
              simp [cfSlice, Finset.Icc_self, Finset.filter_singleton]
            have h3 : cfSlice 3 1 = 0 := by
              simp [cfSlice, Finset.Icc_self, Finset.filter_singleton]
            simp [h0, h1, h2, h3, Int.ModEq]
        | succ t =>
            obtain ⟨ho, he⟩ := ihr (by omega)
            obtain ⟨s0, s1, s2, s3⟩ := cfSlice_step (t + 1) (by omega)
            have m4 : ∀ {x y : ℤ}, x ≡ y [ZMOD 8] → x ≡ y [ZMOD 4] :=
              fun h => h.of_dvd (by norm_num)
            refine ⟨?_, ?_⟩
            · have hfib : Nat.fib (t + 2) = Nat.fib (t + 1) + Nat.fib t := by
                rw [Nat.fib_add_two, add_comm]
              rw [hfib, Nat.cast_add]
              calc
                cfSlice 1 (t + 2) + cfSlice 3 (t + 2)
                    ≡ (cfSlice 0 (t + 1) + cfSlice 1 (t + 1)) +
                        (cfSlice 2 (t + 1) + cfSlice 3 (t + 1)) [ZMOD 4] :=
                      (m4 s1).add (m4 s3)
                _ = (cfSlice 1 (t + 1) + cfSlice 3 (t + 1)) +
                      (cfSlice 0 (t + 1) + cfSlice 2 (t + 1)) := by ring
                _ ≡ (Nat.fib (t + 1) : ℤ) + (Nat.fib t : ℤ) [ZMOD 4] := ho.add he
            · simp only [Nat.add_sub_cancel]
              have h4z : 4 * cfSlice 2 (t + 1) ≡ 0 [ZMOD 4] := by
                rw [Int.modEq_zero_iff_dvd]; exact dvd_mul_right 4 _
              calc
                cfSlice 0 (t + 2) + cfSlice 2 (t + 2)
                    ≡ cfSlice 3 (t + 1) +
                        (cfSlice 1 (t + 1) + 4 * cfSlice 2 (t + 1)) [ZMOD 4] :=
                      (m4 s0).add (m4 s2)
                _ ≡ cfSlice 3 (t + 1) + (cfSlice 1 (t + 1) + 0) [ZMOD 4] :=
                      Int.ModEq.rfl.add (Int.ModEq.rfl.add h4z)
                _ = cfSlice 1 (t + 1) + cfSlice 3 (t + 1) := by ring
                _ ≡ (Nat.fib (t + 1) : ℤ) [ZMOD 4] := ho
  rw [altCentralSum_eq_cfSlice]
  exact (hpair m hm).1.sub (hpair m hm).2

/-- Exact period-6 modulo-8 law for `altCentralSum m` (`m ≥ 1`): for `m mod 6 = 1, 2, 3, 4, 5, 0`,
`∑_{k = 1}^m (-1)^{k - 1} T(2m, 2k) ≡ 1, 0, 5, 1, 2, 7 (mod 8)` respectively. -/
theorem altCentralSum_mod_eight (m : ℕ) (hm : 1 ≤ m) :
    altCentralSum m ≡
      (if m % 6 = 1 then 1
       else if m % 6 = 2 then 0
       else if m % 6 = 3 then 5
       else if m % 6 = 4 then 1
       else if m % 6 = 5 then 2
       else 7) [ZMOD 8] := by
  let vE : ℕ → ℤ := fun r =>
    if r = 0 then 1 else if r = 1 then 0 else if r = 2 then 1
    else if r = 3 then 5 else if r = 4 then 6 else 3
  let vO : ℕ → ℤ := fun r =>
    if r = 0 then 0 else if r = 1 then 1 else if r = 2 then 1
    else if r = 3 then 2 else if r = 4 then 7 else 5
  let p0 : ℕ → ℤ := fun r =>
    if r = 0 then 1 else if r = 1 then 0 else if r = 2 then 0
    else if r = 3 then 0 else if r = 4 then 1 else 0
  let p1 : ℕ → ℤ := fun r =>
    if r = 0 then 0 else if r = 1 then 1 else if r = 2 then 1
    else if r = 3 then 1 else if r = 4 then 1 else 0
  let p2 : ℕ → ℤ := fun r =>
    if r = 0 then 0 else if r = 1 then 0 else if r = 2 then 1
    else if r = 3 then 1 else if r = 4 then 1 else 1
  have hstate : ∀ n : ℕ, 1 ≤ n →
      (cfSlice 0 n + cfSlice 2 n) % 8 = vE (n % 6) ∧
        (cfSlice 1 n + cfSlice 3 n) % 8 = vO (n % 6) ∧
        cfSlice 0 n % 2 = p0 (n % 6) ∧
        cfSlice 1 n % 2 = p1 (n % 6) ∧
        cfSlice 2 n % 2 = p2 (n % 6) := by
    intro n hn
    induction n with
    | zero => omega
    | succ r ihr =>
        cases r with
        | zero =>
            have h0 : cfSlice 0 1 = 0 := by
              simp [cfSlice, Finset.Icc_self, Finset.filter_singleton]
            have h1 : cfSlice 1 1 = 1 := by
              simp [cfSlice, Finset.Icc_self, Finset.filter_singleton, centralFact]
            have h2 : cfSlice 2 1 = 0 := by
              simp [cfSlice, Finset.Icc_self, Finset.filter_singleton]
            have h3 : cfSlice 3 1 = 0 := by
              simp [cfSlice, Finset.Icc_self, Finset.filter_singleton]
            simp [h0, h1, h2, h3, vE, vO, p0, p1, p2]
        | succ t =>
            obtain ⟨aE, aO, b0, b1, b2⟩ := ihr (Nat.succ_pos t)
            obtain ⟨s0, s1, s2, s3⟩ := cfSlice_step (t + 1) (Nat.succ_pos t)
            have hE1 : (cfSlice 0 (t + 2) + cfSlice 2 (t + 2)) % 8 =
                ((cfSlice 1 (t + 1) + cfSlice 3 (t + 1)) % 8 +
                  4 * (cfSlice 2 (t + 1) % 2)) % 8 := by
              have hadd : (cfSlice 0 (t + 2) + cfSlice 2 (t + 2)) % 8 =
                  (cfSlice 1 (t + 1) + cfSlice 3 (t + 1) + 4 * cfSlice 2 (t + 1)) % 8 := by
                have h := s0.add s2
                rw [show cfSlice 3 (t + 1) + (cfSlice 1 (t + 1) + 4 * cfSlice 2 (t + 1)) =
                  cfSlice 1 (t + 1) + cfSlice 3 (t + 1) + 4 * cfSlice 2 (t + 1) from by ring] at h
                exact h
              have h4 : 4 * cfSlice 2 (t + 1) % 8 = 4 * (cfSlice 2 (t + 1) % 2) % 8 := by
                generalize cfSlice 2 (t + 1) = x; clear * -; omega
              rw [hadd, Int.add_emod, h4, ← Int.add_emod]
              rw [Int.add_emod ((cfSlice 1 (t + 1) + cfSlice 3 (t + 1)) % 8), Int.emod_emod,
                ← Int.add_emod]
            have hO1 : (cfSlice 1 (t + 2) + cfSlice 3 (t + 2)) % 8 =
                ((cfSlice 0 (t + 1) + cfSlice 2 (t + 1)) % 8 +
                  (cfSlice 1 (t + 1) + cfSlice 3 (t + 1)) % 8) % 8 := by
              have h := s1.add s3
              rw [show cfSlice 0 (t + 1) + cfSlice 1 (t + 1) +
                    (cfSlice 2 (t + 1) + cfSlice 3 (t + 1)) =
                  (cfSlice 0 (t + 1) + cfSlice 2 (t + 1)) +
                    (cfSlice 1 (t + 1) + cfSlice 3 (t + 1)) from by ring] at h
              rw [Int.ModEq] at h
              rw [h, Int.add_emod]
            have hb01 : cfSlice 0 (t + 2) % 2 =
                ((cfSlice 1 (t + 1) + cfSlice 3 (t + 1)) % 8 -
                  cfSlice 1 (t + 1) % 2) % 2 := by
              have h02 : cfSlice 0 (t + 2) % 2 = cfSlice 3 (t + 1) % 2 :=
                s0.of_dvd (by norm_num)
              have hsum : cfSlice 3 (t + 1) % 2 =
                  ((cfSlice 1 (t + 1) + cfSlice 3 (t + 1)) % 8 -
                    cfSlice 1 (t + 1) % 2) % 2 := by
                have h82 : (cfSlice 1 (t + 1) + cfSlice 3 (t + 1)) % 8 % 2 =
                    (cfSlice 1 (t + 1) + cfSlice 3 (t + 1)) % 2 :=
                  Int.emod_emod_of_dvd _ (by norm_num)
                rw [Int.sub_emod, h82, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_left]
              exact h02.trans hsum
            have hb11 : cfSlice 1 (t + 2) % 2 =
                (cfSlice 0 (t + 1) % 2 + cfSlice 1 (t + 1) % 2) % 2 := by
              have h12 : cfSlice 1 (t + 2) % 2 =
                  (cfSlice 0 (t + 1) + cfSlice 1 (t + 1)) % 2 := s1.of_dvd (by norm_num)
              rw [h12, Int.add_emod]
            have hb21 : cfSlice 2 (t + 2) % 2 = cfSlice 1 (t + 1) % 2 := by
              have h22 : cfSlice 2 (t + 2) % 2 =
                  (cfSlice 1 (t + 1) + 4 * cfSlice 2 (t + 1)) % 2 := s2.of_dvd (by norm_num)
              rw [h22, show cfSlice 1 (t + 1) + 4 * cfSlice 2 (t + 1) =
                cfSlice 1 (t + 1) + 2 * (2 * cfSlice 2 (t + 1)) from by ring,
                Int.add_mul_emod_self_left]
            rw [hE1, hO1, hb01, hb11, hb21, aE, aO, b0, b1, b2]
            have hnext : (t + 2) % 6 = ((t + 1) % 6 + 1) % 6 := by clear * -; omega
            have hcases : (t + 1) % 6 = 0 ∨ (t + 1) % 6 = 1 ∨ (t + 1) % 6 = 2 ∨
                (t + 1) % 6 = 3 ∨ (t + 1) % 6 = 4 ∨ (t + 1) % 6 = 5 := by clear * -; omega
            rw [hnext]
            rcases hcases with h | h | h | h | h | h
            all_goals rw [h]; norm_num [vE, vO, p0, p1, p2]
  obtain ⟨aE, aO, _, _, _⟩ := hstate m hm
  have hmcases : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨
      m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by clear * -; omega
  rw [Int.ModEq, altCentralSum_eq_cfSlice, Int.sub_emod, aO, aE]
  rcases hmcases with h | h | h | h | h | h
  all_goals rw [h]; norm_num [vE, vO]

private lemma padicValInt_dvd_iff_le' {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : z ≠ 0) {k : ℕ} :
    (p : ℤ) ^ k ∣ z ↔ k ≤ padicValInt p z := by
  rw [padicValInt_dvd_iff]; exact ⟨fun h => h.resolve_left hz, Or.inr⟩

private lemma not_prime_dvd_factorial {p : ℕ} (hp : p.Prime) :
    ∀ {k : ℕ}, k < p → ¬p ∣ k.factorial
  | 0, _, h => hp.not_dvd_one h
  | k + 1, hk, h => by
      rw [Nat.factorial_succ] at h
      rcases hp.dvd_mul.mp h with h1 | h2
      · exact absurd (Nat.le_of_dvd (Nat.succ_pos k) h1) (by omega)
      · exact not_prime_dvd_factorial hp (by omega) h2

private lemma prime_dvd_choose {p i : ℕ} (hp : p.Prime) (hi1 : i ≠ 0) (hi2 : i < p) :
    p ∣ Nat.choose p i := by
  have hch := Nat.choose_mul_factorial_mul_factorial (le_of_lt hi2)
  have hpd : p ∣ Nat.choose p i * i.factorial * (p - i).factorial :=
    hch.symm ▸ Nat.dvd_factorial hp.pos (le_refl p)
  have hni : ¬p ∣ i.factorial := not_prime_dvd_factorial hp hi2
  have hnpj : ¬p ∣ (p - i).factorial := not_prime_dvd_factorial hp (by omega)
  exact (hp.dvd_mul.mp ((hp.dvd_mul.mp hpd).resolve_right hnpj)).resolve_right hni

private lemma padicValInt_prime_pow {p : ℕ} [Fact p.Prime] (k : ℕ) :
    padicValInt p ((p : ℤ) ^ k) = k := by
  rw [← Nat.cast_pow, padicValInt.of_nat, padicValNat.prime_pow]

private lemma prime_dvd_of_dvd_mul_left {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (hpa : ¬(p : ℤ) ∣ a) (h : (p : ℤ) ∣ a * b) : (p : ℤ) ∣ b :=
  ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h).resolve_left hpa

private lemma prime_pow_dvd_of_dvd_mul_left {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (hpa : ¬(p : ℤ) ∣ a) : ∀ k : ℕ, (p : ℤ) ^ k ∣ a * b → (p : ℤ) ^ k ∣ b
  | 0, _ => by simp
  | k + 1, h => by
      have hk : (p : ℤ) ^ k ∣ b :=
        prime_pow_dvd_of_dvd_mul_left hp hpa k
          (dvd_trans ⟨(p : ℤ), by rw [pow_succ]⟩ h)
      obtain ⟨c, rfl⟩ := hk
      obtain ⟨d, hd⟩ := h
      have hpk0 : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k (Int.natCast_ne_zero.mpr hp.ne_zero)
      have hpc : (p : ℤ) ∣ a * c :=
        ⟨d, mul_left_cancel₀ hpk0 (by
          calc (p : ℤ) ^ k * (a * c) = a * ((p : ℤ) ^ k * c) := by ring
            _ = (p : ℤ) ^ (k + 1) * d := hd
            _ = (p : ℤ) ^ k * ((p : ℤ) * d) := by rw [pow_succ]; ring)⟩
      obtain ⟨u, rfl⟩ := prime_dvd_of_dvd_mul_left hp hpa hpc
      exact ⟨u, by rw [pow_succ]; ring⟩

private lemma padicValInt_two_mul_pow_of_odd (e : ℕ) {u : ℤ} (hu : ¬(2 : ℤ) ∣ u) :
    (2 : ℤ) ^ e * u ≠ 0 ∧ padicValInt 2 ((2 : ℤ) ^ e * u) = e := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero 2)
  have hp0 : (2 : ℤ) ^ e ≠ 0 := pow_ne_zero e (by norm_num)
  refine ⟨mul_ne_zero hp0 hu0, ?_⟩
  rw [padicValInt.mul hp0 hu0,
    show padicValInt 2 ((2 : ℤ) ^ e) = e from padicValInt_prime_pow (p := 2) e,
    padicValInt.eq_zero_of_not_dvd hu, add_zero]

private lemma cfWeightedSum_even (m : ℕ) (hm : 1 ≤ m) {w : ℤ} (hw : w ≠ 0)
    (hwe : (2 : ℤ) ∣ w) :
    let S := ∑ k ∈ Finset.Icc 1 m,
      (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * w ^ (2 * k - 1)
    S ≠ 0 ∧ padicValInt 2 S = padicValInt 2 w ∧ S / w ≡ 1 [ZMOD w ^ 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  set R : ℤ := ∑ k ∈ Finset.Icc 2 m,
    (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * w ^ (2 * k - 4)
  have hS :
      ∑ k ∈ Finset.Icc 1 m,
          (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * w ^ (2 * k - 1) =
        w * (1 + w ^ 2 * R) := by
    rw [h1, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, pow_zero, centralFact_one m hm, Nat.cast_one, one_mul]
    rw [pow_one, mul_add, mul_one]
    congr 1
    rw [← mul_assoc, ← pow_succ', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpw : w ^ (2 * k - 1) = w ^ 3 * w ^ (2 * k - 4) := by
      rw [← pow_add]; congr 1; omega
    rw [hpw]; ring
  have hodd : ¬(2 : ℤ) ∣ 1 + w ^ 2 * R := by
    intro hd
    obtain ⟨t, rfl⟩ := hwe
    have h2 : (2 : ℤ) ∣ 1 := by
      have hsub : (1 : ℤ) = (1 + (2 * t) ^ 2 * R) - 2 * (2 * t ^ 2 * R) := by ring
      rw [hsub]
      exact dvd_sub hd (dvd_mul_right 2 _)
    omega
  have hu0 : 1 + w ^ 2 * R ≠ 0 := fun h => hodd (h ▸ dvd_zero 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [hS]; exact mul_ne_zero hw hu0
  · rw [hS, padicValInt.mul hw hu0, padicValInt.eq_zero_of_not_dvd hodd, add_zero]
  · rw [hS, Int.mul_ediv_cancel_left _ hw, Int.modEq_iff_dvd]
    exact ⟨-R, by ring⟩

private lemma cfWeightedSum_odd_mod_eight (m : ℕ) {w : ℤ} (hwo : ¬(2 : ℤ) ∣ w) :
    w * (∑ k ∈ Finset.Icc 1 m,
        (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * w ^ (2 * k - 1)) ≡
      altCentralSum m [ZMOD 8] := by
  have hw2 : w ^ 2 ≡ 1 [ZMOD 8] := by
    have h1 : w % 2 = 1 := by omega
    set q := w / 2
    have hwq : w = 2 * q + 1 := by omega
    rw [hwq, Int.modEq_iff_dvd]
    rcases Int.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht]; exact ⟨-(2 * t ^ 2 + t), by ring⟩
    · rw [ht]; exact ⟨-(2 * t ^ 2 + 3 * t + 1), by ring⟩
  rw [Finset.mul_sum, altCentralSum, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hpw : w * ((-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * w ^ (2 * k - 1)) =
      (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * (w ^ 2) ^ k := by
    have he : w * w ^ (2 * k - 1) = (w ^ 2) ^ k := by
      rw [← pow_succ', ← pow_mul]; congr 1; omega
    calc
      w * ((-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * w ^ (2 * k - 1))
          = (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * (w * w ^ (2 * k - 1)) := by ring
      _ = (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * (w ^ 2) ^ k := by rw [he]
  rw [hpw]
  have hwk : (8 : ℤ) ∣ 1 - (w ^ 2) ^ k := by
    rw [← Int.modEq_iff_dvd]
    simpa using hw2.pow k
  have hsub :
      (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) -
          (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * (w ^ 2) ^ k =
        (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * (1 - (w ^ 2) ^ k) := by ring
  rw [hsub]
  exact dvd_mul_of_dvd_right hwk _

/-- Complete two-parameter even-index 2-adic valuation theorem: for every nonzero `c ∈ ℤ` and
every `m ≥ 1`, `a_c(2m) ≠ 0` and `v_2(a_c(2m))` equals `2m - 1 + v_2(c m)` when `c m` is even,
`2m` when `c m` is odd and `m ≡ 5 (mod 6)`, and `2m - 1` otherwise. -/
theorem padicValInt_two_aParam_even (c : ℤ) (hc : c ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    aParam c (2 * m) ≠ 0 ∧
      padicValInt 2 (aParam c (2 * m)) =
        if (2 : ℤ) ∣ c * (m : ℤ) then 2 * m - 1 + padicValInt 2 (c * (m : ℤ))
        else if m % 6 = 5 then 2 * m
        else 2 * m - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [aParam_two_mul c hc m hm]
  set w : ℤ := c * (m : ℤ)
  set S : ℤ := ∑ k ∈ Finset.Icc 1 m,
    (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * w ^ (2 * k - 1)
  have hw0 : w ≠ 0 := mul_ne_zero hc (by omega)
  have hsgn_ne : (-1 : ℤ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsgn_val : padicValInt 2 ((-1 : ℤ) ^ (m - 1)) = 0 :=
    padicValInt.eq_zero_of_not_dvd fun h => by
      rcases neg_one_pow_eq_or ℤ (m - 1) with h1 | h1 <;> rw [h1] at h <;> omega
  have h2ne : (2 : ℤ) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2val : padicValInt 2 ((2 : ℤ) ^ (2 * m - 1)) = 2 * m - 1 :=
    padicValInt_prime_pow (p := 2) (2 * m - 1)
  by_cases hwe : (2 : ℤ) ∣ w
  · obtain ⟨hS0, hSv, _⟩ := cfWeightedSum_even m hm hw0 hwe
    rw [if_pos hwe]
    refine ⟨mul_ne_zero (mul_ne_zero hsgn_ne h2ne) hS0, ?_⟩
    rw [padicValInt.mul (mul_ne_zero hsgn_ne h2ne) hS0,
      padicValInt.mul hsgn_ne h2ne, hsgn_val, zero_add, h2val, hSv]
  · rw [if_neg hwe]
    have hmo : m % 2 = 1 := by
      by_cases h : m % 2 = 1
      · exact h
      · exfalso; apply hwe
        have hme : (2 : ℤ) ∣ (m : ℤ) := ⟨((m / 2 : ℕ) : ℤ), by omega⟩
        exact dvd_mul_of_dvd_right hme c
    have hmod8 := (cfWeightedSum_odd_mod_eight m hwe).trans (altCentralSum_mod_eight m hm)
    rw [Int.ModEq] at hmod8
    by_cases hm5 : m % 6 = 5
    · rw [if_pos hm5]
      have hwS : (w * S) % 8 = 2 := by simpa [hm5] using hmod8
      have hS2 : (2 : ℤ) ∣ S := by
        by_cases h : (2 : ℤ) ∣ S
        · exact h
        · have : (w * S) % 2 = 1 := by
            have hw1 : w % 2 = 1 := by omega
            have hS1 : S % 2 = 1 := by omega
            rw [Int.mul_emod, hw1, hS1]; norm_num
          omega
      obtain ⟨u, hSu⟩ := hS2
      have huo : ¬(2 : ℤ) ∣ u := by
        intro ⟨t, htu⟩
        rw [hSu, htu, show w * (2 * (2 * t)) = 4 * (w * t) from by ring] at hwS
        omega
      have hu0 : u ≠ 0 := fun h => huo (h ▸ dvd_zero 2)
      have hS0 : S ≠ 0 := by rw [hSu]; exact mul_ne_zero (by norm_num) hu0
      refine ⟨mul_ne_zero (mul_ne_zero hsgn_ne h2ne) hS0, ?_⟩
      rw [padicValInt.mul (mul_ne_zero hsgn_ne h2ne) hS0,
        padicValInt.mul hsgn_ne h2ne, hsgn_val, zero_add, h2val, hSu,
        padicValInt.mul (by norm_num) hu0,
        show padicValInt 2 (2 : ℤ) = 1 from by simpa using padicValInt_prime_pow (p := 2) 1,
        padicValInt.eq_zero_of_not_dvd huo]
      omega
    · rw [if_neg hm5]
      have hm13 : m % 6 = 1 ∨ m % 6 = 3 := by omega
      have hwS_odd : (w * S) % 2 = 1 := by
        rcases hm13 with h1 | h3
        · have : (w * S) % 8 = 1 := by simpa [h1] using hmod8
          omega
        · have : (w * S) % 8 = 5 := by simpa [h3] using hmod8
          omega
      have hSo : ¬(2 : ℤ) ∣ S := by
        intro ⟨t, hSt⟩
        rw [hSt, show w * (2 * t) = 2 * (w * t) from by ring] at hwS_odd
        omega
      have hS0 : S ≠ 0 := fun h => hSo (h ▸ dvd_zero 2)
      refine ⟨mul_ne_zero (mul_ne_zero hsgn_ne h2ne) hS0, ?_⟩
      rw [padicValInt.mul (mul_ne_zero hsgn_ne h2ne) hS0,
        padicValInt.mul hsgn_ne h2ne, hsgn_val, zero_add, h2val,
        padicValInt.eq_zero_of_not_dvd hSo, add_zero]

/-- Resolution of Peter Bala's first conjecture (Sep. 6, 2026):
`v_2(a(8n + 4)) = 8n + 4` for every `n ≥ 0`. -/
theorem padicValInt_two_a_eight_mul_add_four (n : ℕ) :
    a (8 * n + 4) ≠ 0 ∧ padicValInt 2 (a (8 * n + 4)) = 8 * n + 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := padicValInt_two_aParam_even 1 one_ne_zero (4 * n + 2) (by omega)
  rw [show 2 * (4 * n + 2) = 8 * n + 4 from by ring] at h
  simp only [a, one_mul] at h ⊢
  have hd : (2 : ℤ) ∣ ((4 * n + 2 : ℕ) : ℤ) := ⟨2 * (n : ℤ) + 1, by push_cast; ring⟩
  have hv : padicValInt 2 ((4 * n + 2 : ℕ) : ℤ) = 1 := by
    have heq : ((4 * n + 2 : ℕ) : ℤ) = 2 * (2 * (n : ℤ) + 1) := by push_cast; ring
    have ho : ¬(2 : ℤ) ∣ 2 * (n : ℤ) + 1 := by omega
    have hv2 : padicValInt 2 (2 : ℤ) = 1 := by
      simpa using padicValInt_prime_pow (p := 2) 1
    rw [heq, padicValInt.mul (by norm_num) (by omega), hv2,
      padicValInt.eq_zero_of_not_dvd ho, add_zero]
  rw [if_pos hd, hv] at h
  exact ⟨h.1, by omega⟩

/-- Resolution of Peter Bala's second conjecture (Sep. 6, 2026), including `n = 0`:
`v_2(a(8n + 2)) = 8n + p(n)` for every `n ≥ 0`, where `p(n) = 2` if `n ≡ 1 (mod 3)` and
`p(n) = 1` otherwise (`{p(n)}_{n ≥ 1} = [2, 1, 1, 2, 1, 1, ...]`). -/
theorem padicValInt_two_a_eight_mul_add_two (n : ℕ) :
    a (8 * n + 2) ≠ 0 ∧ padicValInt 2 (a (8 * n + 2)) = 8 * n + pSeq n := by
  have h := padicValInt_two_aParam_even 1 one_ne_zero (4 * n + 1) (by omega)
  rw [show 2 * (4 * n + 1) = 8 * n + 2 from by ring] at h
  simp only [a, one_mul, pSeq] at h ⊢
  have hnd : ¬(2 : ℤ) ∣ ((4 * n + 1 : ℕ) : ℤ) := by omega
  rw [if_neg hnd] at h
  refine ⟨h.1, ?_⟩
  by_cases hn : n % 3 = 1
  · have h5 : (4 * n + 1) % 6 = 5 := by omega
    rw [if_pos h5] at h; rw [if_pos hn]; omega
  · have h5 : (4 * n + 1) % 6 ≠ 5 := by omega
    rw [if_neg h5] at h; rw [if_neg hn]; omega

/-- Resolution of Peter Bala's third conjecture (Sep. 6, 2026), including `n = 0`:
`v_2(a(8n + 6)) = 8n + q(n)` for every `n ≥ 0`, where `q(n) = 6` if `n ≡ 2 (mod 3)` and
`q(n) = 5` otherwise (`{q(n)}_{n ≥ 1} = [5, 6, 5, 5, 6, 5, ...]`). -/
theorem padicValInt_two_a_eight_mul_add_six (n : ℕ) :
    a (8 * n + 6) ≠ 0 ∧ padicValInt 2 (a (8 * n + 6)) = 8 * n + qSeq n := by
  have h := padicValInt_two_aParam_even 1 one_ne_zero (4 * n + 3) (by omega)
  rw [show 2 * (4 * n + 3) = 8 * n + 6 from by ring] at h
  simp only [a, one_mul, qSeq] at h ⊢
  have hnd : ¬(2 : ℤ) ∣ ((4 * n + 3 : ℕ) : ℤ) := by omega
  rw [if_neg hnd] at h
  refine ⟨h.1, ?_⟩
  by_cases hn : n % 3 = 2
  · have h5 : (4 * n + 3) % 6 = 5 := by omega
    rw [if_pos h5] at h; rw [if_pos hn]; omega
  · have h5 : (4 * n + 3) % 6 ≠ 5 := by omega
    rw [if_neg h5] at h; rw [if_neg hn]; omega

/-- Fourth even branch completing all positive even integers:
`v_2(a(8n)) = 8n + 1 + v_2(n)` for every `n ≥ 1`. -/
theorem padicValInt_two_a_eight_mul (n : ℕ) (hn : 1 ≤ n) :
    a (8 * n) ≠ 0 ∧ padicValInt 2 (a (8 * n)) = 8 * n + 1 + padicValNat 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := padicValInt_two_aParam_even 1 one_ne_zero (4 * n) (by omega)
  rw [show 2 * (4 * n) = 8 * n from by ring] at h
  simp only [a, one_mul] at h ⊢
  have hd : (2 : ℤ) ∣ ((4 * n : ℕ) : ℤ) := ⟨2 * (n : ℤ), by push_cast; ring⟩
  have hv : padicValInt 2 ((4 * n : ℕ) : ℤ) = 2 + padicValNat 2 n := by
    rw [padicValInt.of_nat, show (4 * n : ℕ) = 2 ^ 2 * n from by ring,
      padicValNat.mul (by norm_num) (by omega), padicValNat.prime_pow]
  rw [if_pos hd, hv] at h
  exact ⟨h.1, by omega⟩

/-- Complete unified 2-adic valuation of `a(M)` for every positive even integer `M ≥ 2`. -/
theorem padicValInt_two_a_even (M : ℕ) (hM : 2 ≤ M) (heven : M % 2 = 0) :
    a M ≠ 0 ∧
      padicValInt 2 (a M) =
        if M % 4 = 0 then M - 2 + padicValNat 2 M
        else if M % 12 = 10 then M
        else M - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set m := M / 2
  have hMm : M = 2 * m := by omega
  have h := padicValInt_two_aParam_even 1 one_ne_zero m (by omega)
  rw [one_mul, ← hMm] at h
  have haM : a M = aParam 1 M := rfl
  rw [← haM] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  by_cases h4 : M % 4 = 0
  · have hd : (2 : ℤ) ∣ (m : ℤ) := ⟨(M / 4 : ℕ), by omega⟩
    have hv : padicValNat 2 M = 1 + padicValInt 2 (m : ℤ) := by
      rw [padicValInt.of_nat, hMm, padicValNat.mul (by norm_num) (by omega),
        show padicValNat 2 2 = 1 from by simp]
    rw [if_pos hd, if_pos h4]; omega
  · have hnd : ¬(2 : ℤ) ∣ (m : ℤ) := by omega
    rw [if_neg hnd, if_neg h4]
    by_cases h10 : M % 12 = 10
    · have h5 : m % 6 = 5 := by omega
      rw [if_pos h5, if_pos h10]
    · have h5 : m % 6 ≠ 5 := by omega
      rw [if_neg h5, if_neg h10]

/-- Exact leading 2-adic odd-part congruences across all even indices of OEIS A334856. -/
theorem a_even_odd_part_congruences :
    (∀ n : ℕ,
      a (8 * n + 4) / (2 : ℤ) ^ (8 * n + 4) ≡ -(2 * (n : ℤ) + 1) [ZMOD 4]) ∧
    (∀ n : ℕ, 1 ≤ n →
      a (8 * n) / ((2 : ℤ) ^ (8 * n + 1) * (n : ℤ)) ≡ -1 [ZMOD 16 * (n : ℤ) ^ 2]) ∧
    (∀ m : ℕ, m % 6 = 1 →
      (m : ℤ) * (a (2 * m) / (2 : ℤ) ^ (2 * m - 1)) ≡ 1 [ZMOD 8]) ∧
    (∀ m : ℕ, m % 6 = 3 →
      (m : ℤ) * (a (2 * m) / (2 : ℤ) ^ (2 * m - 1)) ≡ 5 [ZMOD 8]) ∧
    (∀ m : ℕ, m % 6 = 5 →
      (m : ℤ) * (a (2 * m) / (2 : ℤ) ^ (2 * m)) ≡ 1 [ZMOD 4]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    set m := 4 * n + 2
    have ha := a_two_mul m (by omega)
    have h2m1 : 2 * m - 1 = 8 * n + 3 := by omega
    have h2m0 : 2 * m = 8 * n + 4 := by omega
    rw [h2m1, h2m0] at ha
    have ho : Odd (m - 1) := ⟨2 * n, by omega⟩
    rw [ho.neg_one_pow] at ha
    obtain ⟨_, _, hmod⟩ :=
      cfWeightedSum_even m (by omega) (by omega : (m : ℤ) ≠ 0)
        ⟨2 * (n : ℤ) + 1, by simp only [m]; push_cast; ring⟩
    set S := ∑ k ∈ Finset.Icc 1 m,
      (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * (m : ℤ) ^ (2 * k - 1)
    have hdivS : (m : ℤ) ∣ S := by
      refine Finset.dvd_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      refine dvd_mul_of_dvd_right ?_ _
      exact dvd_pow_self _ (by omega)
    obtain ⟨Q, hSQ⟩ := hdivS
    have hQe : S / (m : ℤ) = Q := by
      rw [hSQ, Int.mul_ediv_cancel_left _ (by omega : (m : ℤ) ≠ 0)]
    rw [hQe] at hmod
    have hQ4 : Q ≡ 1 [ZMOD 4] := hmod.of_dvd ⟨(2 * (n : ℤ) + 1) ^ 2, by
      simp only [m]; push_cast; ring⟩
    have hrew : a (8 * n + 4) = (2 : ℤ) ^ (8 * n + 4) * (-(2 * (n : ℤ) + 1) * Q) := by
      rw [ha, hSQ, show (2 : ℤ) ^ (8 * n + 4) = (2 : ℤ) ^ (8 * n + 3) * 2 from pow_succ _ _]
      simp only [m]; push_cast; ring
    rw [hrew, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))]
    simpa using (Int.ModEq.refl (-(2 * (n : ℤ) + 1))).mul hQ4
  · intro n hn
    set m := 4 * n
    have ha := a_two_mul m (by omega)
    have h2m1 : 2 * m - 1 = 8 * n - 1 := by omega
    have h2m0 : 2 * m = 8 * n := by omega
    rw [h2m1, h2m0] at ha
    have ho : Odd (m - 1) := ⟨2 * n - 1, by omega⟩
    rw [ho.neg_one_pow] at ha
    obtain ⟨_, _, hmod⟩ :=
      cfWeightedSum_even m (by omega) (by omega : (m : ℤ) ≠ 0)
        ⟨2 * (n : ℤ), by simp only [m]; push_cast; ring⟩
    set S := ∑ k ∈ Finset.Icc 1 m,
      (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * (m : ℤ) ^ (2 * k - 1)
    have hdivS : (m : ℤ) ∣ S := Finset.dvd_sum fun k hk =>
      dvd_mul_of_dvd_right (dvd_pow_self _ (by have := (Finset.mem_Icc.mp hk).1; omega)) _
    obtain ⟨Q, hSQ⟩ := hdivS
    have hQe : S / (m : ℤ) = Q := by
      rw [hSQ, Int.mul_ediv_cancel_left _ (by omega : (m : ℤ) ≠ 0)]
    rw [hQe, show (m : ℤ) ^ 2 = 16 * (n : ℤ) ^ 2 from by simp only [m]; push_cast; ring] at hmod
    have h2p : (2 : ℤ) ^ (8 * n + 1) = (2 : ℤ) ^ (8 * n - 1) * 4 := by
      rw [show (4 : ℤ) = (2 : ℤ) ^ 2 from by norm_num, ← pow_add]; congr 1; omega
    have hrew : a (8 * n) = ((2 : ℤ) ^ (8 * n + 1) * (n : ℤ)) * (-Q) := by
      rw [ha, hSQ, h2p]; simp only [m]; push_cast; ring
    have hden : (2 : ℤ) ^ (8 * n + 1) * (n : ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega)
    rw [hrew, Int.mul_ediv_cancel_left _ hden]
    exact hmod.neg
  · intro m hm1
    have ha := a_two_mul m (by omega)
    have he : Even (m - 1) := ⟨(m - 1) / 2, by omega⟩
    rw [he.neg_one_pow, one_mul] at ha
    rw [ha, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))]
    have hmo : ¬(2 : ℤ) ∣ (m : ℤ) := by intro ⟨k, hk⟩; omega
    have hmod := (cfWeightedSum_odd_mod_eight m hmo).trans
      (altCentralSum_mod_eight m (by omega))
    simpa [hm1] using hmod
  · intro m hm3
    have ha := a_two_mul m (by omega)
    have he : Even (m - 1) := ⟨(m - 1) / 2, by omega⟩
    rw [he.neg_one_pow, one_mul] at ha
    rw [ha, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num))]
    have hmo : ¬(2 : ℤ) ∣ (m : ℤ) := by intro ⟨k, hk⟩; omega
    have hmod := (cfWeightedSum_odd_mod_eight m hmo).trans
      (altCentralSum_mod_eight m (by omega))
    simpa [hm3] using hmod
  · intro m hm5
    have ha := a_two_mul m (by omega)
    have he : Even (m - 1) := ⟨(m - 1) / 2, by omega⟩
    rw [he.neg_one_pow, one_mul] at ha
    set S := ∑ k ∈ Finset.Icc 1 m,
      (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * (m : ℤ) ^ (2 * k - 1)
    have hmo : ¬(2 : ℤ) ∣ (m : ℤ) := by intro ⟨k, hk⟩; omega
    have hmod := (cfWeightedSum_odd_mod_eight m hmo).trans
      (altCentralSum_mod_eight m (by omega))
    have hmS : ((m : ℤ) * S) % 8 = 2 := by
      rw [Int.ModEq] at hmod; simpa [hm5] using hmod
    have hS2 : (2 : ℤ) ∣ S := by
      by_cases h : (2 : ℤ) ∣ S
      · exact h
      · have : ((m : ℤ) * S) % 2 = 1 := by
          have hm1 : (m : ℤ) % 2 = 1 := by omega
          have hS1 : S % 2 = 1 := by omega
          rw [Int.mul_emod, hm1, hS1]; norm_num
        omega
    obtain ⟨u, hSu⟩ := hS2
    have h2p : (2 : ℤ) ^ (2 * m) = (2 : ℤ) ^ (2 * m - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    have hrew : a (2 * m) = (2 : ℤ) ^ (2 * m) * u := by rw [ha, hSu, h2p]; ring
    rw [hrew, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by norm_num)), Int.ModEq]
    rw [hSu, show (m : ℤ) * (2 * u) = 2 * ((m : ℤ) * u) from by ring] at hmS
    omega

/-! ## Section 4. The 2-Adic Riccati Theorem and Complete Odd-Index 2-Adic Valuation Law -/

private def IsTwoEven (q : ℚ) : Prop :=
  q.den % 2 = 1 ∧ (2 : ℤ) ∣ q.num

private def IsTwoUnit (q : ℚ) : Prop :=
  q.den % 2 = 1 ∧ ¬(2 : ℤ) ∣ q.num

private def QMod4 (q : ℚ) (r : ℤ) : Prop :=
  q.den % 2 = 1 ∧ (4 : ℤ) ∣ q.num - r * (q.den : ℤ)

private lemma isTwoInt_of_int_mul {a b : ℤ} (hb : ¬(2 : ℤ) ∣ b) :
    IsTwoInt ((a : ℚ) / (b : ℚ)) := by
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero 2)
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hmul : q.num * b = a * (q.den : ℤ) := by
    have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := q.num_div_den
    have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hb0q : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
    have hq' : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      field_simp at hq; linarith
    exact_mod_cast hq'
  rw [IsTwoInt]
  by_cases h : q.den % 2 = 1
  · exact h
  · exfalso
    have hd2 : (2 : ℤ) ∣ (q.den : ℤ) := by omega
    have h2 : (2 : ℤ) ∣ q.num * b := by
      rw [hmul]; exact dvd_mul_of_dvd_right hd2 a
    have hnum2 : (2 : ℤ) ∣ q.num :=
      (Int.prime_two.dvd_mul.mp h2).resolve_right hb
    have hnat2 : 2 ∣ q.num.natAbs := Int.natCast_dvd.mp hnum2
    have hden2 : 2 ∣ q.den := by omega
    have hcop : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
    have : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd hnat2 hden2
    omega

private lemma isTwoInt_intCast (a : ℤ) : IsTwoInt (a : ℚ) := by
  simpa using isTwoInt_of_int_mul (a := a) (b := 1) (by omega)

private lemma isTwoInt_natCast (n : ℕ) : IsTwoInt (n : ℚ) := by
  simpa using isTwoInt_intCast (n : ℤ)

private lemma isTwoInt_zero : IsTwoInt 0 := isTwoInt_intCast 0
private lemma isTwoInt_one : IsTwoInt 1 := isTwoInt_intCast 1

private lemma isTwoInt_exists (q : ℚ) :
    IsTwoInt q ↔ ∃ a b : ℤ, ¬(2 : ℤ) ∣ b ∧ q = (a : ℚ) / (b : ℚ) := by
  refine ⟨fun h => ⟨q.num, (q.den : ℤ), by rw [IsTwoInt] at h; omega, q.num_div_den.symm⟩, ?_⟩
  rintro ⟨a, b, hb, rfl⟩
  exact isTwoInt_of_int_mul hb

private lemma isTwoInt_add {p q : ℚ} (hp : IsTwoInt p) (hq : IsTwoInt q) : IsTwoInt (p + q) := by
  obtain ⟨a, b, hb, rfl⟩ := (isTwoInt_exists p).mp hp
  obtain ⟨c, d, hd, rfl⟩ := (isTwoInt_exists q).mp hq
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h => hb (h ▸ dvd_zero 2)
  have hd0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h => hd (h ▸ dvd_zero 2)
  have hbd : ¬(2 : ℤ) ∣ b * d := fun h => (Int.prime_two.dvd_mul.mp h).elim hb hd
  have heq : (a : ℚ) / (b : ℚ) + (c : ℚ) / (d : ℚ) =
      (((a * d + c * b : ℤ) : ℚ)) / (((b * d : ℤ) : ℚ)) := by
    push_cast; field_simp
  rw [heq]
  exact isTwoInt_of_int_mul hbd

private lemma isTwoInt_neg {p : ℚ} (hp : IsTwoInt p) : IsTwoInt (-p) := by
  obtain ⟨a, b, hb, rfl⟩ := (isTwoInt_exists p).mp hp
  rw [show -((a : ℚ) / (b : ℚ)) = ((-a : ℤ) : ℚ) / (b : ℚ) from by push_cast; ring]
  exact isTwoInt_of_int_mul hb

private lemma isTwoInt_sub {p q : ℚ} (hp : IsTwoInt p) (hq : IsTwoInt q) : IsTwoInt (p - q) :=
  sub_eq_add_neg p q ▸ isTwoInt_add hp (isTwoInt_neg hq)

private lemma isTwoInt_mul {p q : ℚ} (hp : IsTwoInt p) (hq : IsTwoInt q) : IsTwoInt (p * q) := by
  obtain ⟨a, b, hb, rfl⟩ := (isTwoInt_exists p).mp hp
  obtain ⟨c, d, hd, rfl⟩ := (isTwoInt_exists q).mp hq
  have hbd : ¬(2 : ℤ) ∣ b * d := fun h => (Int.prime_two.dvd_mul.mp h).elim hb hd
  rw [show (a : ℚ) / (b : ℚ) * ((c : ℚ) / (d : ℚ)) =
      (((a * c : ℤ) : ℚ)) / (((b * d : ℤ) : ℚ)) from by push_cast; ring]
  exact isTwoInt_of_int_mul hbd

private lemma isTwoInt_pow {p : ℚ} (hp : IsTwoInt p) : ∀ k : ℕ, IsTwoInt (p ^ k)
  | 0 => isTwoInt_one
  | k + 1 => pow_succ p k ▸ isTwoInt_mul (isTwoInt_pow hp k) hp

private lemma isTwoInt_div_odd {p : ℚ} (hp : IsTwoInt p) {m : ℤ} (hm : ¬(2 : ℤ) ∣ m) :
    IsTwoInt (p / (m : ℚ)) := by
  rw [div_eq_mul_inv, show (m : ℚ)⁻¹ = ((1 : ℤ) : ℚ) / (m : ℚ) from by simp]
  exact isTwoInt_mul hp (isTwoInt_of_int_mul hm)

private lemma isTwoInt_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsTwoInt (f i)) : IsTwoInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isTwoInt_zero]
  | @insert x t hxt ih =>
      rw [Finset.sum_insert hxt]
      exact isTwoInt_add (hf x (Finset.mem_insert_self x t))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isTwoEven_iff (q : ℚ) : IsTwoEven q ↔ ∃ r : ℚ, IsTwoInt r ∧ q = 2 * r := by
  refine ⟨fun ⟨hd, k, hk⟩ => ?_, ?_⟩
  · refine ⟨(k : ℚ) / (q.den : ℚ), isTwoInt_of_int_mul (by omega), ?_⟩
    conv_lhs => rw [← q.num_div_den, hk]
    push_cast; ring
  · rintro ⟨r, hr, rfl⟩
    have h2r : IsTwoInt (2 * r) := isTwoInt_mul (isTwoInt_intCast 2) hr
    refine ⟨h2r, ?_⟩
    have hmul : (2 * r).num * (r.den : ℤ) = 2 * r.num * ((2 * r).den : ℤ) := by
      have hq : ((2 * r).num : ℚ) / ((2 * r).den : ℚ) =
          ((2 * r.num : ℤ) : ℚ) / (r.den : ℚ) := by
        rw [(2 * r).num_div_den, Int.cast_mul, Int.cast_ofNat, mul_div_assoc, r.num_div_den]
      have hd1 : (((2 * r).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * r).den_nz
      have hd2 : ((r.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hq' : ((2 * r).num : ℚ) * (r.den : ℚ) = 2 * (r.num : ℚ) * ((2 * r).den : ℚ) := by
        have hq2 : ((2 * r).num : ℚ) / ((2 * r).den : ℚ) =
            (2 * (r.num : ℚ)) / (r.den : ℚ) := by push_cast at hq; exact hq
        rw [div_eq_div_iff hd1 hd2] at hq2; linarith
      exact_mod_cast hq'
    have h2 : (2 : ℤ) ∣ (2 * r).num * (r.den : ℤ) := by
      rw [hmul, mul_assoc]; exact dvd_mul_right 2 _
    have hrd : ¬(2 : ℤ) ∣ (r.den : ℤ) := by rw [IsTwoInt] at hr; omega
    exact (Int.prime_two.dvd_mul.mp h2).resolve_right hrd

private lemma isTwoEven_to_int {q : ℚ} (hq : IsTwoEven q) : IsTwoInt q := hq.1
private lemma isTwoEven_zero : IsTwoEven 0 := ⟨by simp, dvd_zero 2⟩

private lemma isTwoEven_add {p q : ℚ} (hp : IsTwoEven p) (hq : IsTwoEven q) :
    IsTwoEven (p + q) := by
  obtain ⟨r₁, hr₁, rfl⟩ := (isTwoEven_iff p).mp hp
  obtain ⟨r₂, hr₂, rfl⟩ := (isTwoEven_iff q).mp hq
  exact (isTwoEven_iff _).mpr ⟨r₁ + r₂, isTwoInt_add hr₁ hr₂, by ring⟩

private lemma isTwoEven_neg {p : ℚ} (hp : IsTwoEven p) : IsTwoEven (-p) := by
  obtain ⟨r, hr, rfl⟩ := (isTwoEven_iff p).mp hp
  exact (isTwoEven_iff _).mpr ⟨-r, isTwoInt_neg hr, by ring⟩

private lemma isTwoEven_sub {p q : ℚ} (hp : IsTwoEven p) (hq : IsTwoEven q) :
    IsTwoEven (p - q) :=
  sub_eq_add_neg p q ▸ isTwoEven_add hp (isTwoEven_neg hq)

private lemma isTwoEven_mul_left {p q : ℚ} (hp : IsTwoEven p) (hq : IsTwoInt q) :
    IsTwoEven (p * q) := by
  obtain ⟨r, hr, rfl⟩ := (isTwoEven_iff p).mp hp
  exact (isTwoEven_iff _).mpr ⟨r * q, isTwoInt_mul hr hq, by ring⟩

private lemma isTwoEven_mul_right {p q : ℚ} (hp : IsTwoInt p) (hq : IsTwoEven q) :
    IsTwoEven (p * q) := mul_comm p q ▸ isTwoEven_mul_left hq hp

private lemma isTwoEven_of_even_int (a : ℤ) (ha : (2 : ℤ) ∣ a) : IsTwoEven (a : ℚ) := by
  obtain ⟨k, rfl⟩ := ha
  exact (isTwoEven_iff _).mpr ⟨(k : ℚ), isTwoInt_intCast k, by push_cast; ring⟩

private lemma isTwoEven_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsTwoEven (f i)) : IsTwoEven (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isTwoEven_zero]
  | @insert x t hxt ih =>
      rw [Finset.sum_insert hxt]
      exact isTwoEven_add (hf x (Finset.mem_insert_self x t))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isTwoUnit_mul {p q : ℚ} (hp : IsTwoUnit p) (hq : IsTwoUnit q) :
    IsTwoUnit (p * q) := by
  refine ⟨isTwoInt_mul hp.1 hq.1, fun he => ?_⟩
  have hmul : (p * q).num * ((p.den : ℤ) * (q.den : ℤ)) =
      p.num * q.num * ((p * q).den : ℤ) := by
    have heq : ((p * q).num : ℚ) / ((p * q).den : ℚ) =
        ((p.num * q.num : ℤ) : ℚ) / (((p.den * q.den : ℕ) : ℚ)) := by
      rw [(p * q).num_div_den, Int.cast_mul, Nat.cast_mul, ← div_mul_div_comm,
        p.num_div_den, q.num_div_den]
    have h1 : (((p * q).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p * q).den_nz
    have h2 : (((p.den * q.den : ℕ) : ℚ) ≠ 0) :=
      Nat.cast_ne_zero.mpr (mul_ne_zero p.den_nz q.den_nz)
    have heq' : ((p * q).num : ℚ) * (((p.den * q.den : ℕ) : ℤ) : ℚ) =
        (p.num : ℚ) * (q.num : ℚ) * ((p * q).den : ℚ) := by
      field_simp at heq; push_cast at heq ⊢; linarith
    exact_mod_cast heq'
  have h2 : (2 : ℤ) ∣ p.num * q.num * ((p * q).den : ℤ) := by
    rw [← hmul]; exact dvd_mul_of_dvd_left he _
  have hd : ¬(2 : ℤ) ∣ ((p * q).den : ℤ) := by
    have := isTwoInt_mul hp.1 hq.1; rw [IsTwoInt] at this; omega
  have hpq : (2 : ℤ) ∣ p.num * q.num := (Int.prime_two.dvd_mul.mp h2).resolve_right hd
  exact (Int.prime_two.dvd_mul.mp hpq).elim hp.2 hq.2

private lemma isTwoUnit_one : IsTwoUnit 1 := ⟨isTwoInt_one, by simp⟩

private lemma isTwoUnit_pow {p : ℚ} (hp : IsTwoUnit p) : ∀ k : ℕ, IsTwoUnit (p ^ k)
  | 0 => by simpa using isTwoUnit_one
  | k + 1 => pow_succ p k ▸ isTwoUnit_mul (isTwoUnit_pow hp k) hp

private lemma isTwoUnit_sub_one {p : ℚ} (hp : IsTwoUnit p) : IsTwoEven (p - 1) := by
  have h1 : IsTwoInt (p - 1) := isTwoInt_sub hp.1 isTwoInt_one
  have hp_d : p.den % 2 = 1 := hp.1
  have hp_n : ¬(2 : ℤ) ∣ p.num := hp.2
  have hd : (2 : ℤ) ∣ p.num - (p.den : ℤ) := by omega
  obtain ⟨k, hk⟩ := hd
  refine (isTwoEven_iff _).mpr ⟨(k : ℚ) / (p.den : ℚ), isTwoInt_of_int_mul (by omega), ?_⟩
  have hpd : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_nz
  conv_lhs => rw [← p.num_div_den]
  field_simp
  exact_mod_cast hk

private lemma isTwoUnit_of_sub_even {p q : ℚ} (he : IsTwoEven (p - q)) (hq : IsTwoUnit q) :
    IsTwoUnit p := by
  have hp : IsTwoInt p := by
    rw [show p = (p - q) + q from by ring]; exact isTwoInt_add he.1 hq.1
  refine ⟨hp, fun hpn => ?_⟩
  have hpe : IsTwoEven p := ⟨hp, hpn⟩
  have hqe : IsTwoEven q := by
    rw [show q = p - (p - q) from by ring]; exact isTwoEven_sub hpe he
  exact hq.2 hqe.2

private lemma isTwoInt_or_unit (q : ℚ) (hq : IsTwoInt q) : IsTwoEven q ∨ IsTwoUnit q := by
  by_cases h : (2 : ℤ) ∣ q.num
  · exact Or.inl ⟨hq, h⟩
  · exact Or.inr ⟨hq, h⟩

private lemma qMod4_iff (q : ℚ) (r : ℤ) :
    QMod4 q r ↔ ∃ s : ℚ, IsTwoInt s ∧ q = (r : ℚ) + 4 * s := by
  refine ⟨fun ⟨hd, k, hk⟩ => ?_, ?_⟩
  · refine ⟨(k : ℚ) / (q.den : ℚ), isTwoInt_of_int_mul (by omega), ?_⟩
    have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    conv_lhs => rw [← q.num_div_den]
    field_simp
    have hnum : (q.num : ℚ) = (r : ℚ) * (q.den : ℚ) + 4 * (k : ℚ) := by
      exact_mod_cast (show q.num = r * (q.den : ℤ) + 4 * k from by linarith)
    linarith
  · rintro ⟨s, hs, rfl⟩
    have hq : IsTwoInt ((r : ℚ) + 4 * s) :=
      isTwoInt_add (isTwoInt_intCast r) (isTwoInt_mul (isTwoInt_intCast 4) hs)
    refine ⟨hq, ?_⟩
    set w : ℚ := (r : ℚ) + 4 * s
    have hmul : (w.num - r * (w.den : ℤ)) * (s.den : ℤ) = 4 * s.num * (w.den : ℤ) := by
      have heq : ((w.num : ℚ) - (r : ℚ) * (w.den : ℚ)) / (w.den : ℚ) =
          4 * ((s.num : ℚ) / (s.den : ℚ)) := by
        have hw : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.den_nz
        rw [sub_div, mul_div_cancel_right₀ _ hw, w.num_div_den, s.num_div_den]
        simp [w]
      have hw : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.den_nz
      have hsd : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
      have heq' : ((w.num : ℚ) - (r : ℚ) * (w.den : ℚ)) * (s.den : ℚ) =
          4 * (s.num : ℚ) * (w.den : ℚ) := by
        field_simp at heq; linarith
      exact_mod_cast heq'
    have h4 : (2 : ℤ) ^ 2 ∣ (s.den : ℤ) * (w.num - r * (w.den : ℤ)) := by
      rw [mul_comm, hmul, mul_assoc]; exact dvd_mul_right _ _
    have hsd : ¬(2 : ℤ) ∣ (s.den : ℤ) := by unfold IsTwoInt at hs; omega
    simpa using prime_pow_dvd_of_dvd_mul_left Nat.prime_two hsd 2 h4

private lemma qMod4_of_modEq {q : ℚ} {r₁ r₂ : ℤ} (h : QMod4 q r₁) (hr : r₁ ≡ r₂ [ZMOD 4]) :
    QMod4 q r₂ := by
  obtain ⟨s, hs, rfl⟩ := (qMod4_iff q r₁).mp h
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hr.symm
  refine (qMod4_iff _ r₂).mpr ⟨s + (k : ℚ), isTwoInt_add hs (isTwoInt_intCast k), ?_⟩
  have hr1 : (r₁ : ℚ) = (r₂ : ℚ) + 4 * (k : ℚ) := by
    exact_mod_cast (show r₁ = r₂ + 4 * k from by linarith)
  rw [hr1]; ring

private lemma qMod4_add {p q : ℚ} {a b : ℤ} (hp : QMod4 p a) (hq : QMod4 q b) :
    QMod4 (p + q) (a + b) := by
  obtain ⟨s₁, hs₁, rfl⟩ := (qMod4_iff p a).mp hp
  obtain ⟨s₂, hs₂, rfl⟩ := (qMod4_iff q b).mp hq
  exact (qMod4_iff _ _).mpr ⟨s₁ + s₂, isTwoInt_add hs₁ hs₂, by push_cast; ring⟩

private lemma qMod4_sub {p q : ℚ} {a b : ℤ} (hp : QMod4 p a) (hq : QMod4 q b) :
    QMod4 (p - q) (a - b) := by
  obtain ⟨s₁, hs₁, rfl⟩ := (qMod4_iff p a).mp hp
  obtain ⟨s₂, hs₂, rfl⟩ := (qMod4_iff q b).mp hq
  exact (qMod4_iff _ _).mpr ⟨s₁ - s₂, isTwoInt_sub hs₁ hs₂, by push_cast; ring⟩

private lemma qMod4_mul {p q : ℚ} {a b : ℤ} (hp : QMod4 p a) (hq : QMod4 q b) :
    QMod4 (p * q) (a * b) := by
  obtain ⟨s₁, hs₁, rfl⟩ := (qMod4_iff p a).mp hp
  obtain ⟨s₂, hs₂, rfl⟩ := (qMod4_iff q b).mp hq
  refine (qMod4_iff _ _).mpr
    ⟨(a : ℚ) * s₂ + (b : ℚ) * s₁ + 4 * (s₁ * s₂),
      isTwoInt_add
        (isTwoInt_add (isTwoInt_mul (isTwoInt_intCast a) hs₂)
          (isTwoInt_mul (isTwoInt_intCast b) hs₁))
        (isTwoInt_mul (isTwoInt_intCast 4) (isTwoInt_mul hs₁ hs₂)),
      by push_cast; ring⟩

private lemma qMod4_div_odd_zero {p : ℚ} (hp : QMod4 p 0) {m : ℤ} (hm : ¬(2 : ℤ) ∣ m) :
    QMod4 (p / (m : ℚ)) 0 := by
  obtain ⟨s, hs, rfl⟩ := (qMod4_iff p 0).mp hp
  refine (qMod4_iff _ 0).mpr ⟨s / (m : ℚ), isTwoInt_div_odd hs hm, ?_⟩
  simp [mul_div_assoc]

private lemma qMod4_rat (a b r : ℤ) (hb : ¬(2 : ℤ) ∣ b) (h4 : (4 : ℤ) ∣ a - r * b) :
    QMod4 ((a : ℚ) / (b : ℚ)) r := by
  obtain ⟨k, hk⟩ := h4
  have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h => hb (h ▸ dvd_zero 2)
  refine (qMod4_iff _ r).mpr ⟨(k : ℚ) / (b : ℚ), isTwoInt_of_int_mul hb, ?_⟩
  have hkq : (a : ℚ) = (r : ℚ) * (b : ℚ) + 4 * (k : ℚ) := by
    have : a = r * b + 4 * k := by linarith
    exact_mod_cast this
  field_simp; linarith

private lemma qMod4_int (a : ℤ) : QMod4 (a : ℚ) a :=
  (qMod4_iff _ _).mpr ⟨0, isTwoInt_zero, by simp⟩

private lemma derivSeries_tanSeries : derivSeries tanSeries = 1 + tanSeries ^ 2 := by
  have hc0 : PowerSeries.coeff 0 cosSeries = 1 := coeff_zero_cosSeries
  have hinv := mul_invOneSeries hc0
  simp only [tanSeries]
  rw [derivSeries_mul, derivSeries_sinSeries, derivSeries_invOneSeries hc0,
    derivSeries_cosSeries]
  calc
    cosSeries * invOneSeries cosSeries +
        sinSeries * -(-sinSeries * invOneSeries cosSeries ^ 2)
        = (cosSeries ^ 2 + sinSeries ^ 2) * invOneSeries cosSeries ^ 2 := by
          have h1 : cosSeries * invOneSeries cosSeries =
              cosSeries ^ 2 * invOneSeries cosSeries ^ 2 := by
            calc
              cosSeries * invOneSeries cosSeries
                  = (cosSeries * invOneSeries cosSeries) *
                      (cosSeries * invOneSeries cosSeries) := by rw [hinv, mul_one]
              _ = cosSeries ^ 2 * invOneSeries cosSeries ^ 2 := by ring
          rw [h1]; ring
    _ = invOneSeries cosSeries ^ 2 := by
          rw [add_comm (cosSeries ^ 2), sin_sq_add_cos_sq, one_mul]
    _ = (cosSeries ^ 2 + sinSeries ^ 2) * invOneSeries cosSeries ^ 2 := by
          rw [add_comm (cosSeries ^ 2), sin_sq_add_cos_sq, one_mul]
    _ = (cosSeries * invOneSeries cosSeries) ^ 2 +
          (sinSeries * invOneSeries cosSeries) ^ 2 := by ring
    _ = 1 + (sinSeries * invOneSeries cosSeries) ^ 2 := by rw [hinv, one_pow]

private lemma coeff_even_tanSeries (m : ℕ) : PowerSeries.coeff (2 * m) tanSeries = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      cases m with
      | zero => simp [tanSeries, coeff_mul_range, coeff_zero_sinSeries]
      | succ r =>
          have hd := congr_arg (PowerSeries.coeff (2 * r + 1)) derivSeries_tanSeries
          rw [coeff_derivSeries, map_add, PowerSeries.coeff_one,
            if_neg (by omega), zero_add, sq, coeff_mul_range] at hd
          have hz : ∑ i ∈ Finset.range (2 * r + 2),
              PowerSeries.coeff i tanSeries *
                PowerSeries.coeff (2 * r + 1 - i) tanSeries = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            rw [Finset.mem_range] at hi
            by_cases hie : i % 2 = 0
            · rw [show i = 2 * (i / 2) from by omega, ih (i / 2) (by omega), zero_mul]
            · rw [show 2 * r + 1 - i = 2 * ((2 * r + 1 - i) / 2) from by omega,
                ih ((2 * r + 1 - i) / 2) (by omega), mul_zero]
          rw [hz] at hd
          rw [show (2 * r + 1 + 1 : ℕ) = 2 * (r + 1) from by ring] at hd
          have hne : ((2 * (r + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact mul_left_cancel₀ hne (by simpa only [mul_zero] using hd)

private lemma isTwoInt_coeff_tanSeries (n : ℕ) : IsTwoInt (PowerSeries.coeff n tanSeries) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hne : n % 2 = 0
      · rw [show n = 2 * (n / 2) from by omega, coeff_even_tanSeries]
        exact isTwoInt_zero
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        cases m with
        | zero =>
            have hc1 : PowerSeries.coeff 1 tanSeries = 1 := by
              have hd := congr_arg (PowerSeries.coeff 0) derivSeries_tanSeries
              rw [coeff_derivSeries, map_add, PowerSeries.coeff_one, if_pos rfl,
                sq, coeff_mul_range, Finset.sum_range_one, Nat.sub_zero,
                show PowerSeries.coeff 0 tanSeries = 0 from coeff_even_tanSeries 0] at hd
              simpa using hd
            rw [hc1]; exact isTwoInt_one
        | succ r =>
            have hd := congr_arg (PowerSeries.coeff (2 * r + 2)) derivSeries_tanSeries
            rw [coeff_derivSeries, map_add, PowerSeries.coeff_one, if_neg (by omega),
              zero_add, sq, coeff_mul_range] at hd
            have hsum : IsTwoInt
                (∑ i ∈ Finset.range (2 * r + 3),
                  PowerSeries.coeff i tanSeries *
                    PowerSeries.coeff (2 * r + 2 - i) tanSeries) := by
              refine isTwoInt_sum _ _ fun i hi => ?_
              rw [Finset.mem_range] at hi
              by_cases hi0 : i = 0
              · subst hi0
                rw [show PowerSeries.coeff 0 tanSeries = 0 from coeff_even_tanSeries 0, zero_mul]
                exact isTwoInt_zero
              · by_cases hit : i = 2 * r + 2
                · subst hit
                  rw [Nat.sub_self,
                    show PowerSeries.coeff 0 tanSeries = 0 from coeff_even_tanSeries 0, mul_zero]
                  exact isTwoInt_zero
                · exact isTwoInt_mul (ih i (by omega)) (ih (2 * r + 2 - i) (by omega))
            have heq :
                PowerSeries.coeff (2 * (r + 1) + 1) tanSeries =
                  (∑ i ∈ Finset.range (2 * r + 3),
                    PowerSeries.coeff i tanSeries *
                      PowerSeries.coeff (2 * r + 2 - i) tanSeries) /
                    (((2 * r + 3 : ℕ) : ℤ) : ℚ) := by
              have hne : (((2 * r + 3 : ℕ) : ℤ) : ℚ) ≠ 0 := by
                exact_mod_cast (by omega : 2 * r + 3 ≠ 0)
              rw [show 2 * (r + 1) + 1 = 2 * r + 3 from by ring, eq_div_iff hne]
              push_cast at hd ⊢; linarith
            rw [heq]
            exact isTwoInt_div_odd hsum (by omega)

private lemma coeff_cosSeries_sq (n : ℕ) :
    PowerSeries.coeff n (cosSeries ^ 2) =
      if n = 0 then 1
      else if n % 2 = 0 then
        (-1 : ℚ) ^ (n / 2) * (2 : ℚ) ^ (n - 1) / ((n.factorial : ℕ) : ℚ)
      else 0 := by
  have h1 : cosSeries ^ 2 = 1 - sinSeries ^ 2 := by
    rw [← sin_sq_add_cos_sq]; ring
  rw [h1, map_sub, PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst hn0
    simp [sq, coeff_mul_range, coeff_zero_sinSeries]
  · rw [if_neg hn0, if_neg hn0, zero_sub]
    by_cases hne : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hc := coeff_even_sinSeries_pow m 1
      simp only [centralFact_one m hm1, Nat.cast_one, mul_one,
        show (2 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat] at hc
      rw [if_pos (by omega), hc, show 2 * m / 2 = m from by omega]
      have hpw : (2 : ℚ) ^ (2 * m - 2) * 2 = (2 : ℚ) ^ (2 * m - 1) := by
        rw [← pow_succ]; congr 1; omega
      have hsgn : -(-1 : ℚ) ^ (m - 1) = (-1 : ℚ) ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 from by omega, pow_succ]
        ring
      calc
        -((-1 : ℚ) ^ (m - 1) * (2 : ℚ) ^ (2 * m - 2) * 2 / (((2 * m).factorial : ℕ) : ℚ))
            = (-(-1 : ℚ) ^ (m - 1)) * ((2 : ℚ) ^ (2 * m - 2) * 2) /
                (((2 * m).factorial : ℕ) : ℚ) := by ring
        _ = (-1 : ℚ) ^ m * (2 : ℚ) ^ (2 * m - 1) / (((2 * m).factorial : ℕ) : ℚ) := by
            rw [hsgn, hpw]
    · rw [if_neg hne, neg_eq_zero, sq, coeff_mul_range]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases hie : i % 2 = 0
      · rw [sinSeries, PowerSeries.coeff_mk, if_neg (by omega), zero_mul]
      · conv_lhs => rhs; rw [sinSeries, PowerSeries.coeff_mk, if_neg (by omega)]
        rw [mul_zero]

private lemma isTwoInt_pow_two_div_nat {e : ℕ} {M : ℕ} (hM : M ≠ 0)
    (hle : padicValNat 2 M ≤ e) :
    IsTwoInt ((2 : ℚ) ^ e / (M : ℚ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValNat 2 M
  have hdvd : 2 ^ v ∣ M := pow_padicValNat_dvd
  obtain ⟨u, hMu⟩ := hdvd
  have hu0 : u ≠ 0 := fun h => hM (by rw [hMu, h, mul_zero])
  have huo : ¬2 ∣ u := by
    intro h2
    have hv1 : 2 ^ (v + 1) ∣ M := by
      obtain ⟨t, rfl⟩ := h2
      exact ⟨t, by rw [hMu, pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le hM).mp hv1
    omega
  have heq : (2 : ℚ) ^ e / (M : ℚ) =
      (((2 ^ (e - v) : ℕ) : ℤ) : ℚ) / (((u : ℕ) : ℤ) : ℚ) := by
    have hpe : (2 : ℚ) ^ e = (2 : ℚ) ^ v * (2 : ℚ) ^ (e - v) := by
      rw [← pow_add]; congr 1; omega
    have h2v : (2 : ℚ) ^ v ≠ 0 := pow_ne_zero v (by norm_num)
    have huq : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
    rw [hMu, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpe]
    push_cast
    field_simp
  rw [heq]
  exact isTwoInt_of_int_mul (by exact_mod_cast huo)

private lemma padicValNat_two_factorial (n : ℕ) :
    padicValNat 2 n.factorial = n - (Nat.digits 2 n).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using sub_one_mul_padicValNat_factorial (p := 2) n

private lemma isTwoInt_coeff_cosSeries_sq (n : ℕ) :
    IsTwoInt (PowerSeries.coeff n (cosSeries ^ 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [coeff_cosSeries_sq]
  split_ifs with h0 he
  · exact isTwoInt_one
  · have hv : padicValNat 2 n.factorial ≤ n - 1 := by
      have hlt := padicValNat_factorial_lt_of_ne_zero 2 h0
      omega
    rw [mul_div_assoc]
    exact isTwoInt_mul (isTwoInt_pow (isTwoInt_neg isTwoInt_one) _)
      (isTwoInt_pow_two_div_nat (Nat.factorial_ne_zero n) hv)
  · exact isTwoInt_zero

/-- The logarithmic derivative `u_z(x) = (d/dx) log(cos(x) * cosh(z * sin(x)))` satisfies the
Riccati differential equation `u_z' = (z^2 cos^2 x - 1 - 3 tan^2 x) - 3 tan(x) u_z - u_z^2`
with `u_z(0) = 0`. -/
theorem riccatiSeries_ode (z : ℤ) :
    PowerSeries.coeff 0 (riccatiSeries z) = 0 ∧
      derivSeries (riccatiSeries z) =
        (PowerSeries.C ((z : ℚ) ^ 2) * cosSeries ^ 2 - 1 -
          PowerSeries.C 3 * tanSeries ^ 2) -
          PowerSeries.C 3 * tanSeries * riccatiSeries z -
          riccatiSeries z ^ 2 := by
  set g : PowerSeries ℚ := PowerSeries.C (z : ℚ) * sinSeries
  have hg0 : PowerSeries.coeff 0 g = 0 := by
    simp only [g, PowerSeries.coeff_C_mul, coeff_zero_sinSeries, mul_zero]
  set Ch : PowerSeries ℚ := compSeries coshSeries g
  set Sh : PowerSeries ℚ := compSeries sinhSeries g
  have hCh0 : PowerSeries.coeff 0 Ch = 1 := by
    rw [coeff_zero_compSeries _ _ hg0, coeff_zero_coshSeries]
  have hG0 : PowerSeries.coeff 0 (cosCoshSeries z) = 1 := by
    rw [cosCoshSeries, coeff_mul_range, Finset.sum_range_one, Nat.sub_zero, coeff_zero_cosSeries,
      hCh0, mul_one]
  have hdCh : derivSeries Ch = PowerSeries.C (z : ℚ) * cosSeries * Sh := by
    rw [derivSeries_compSeries _ hg0, derivSeries_coshSeries, derivSeries_C_mul,
      derivSeries_sinSeries]
    ring
  have hdSh : derivSeries Sh = PowerSeries.C (z : ℚ) * cosSeries * Ch := by
    rw [derivSeries_compSeries _ hg0, derivSeries_sinhSeries, derivSeries_C_mul,
      derivSeries_sinSeries]
    ring
  have hhyp : Ch ^ 2 - Sh ^ 2 = 1 := by
    have h := congr_arg (fun P => compSeries P g) cosh_sq_sub_sinh_sq
    rwa [compSeries_sub, compSeries_pow _ hg0, compSeries_pow _ hg0, compSeries_one] at h
  set W : PowerSeries ℚ := PowerSeries.C (z : ℚ) * Sh * invOneSeries Ch
  have hu_eq : riccatiSeries z = -tanSeries + cosSeries * W := by
    have hGinv : cosCoshSeries z * invOneSeries (cosCoshSeries z) = 1 := mul_invOneSeries hG0
    have hprod : cosCoshSeries z * (-tanSeries + cosSeries * W) =
        derivSeries (cosCoshSeries z) := by
      simp only [cosCoshSeries, tanSeries, W]
      rw [derivSeries_mul, derivSeries_cosSeries, hdCh]
      have hci := mul_invOneSeries coeff_zero_cosSeries
      have hChi := mul_invOneSeries hCh0
      calc
        cosSeries * Ch *
            (-(sinSeries * invOneSeries cosSeries) +
              cosSeries * (PowerSeries.C (z : ℚ) * Sh * invOneSeries Ch))
            = -sinSeries * Ch * (cosSeries * invOneSeries cosSeries) +
                cosSeries * (PowerSeries.C (z : ℚ) * cosSeries * Sh) *
                  (Ch * invOneSeries Ch) := by ring
        _ = -sinSeries * Ch + cosSeries * (PowerSeries.C (z : ℚ) * cosSeries * Sh) := by
            rw [hci, hChi, mul_one, mul_one]
    calc
      riccatiSeries z = derivSeries (cosCoshSeries z) * invOneSeries (cosCoshSeries z) := rfl
      _ = cosCoshSeries z * (-tanSeries + cosSeries * W) *
            invOneSeries (cosCoshSeries z) := by rw [hprod]
      _ = (-tanSeries + cosSeries * W) *
            (cosCoshSeries z * invOneSeries (cosCoshSeries z)) := by ring
      _ = -tanSeries + cosSeries * W := by rw [hGinv, mul_one]
  have hdW : derivSeries W = cosSeries * (PowerSeries.C ((z : ℚ) ^ 2) - W ^ 2) := by
    have hChi := mul_invOneSeries hCh0
    simp only [W]
    rw [derivSeries_mul, derivSeries_C_mul, hdSh, derivSeries_invOneSeries hCh0, hdCh]
    have hsh2 : Sh ^ 2 = Ch ^ 2 - 1 := by rw [← hhyp]; ring
    calc
      PowerSeries.C (z : ℚ) * (PowerSeries.C (z : ℚ) * cosSeries * Ch) * invOneSeries Ch +
          PowerSeries.C (z : ℚ) * Sh *
            -(PowerSeries.C (z : ℚ) * cosSeries * Sh * invOneSeries Ch ^ 2)
          = cosSeries * PowerSeries.C ((z : ℚ) ^ 2) * (Ch * invOneSeries Ch) -
              cosSeries * PowerSeries.C ((z : ℚ) ^ 2) * Sh ^ 2 * invOneSeries Ch ^ 2 := by
            simp only [map_pow]; ring
      _ = cosSeries *
            (PowerSeries.C ((z : ℚ) ^ 2) -
              (PowerSeries.C (z : ℚ) * Sh * invOneSeries Ch) ^ 2) := by
            rw [hChi, mul_one]; simp only [map_pow]; ring
  have hcW : cosSeries * W = riccatiSeries z + tanSeries := by rw [hu_eq]; ring
  refine ⟨?_, ?_⟩
  · rw [hu_eq, map_add, map_neg, show PowerSeries.coeff 0 tanSeries = 0 from
      coeff_even_tanSeries 0, coeff_mul_range, Finset.sum_range_one, Nat.sub_zero]
    simp [W, coeff_mul_range, Sh, coeff_zero_compSeries _ _ hg0, coeff_zero_sinhSeries]
  · have hsinW : sinSeries * W = tanSeries * (cosSeries * W) := by
      simp only [tanSeries]
      calc
        sinSeries * W = sinSeries * W * (cosSeries * invOneSeries cosSeries) := by
            rw [mul_invOneSeries coeff_zero_cosSeries, mul_one]
        _ = sinSeries * invOneSeries cosSeries * (cosSeries * W) := by ring
    conv_lhs => rw [hu_eq]
    rw [derivSeries_add, derivSeries_neg, derivSeries_tanSeries, derivSeries_mul,
      derivSeries_cosSeries, hdW]
    calc
      -(1 + tanSeries ^ 2) +
          (-sinSeries * W + cosSeries * (cosSeries * (PowerSeries.C ((z : ℚ) ^ 2) - W ^ 2)))
          = -(1 + tanSeries ^ 2) - sinSeries * W +
              PowerSeries.C ((z : ℚ) ^ 2) * cosSeries ^ 2 - (cosSeries * W) ^ 2 := by ring
      _ = (PowerSeries.C ((z : ℚ) ^ 2) * cosSeries ^ 2 - 1 -
            PowerSeries.C 3 * tanSeries ^ 2) -
            PowerSeries.C 3 * tanSeries * riccatiSeries z -
            riccatiSeries z ^ 2 := by
            rw [hsinW, hcW]; simp only [map_ofNat]; ring

private lemma coeff_even_riccatiSeries (z : ℤ) (m : ℕ) :
    PowerSeries.coeff (2 * m) (riccatiSeries z) = 0 := by
  obtain ⟨hu0, hode⟩ := riccatiSeries_ode z
  induction m using Nat.strong_induction_on with
  | h m ih =>
      cases m with
      | zero => simpa using hu0
      | succ r =>
          have hd := congr_arg (PowerSeries.coeff (2 * r + 1)) hode
          rw [coeff_derivSeries] at hd
          have hrhs : PowerSeries.coeff (2 * r + 1)
              ((PowerSeries.C ((z : ℚ) ^ 2) * cosSeries ^ 2 - 1 -
                PowerSeries.C 3 * tanSeries ^ 2) -
                PowerSeries.C 3 * tanSeries * riccatiSeries z -
                riccatiSeries z ^ 2) = 0 := by
            simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
              if_neg (show 2 * r + 1 ≠ 0 from by omega), sub_zero, mul_assoc]
            have hc2 : PowerSeries.coeff (2 * r + 1) (cosSeries ^ 2) = 0 := by
              rw [coeff_cosSeries_sq, if_neg (by omega), if_neg (by omega)]
            have ht2 : PowerSeries.coeff (2 * r + 1) (tanSeries ^ 2) = 0 := by
              rw [sq, coeff_mul_range]
              refine Finset.sum_eq_zero fun i hi => ?_
              rw [Finset.mem_range] at hi
              by_cases hie : i % 2 = 0
              · rw [show i = 2 * (i / 2) from by omega, coeff_even_tanSeries, zero_mul]
              · rw [show 2 * r + 1 - i = 2 * ((2 * r + 1 - i) / 2) from by omega,
                  coeff_even_tanSeries, mul_zero]
            have htu : PowerSeries.coeff (2 * r + 1) (tanSeries * riccatiSeries z) = 0 := by
              rw [coeff_mul_range]
              refine Finset.sum_eq_zero fun i hi => ?_
              rw [Finset.mem_range] at hi
              by_cases hie : i % 2 = 0
              · rw [show i = 2 * (i / 2) from by omega, coeff_even_tanSeries, zero_mul]
              · rw [show 2 * r + 1 - i = 2 * ((2 * r + 1 - i) / 2) from by omega,
                  ih ((2 * r + 1 - i) / 2) (by omega), mul_zero]
            have hu2 : PowerSeries.coeff (2 * r + 1) (riccatiSeries z ^ 2) = 0 := by
              rw [sq, coeff_mul_range]
              refine Finset.sum_eq_zero fun i hi => ?_
              rw [Finset.mem_range] at hi
              by_cases hie : i % 2 = 0
              · rw [show i = 2 * (i / 2) from by omega, ih (i / 2) (by omega), zero_mul]
              · rw [show 2 * r + 1 - i = 2 * ((2 * r + 1 - i) / 2) from by omega,
                  ih ((2 * r + 1 - i) / 2) (by omega), mul_zero]
            simp [hc2, ht2, htu, hu2]
          rw [hrhs] at hd
          rw [show (2 * r + 1 + 1 : ℕ) = 2 * (r + 1) from by ring] at hd
          have hne : ((2 * (r + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact mul_left_cancel₀ hne (by simpa only [mul_zero] using hd)

/-- **The 2-Adic Riccati Integrality Theorem**: for every integer `z` and every `n ≥ 0`, the
coefficient `[x^n] u_z(x) = [x^n] (d/dx) log(cos(x) * cosh(z * sin(x)))` is 2-integral. -/
theorem isTwoInt_coeff_riccatiSeries (z : ℤ) (n : ℕ) :
    IsTwoInt (PowerSeries.coeff n (riccatiSeries z)) := by
  obtain ⟨_, hode⟩ := riccatiSeries_ode z
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hne : n % 2 = 0
      · rw [show n = 2 * (n / 2) from by omega, coeff_even_riccatiSeries]
        exact isTwoInt_zero
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        have hd := congr_arg (PowerSeries.coeff (2 * m)) hode
        rw [coeff_derivSeries] at hd
        have hrhs : IsTwoInt (PowerSeries.coeff (2 * m)
            ((PowerSeries.C ((z : ℚ) ^ 2) * cosSeries ^ 2 - 1 -
              PowerSeries.C 3 * tanSeries ^ 2) -
              PowerSeries.C 3 * tanSeries * riccatiSeries z -
              riccatiSeries z ^ 2)) := by
          simp only [map_sub, PowerSeries.coeff_C_mul, mul_assoc]
          have h1 : IsTwoInt ((z : ℚ) ^ 2 * PowerSeries.coeff (2 * m) (cosSeries ^ 2)) :=
            isTwoInt_mul (isTwoInt_pow (isTwoInt_intCast z) 2) (isTwoInt_coeff_cosSeries_sq _)
          have h2 : IsTwoInt (PowerSeries.coeff (2 * m) (1 : PowerSeries ℚ)) := by
            rw [PowerSeries.coeff_one]; split_ifs <;> [exact isTwoInt_one; exact isTwoInt_zero]
          have h3 : IsTwoInt (3 * PowerSeries.coeff (2 * m) (tanSeries ^ 2)) := by
            rw [sq, coeff_mul_range]
            exact isTwoInt_mul (isTwoInt_intCast 3)
              (isTwoInt_sum _ _ fun i _ =>
                isTwoInt_mul (isTwoInt_coeff_tanSeries _) (isTwoInt_coeff_tanSeries _))
          have h4 : IsTwoInt (3 * PowerSeries.coeff (2 * m) (tanSeries * riccatiSeries z)) := by
            rw [coeff_mul_range]
            refine isTwoInt_mul (isTwoInt_intCast 3) (isTwoInt_sum _ _ fun i hi => ?_)
            rw [Finset.mem_range] at hi
            by_cases hi0 : i = 0
            · subst hi0
              rw [show PowerSeries.coeff 0 tanSeries = 0 from coeff_even_tanSeries 0, zero_mul]
              exact isTwoInt_zero
            · exact isTwoInt_mul (isTwoInt_coeff_tanSeries i) (ih (2 * m - i) (by omega))
          have h5 : IsTwoInt (PowerSeries.coeff (2 * m) (riccatiSeries z ^ 2)) := by
            rw [sq, coeff_mul_range]
            refine isTwoInt_sum _ _ fun i hi => ?_
            rw [Finset.mem_range] at hi
            by_cases hi0 : i = 0
            · subst hi0
              rw [show PowerSeries.coeff 0 (riccatiSeries z) = 0 from
                coeff_even_riccatiSeries z 0, zero_mul]
              exact isTwoInt_zero
            · by_cases hit : i = 2 * m
              · subst hit
                rw [Nat.sub_self, show PowerSeries.coeff 0 (riccatiSeries z) = 0 from
                  coeff_even_riccatiSeries z 0, mul_zero]
                exact isTwoInt_zero
              · exact isTwoInt_mul (ih i (by omega)) (ih (2 * m - i) (by omega))
          exact isTwoInt_sub (isTwoInt_sub (isTwoInt_sub (isTwoInt_sub h1 h2) h3) h4) h5
        have heq : PowerSeries.coeff (2 * m + 1) (riccatiSeries z) =
            PowerSeries.coeff (2 * m)
              ((PowerSeries.C ((z : ℚ) ^ 2) * cosSeries ^ 2 - 1 -
                PowerSeries.C 3 * tanSeries ^ 2) -
                PowerSeries.C 3 * tanSeries * riccatiSeries z -
                riccatiSeries z ^ 2) / (((2 * m + 1 : ℕ) : ℤ) : ℚ) := by
          have hne : (((2 * m + 1 : ℕ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 1 ≠ 0)
          rw [eq_div_iff hne]; push_cast at hd ⊢; linarith
        rw [heq]
        exact isTwoInt_div_odd hrhs (by omega)

private lemma riccati_step (z : ℤ) (m : ℕ) :
    ((2 * m + 1 : ℕ) : ℚ) * PowerSeries.coeff (2 * m + 1) (riccatiSeries z) =
      (z : ℚ) ^ 2 * PowerSeries.coeff (2 * m) (cosSeries ^ 2) -
        (if m = 0 then 1 else 0) -
        3 * (∑ j ∈ Finset.range m,
          PowerSeries.coeff (2 * j + 1) tanSeries *
            PowerSeries.coeff (2 * m - (2 * j + 1)) tanSeries) -
        3 * (∑ j ∈ Finset.range m,
          PowerSeries.coeff (2 * j + 1) tanSeries *
            PowerSeries.coeff (2 * m - (2 * j + 1)) (riccatiSeries z)) -
        ∑ j ∈ Finset.range m,
          PowerSeries.coeff (2 * j + 1) (riccatiSeries z) *
            PowerSeries.coeff (2 * m - (2 * j + 1)) (riccatiSeries z) := by
  have hd := congr_arg (PowerSeries.coeff (2 * m)) (riccatiSeries_ode z).2
  rw [coeff_derivSeries] at hd
  have hodd_mul : ∀ f g : PowerSeries ℚ,
      (∀ k, PowerSeries.coeff (2 * k) f = 0) →
      PowerSeries.coeff (2 * m) (f * g) =
        ∑ j ∈ Finset.range m,
          PowerSeries.coeff (2 * j + 1) f * PowerSeries.coeff (2 * m - (2 * j + 1)) g := by
    intro f g hfe
    rw [coeff_mul_range]
    exact sum_range_odd_only m _ fun i _ hie => by
      rw [show i = 2 * (i / 2) from by omega, hfe, zero_mul]
  simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
    show (2 * m = 0) ↔ (m = 0) from by omega, mul_assoc] at hd
  rw [hd, sq tanSeries, hodd_mul tanSeries tanSeries coeff_even_tanSeries,
    hodd_mul tanSeries (riccatiSeries z) coeff_even_tanSeries,
    sq (riccatiSeries z),
    hodd_mul (riccatiSeries z) (riccatiSeries z) (coeff_even_riccatiSeries z)]

private lemma tan_small_coeffs :
    PowerSeries.coeff 1 tanSeries = 1 ∧
      PowerSeries.coeff 3 tanSeries = 1 / 3 ∧
      PowerSeries.coeff 5 tanSeries = 2 / 15 ∧
      PowerSeries.coeff 7 tanSeries = 17 / 315 ∧
      QMod4 (PowerSeries.coeff 9 tanSeries) 2 ∧
      QMod4 (PowerSeries.coeff 11 tanSeries) 2 ∧
      QMod4 (PowerSeries.coeff 13 tanSeries) 0 := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      ((2 * m + 1 : ℕ) : ℚ) * PowerSeries.coeff (2 * m + 1) tanSeries =
        ∑ j ∈ Finset.range m,
          PowerSeries.coeff (2 * j + 1) tanSeries *
            PowerSeries.coeff (2 * m - (2 * j + 1)) tanSeries := by
    intro m hm
    have hd := congr_arg (PowerSeries.coeff (2 * m)) derivSeries_tanSeries
    rw [coeff_derivSeries, map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add,
      sq, coeff_mul_range] at hd
    rw [hd]
    exact sum_range_odd_only m _ fun i _ hie => by
      rw [show i = 2 * (i / 2) from by omega, coeff_even_tanSeries, zero_mul]
  have t1 : PowerSeries.coeff 1 tanSeries = 1 := by
    have hd := congr_arg (PowerSeries.coeff 0) derivSeries_tanSeries
    rw [coeff_derivSeries, map_add, PowerSeries.coeff_one, if_pos rfl, sq, coeff_mul_range,
      Finset.sum_range_one, Nat.sub_zero, coeff_even_tanSeries 0] at hd
    simpa using hd
  have t3 : PowerSeries.coeff 3 tanSeries = 1 / 3 := by
    have h := hstep 1 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, t1] at h; norm_num at h; linarith
  have t5 : PowerSeries.coeff 5 tanSeries = 2 / 15 := by
    have h := hstep 2 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, t1, t3] at h; norm_num at h; linarith
  have t7 : PowerSeries.coeff 7 tanSeries = 17 / 315 := by
    have h := hstep 3 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, t1, t3,
      t5] at h; norm_num at h; linarith
  have t9 : PowerSeries.coeff 9 tanSeries = 62 / 2835 := by
    have h := hstep 4 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, t1, t3, t5,
      t7] at h; norm_num at h; linarith
  have t11 : PowerSeries.coeff 11 tanSeries = 1382 / 155925 := by
    have h := hstep 5 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, t1, t3, t5, t7,
      t9] at h; norm_num at h; linarith
  have t13 : PowerSeries.coeff 13 tanSeries = 21844 / 6081075 := by
    have h := hstep 6 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, t1, t3, t5, t7, t9, t11] at h
    norm_num at h; linarith
  have qm : ∀ (q : ℚ) (r : ℤ), q.den % 2 = 1 → (4 : ℤ) ∣ q.num - r * (q.den : ℤ) →
      QMod4 q r := fun _ _ h1 h2 => ⟨h1, h2⟩
  exact ⟨t1, t3, t5, t7,
    by rw [t9]; simpa using qMod4_rat 62 2835 2 (by omega) (by omega),
    by rw [t11]; simpa using qMod4_rat 1382 155925 2 (by omega) (by omega),
    by rw [t13]; simpa using qMod4_rat 21844 6081075 0 (by omega) (by omega)⟩

private lemma logG_small_and_mod4 (z : ℤ) (hz : ¬(2 : ℤ) ∣ z) :
    let L := logOneSeries (cosCoshSeries z)
    IsTwoEven (PowerSeries.coeff 2 L) ∧
      IsTwoUnit (PowerSeries.coeff 4 L) ∧
      IsTwoUnit (2 * PowerSeries.coeff 6 L) ∧
      IsTwoInt (PowerSeries.coeff 8 L) ∧
      IsTwoInt (PowerSeries.coeff 10 L) ∧
      IsTwoEven (((5 : ℕ).factorial : ℚ) * PowerSeries.coeff 16 L) := by
  set L := logOneSeries (cosCoshSeries z)
  have hG0 : PowerSeries.coeff 0 (cosCoshSeries z) = 1 := by
    rw [cosCoshSeries, coeff_mul_range, Finset.sum_range_one, Nat.sub_zero,
      coeff_zero_cosSeries, coeff_zero_compSeries _ _
        (by rw [PowerSeries.coeff_C_mul, coeff_zero_sinSeries, mul_zero]),
      coeff_zero_coshSeries, mul_one]
  have hLu : ∀ m : ℕ, 1 ≤ m →
      PowerSeries.coeff (2 * m) L =
        PowerSeries.coeff (2 * m - 1) (riccatiSeries z) / ((2 * m : ℕ) : ℚ) := by
    intro m hm
    have hd := congr_arg (PowerSeries.coeff (2 * m - 1)) (derivSeries_logOneSeries hG0)
    rw [coeff_derivSeries, show 2 * m - 1 + 1 = 2 * m from by omega] at hd
    have hne : ((2 * m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [eq_div_iff hne, mul_comm]
    exact hd
  obtain ⟨t, hzt⟩ : ∃ t : ℤ, z ^ 2 = 1 + 8 * t := by
    have h1 : z % 2 = 1 := by omega
    set q := z / 2
    have hzq : z = 2 * q + 1 := by omega
    rw [hzq]
    rcases Int.even_or_odd q with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hr]; exact ⟨2 * r ^ 2 + r, by ring⟩
    · rw [hr]; exact ⟨2 * r ^ 2 + 3 * r + 1, by ring⟩
  obtain ⟨t1, t3, t5, t7, qt9, qt11, qt13⟩ := tan_small_coeffs
  have hs : (z : ℚ) ^ 2 = 1 + 8 * (t : ℚ) := by exact_mod_cast hzt
  have c0 : PowerSeries.coeff 0 (cosSeries ^ 2) = 1 := by simp [coeff_cosSeries_sq]
  have c2 : PowerSeries.coeff 2 (cosSeries ^ 2) = -1 := by
    rw [coeff_cosSeries_sq]; norm_num [Nat.factorial]
  have c4 : PowerSeries.coeff 4 (cosSeries ^ 2) = 1 / 3 := by
    rw [coeff_cosSeries_sq]; norm_num [Nat.factorial]
  have c6 : PowerSeries.coeff 6 (cosSeries ^ 2) = -2 / 45 := by
    rw [coeff_cosSeries_sq]; norm_num [Nat.factorial]
  have u1 : PowerSeries.coeff 1 (riccatiSeries z) = 8 * (t : ℚ) := by
    have h := riccati_step z 0
    simp only [Finset.sum_range_zero, c0, hs, if_true] at h
    norm_num at h; linarith
  have u3 : PowerSeries.coeff 3 (riccatiSeries z) = -4 * (1 + 4 * (t : ℚ)) ^ 2 / 3 := by
    have h := riccati_step z 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c2, t1, u1, hs,
      if_neg (by omega : (1 : ℕ) ≠ 0)] at h
    have h3 : (3 : ℚ) * PowerSeries.coeff 3 (riccatiSeries z) =
        (3 : ℚ) * (-4 * (1 + 4 * (t : ℚ)) ^ 2 / 3) := by
      calc (3 : ℚ) * PowerSeries.coeff 3 (riccatiSeries z) = _ := by simpa using h
        _ = _ := by ring
    exact mul_left_cancel₀ (by norm_num) h3
  have u5 : PowerSeries.coeff 5 (riccatiSeries z) =
      (7 + 8 * (18 * (t : ℚ) + 88 * (t : ℚ) ^ 2 + 128 * (t : ℚ) ^ 3)) / 15 := by
    have h := riccati_step z 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c4, t1, t3, u1, u3, hs,
      if_neg (by omega : (2 : ℕ) ≠ 0)] at h
    have h5 : (5 : ℚ) * PowerSeries.coeff 5 (riccatiSeries z) =
        (5 : ℚ) * ((7 + 8 * (18 * (t : ℚ) + 88 * (t : ℚ) ^ 2 +
          128 * (t : ℚ) ^ 3)) / 15) := by
      calc (5 : ℚ) * PowerSeries.coeff 5 (riccatiSeries z) = _ := by simpa using h
        _ = _ := by ring
    exact mul_left_cancel₀ (by norm_num) h5
  have u7 : PowerSeries.coeff 7 (riccatiSeries z) =
      (-8 * (17 + 324 * (t : ℚ) + 2496 * (t : ℚ) ^ 2 +
        7936 * (t : ℚ) ^ 3 + 8704 * (t : ℚ) ^ 4)) / 315 := by
    have h := riccati_step z 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c6, t1, t3, t5,
      u1, u3, u5, hs, if_neg (by omega : (3 : ℕ) ≠ 0)] at h
    have h7 : (7 : ℚ) * PowerSeries.coeff 7 (riccatiSeries z) =
        (7 : ℚ) * ((-8 * (17 + 324 * (t : ℚ) + 2496 * (t : ℚ) ^ 2 +
          7936 * (t : ℚ) ^ 3 + 8704 * (t : ℚ) ^ 4)) / 315) := by
      calc (7 : ℚ) * PowerSeries.coeff 7 (riccatiSeries z) = _ := by simpa using h
        _ = _ := by ring
    exact mul_left_cancel₀ (by norm_num) h7
  have hL2 : IsTwoEven (PowerSeries.coeff 2 L) := by
    rw [hLu 1 (by omega), show (2 * 1 - 1 : ℕ) = 1 from rfl, u1]
    have heq : 8 * (t : ℚ) / ((2 : ℕ) : ℚ) = ((4 * t : ℤ) : ℚ) := by push_cast; ring
    rw [heq]; exact isTwoEven_of_even_int (4 * t) ⟨2 * t, by ring⟩
  have hodd_unit : ∀ (a b : ℤ), ¬(2 : ℤ) ∣ a → ¬(2 : ℤ) ∣ b →
      IsTwoUnit ((a : ℚ) / (b : ℚ)) := by
    intro a b ha hb
    refine ⟨isTwoInt_of_int_mul hb, fun h2 => ?_⟩
    set q : ℚ := (a : ℚ) / (b : ℚ)
    have hmul : q.num * b = a * (q.den : ℤ) := by
      have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := q.num_div_den
      have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h => hb (h ▸ dvd_zero 2)
      field_simp at hq; rw [mul_comm (q.den : ℚ)] at hq; exact_mod_cast hq
    have hd : (2 : ℤ) ∣ a * (q.den : ℤ) := hmul ▸ dvd_mul_of_dvd_left h2 b
    have hqd : ¬(2 : ℤ) ∣ (q.den : ℤ) := by
      have hq2 : IsTwoInt q := isTwoInt_of_int_mul (a := a) hb
      unfold IsTwoInt at hq2; omega
    exact ha ((Int.prime_two.dvd_mul.mp hd).resolve_right hqd)
  have hL4 : IsTwoUnit (PowerSeries.coeff 4 L) := by
    rw [hLu 2 (by omega), show (2 * 2 - 1 : ℕ) = 3 from rfl, u3]
    have heq : -4 * (1 + 4 * (t : ℚ)) ^ 2 / 3 / ((4 : ℕ) : ℚ) =
        ((-(1 + 4 * t) ^ 2 : ℤ) : ℚ) / ((3 : ℤ) : ℚ) := by push_cast; ring
    rw [heq]
    have ho : ¬(2 : ℤ) ∣ -(1 + 4 * t) ^ 2 := by
      have : -(1 + 4 * t) ^ 2 = -1 - 2 * (4 * t + 8 * t ^ 2) := by ring
      omega
    exact hodd_unit _ 3 ho (by omega)
  have hL6 : IsTwoUnit (2 * PowerSeries.coeff 6 L) := by
    rw [hLu 3 (by omega), show (2 * 3 - 1 : ℕ) = 5 from rfl, u5]
    set A : ℤ := 7 + 8 * (18 * t + 88 * t ^ 2 + 128 * t ^ 3)
    have heq :
        2 * ((7 + 8 * (18 * (t : ℚ) + 88 * (t : ℚ) ^ 2 + 128 * (t : ℚ) ^ 3)) / 15 /
          ((6 : ℕ) : ℚ)) = (A : ℚ) / ((45 : ℤ) : ℚ) := by
      simp only [A]; push_cast; ring
    rw [heq]
    exact hodd_unit A 45 (by simp only [A]; omega) (by omega)
  have hL8 : IsTwoInt (PowerSeries.coeff 8 L) := by
    rw [hLu 4 (by omega), show (2 * 4 - 1 : ℕ) = 7 from rfl, u7]
    set A : ℤ := -(17 + 324 * t + 2496 * t ^ 2 + 7936 * t ^ 3 + 8704 * t ^ 4)
    have heq :
        (-8 * (17 + 324 * (t : ℚ) + 2496 * (t : ℚ) ^ 2 +
          7936 * (t : ℚ) ^ 3 + 8704 * (t : ℚ) ^ 4)) / 315 / ((8 : ℕ) : ℚ) =
          (A : ℚ) / ((315 : ℤ) : ℚ) := by
      simp only [A]; push_cast; ring
    rw [heq]
    exact isTwoInt_of_int_mul (by omega)
  have qs : QMod4 ((z : ℚ) ^ 2) 1 :=
    (qMod4_iff _ 1).mpr ⟨((2 * t : ℤ) : ℚ), isTwoInt_intCast (2 * t), by rw [hs]; push_cast; ring⟩
  have qt1 : QMod4 (PowerSeries.coeff 1 tanSeries) 1 := by rw [t1]; exact qMod4_int 1
  have qt3 : QMod4 (PowerSeries.coeff 3 tanSeries) 3 := by
    rw [t3]; simpa using qMod4_rat 1 3 3 (by omega) (by omega)
  have qt5 : QMod4 (PowerSeries.coeff 5 tanSeries) 2 := by
    rw [t5]; simpa using qMod4_rat 2 15 2 (by omega) (by omega)
  have qt7 : QMod4 (PowerSeries.coeff 7 tanSeries) 3 := by
    rw [t7]; simpa using qMod4_rat 17 315 3 (by omega) (by omega)
  have qu1 : QMod4 (PowerSeries.coeff 1 (riccatiSeries z)) 0 :=
    (qMod4_iff _ 0).mpr ⟨((2 * t : ℤ) : ℚ), isTwoInt_intCast (2 * t), by rw [u1]; push_cast; ring⟩
  have qu3 : QMod4 (PowerSeries.coeff 3 (riccatiSeries z)) 0 :=
    (qMod4_iff _ 0).mpr ⟨-((1 + 4 * t) ^ 2 : ℤ) / ((3 : ℤ) : ℚ),
      isTwoInt_of_int_mul (by omega), by rw [u3]; push_cast; ring⟩
  have qu5 : QMod4 (PowerSeries.coeff 5 (riccatiSeries z)) 1 := by
    set B : ℤ := 18 * t + 88 * t ^ 2 + 128 * t ^ 3
    refine (qMod4_iff _ 1).mpr ⟨((-2 + 2 * B : ℤ) : ℚ) / ((15 : ℤ) : ℚ),
      isTwoInt_of_int_mul (by omega), ?_⟩
    rw [u5]; simp only [B]; push_cast; ring
  have qu7 : QMod4 (PowerSeries.coeff 7 (riccatiSeries z)) 0 := by
    set B : ℤ := -(17 + 324 * t + 2496 * t ^ 2 + 7936 * t ^ 3 + 8704 * t ^ 4)
    refine (qMod4_iff _ 0).mpr ⟨((2 * B : ℤ) : ℚ) / ((315 : ℤ) : ℚ),
      isTwoInt_of_int_mul (by omega), ?_⟩
    rw [u7]; simp only [B]; push_cast; ring
  have qc8 : QMod4 (PowerSeries.coeff 8 (cosSeries ^ 2)) 3 := by
    rw [coeff_cosSeries_sq]; norm_num [Nat.factorial]
    simpa using qMod4_rat 1 315 3 (by omega) (by omega)
  have qc10 : QMod4 (PowerSeries.coeff 10 (cosSeries ^ 2)) 2 := by
    rw [coeff_cosSeries_sq]; norm_num [Nat.factorial]
    simpa [neg_div] using qMod4_rat (-2) 14175 2 (by omega) (by omega)
  have qc12 : QMod4 (PowerSeries.coeff 12 (cosSeries ^ 2)) 2 := by
    rw [coeff_cosSeries_sq]; norm_num [Nat.factorial]
    simpa using qMod4_rat 2 467775 2 (by omega) (by omega)
  have qc14 : QMod4 (PowerSeries.coeff 14 (cosSeries ^ 2)) 0 := by
    rw [coeff_cosSeries_sq]; norm_num [Nat.factorial]
    simpa [neg_div] using qMod4_rat (-4) 42567525 0 (by omega) (by omega)
  have q3 : QMod4 (3 : ℚ) 3 := qMod4_int 3
  have qu9 : QMod4 (PowerSeries.coeff 9 (riccatiSeries z)) 0 := by
    have h := riccati_step z 4
    simp only [if_neg (by omega : (4 : ℕ) ≠ 0), sub_zero,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    have hrhs : QMod4 (((9 : ℕ) : ℚ) * PowerSeries.coeff 9 (riccatiSeries z)) 0 := by
      rw [h]
      refine qMod4_of_modEq
        (qMod4_sub
          (qMod4_sub
            (qMod4_sub (qMod4_mul qs qc8)
              (qMod4_mul q3
                (qMod4_add (qMod4_add (qMod4_add (qMod4_mul qt1 qt7) (qMod4_mul qt3 qt5))
                  (qMod4_mul qt5 qt3)) (qMod4_mul qt7 qt1))))
            (qMod4_mul q3
              (qMod4_add (qMod4_add (qMod4_add (qMod4_mul qt1 qu7) (qMod4_mul qt3 qu5))
                (qMod4_mul qt5 qu3)) (qMod4_mul qt7 qu1))))
          (qMod4_add (qMod4_add (qMod4_add (qMod4_mul qu1 qu7) (qMod4_mul qu3 qu5))
            (qMod4_mul qu5 qu3)) (qMod4_mul qu7 qu1)))
        (by norm_num [Int.ModEq])
    have heq : PowerSeries.coeff 9 (riccatiSeries z) =
        (((9 : ℕ) : ℚ) * PowerSeries.coeff 9 (riccatiSeries z)) / ((9 : ℤ) : ℚ) := by
      norm_num
    rw [heq]; exact qMod4_div_odd_zero hrhs (by omega)
  have qu11 : QMod4 (PowerSeries.coeff 11 (riccatiSeries z)) 3 := by
    have h := riccati_step z 5
    simp only [if_neg (by omega : (5 : ℕ) ≠ 0), sub_zero,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    have hrhs : QMod4 (((11 : ℕ) : ℚ) * PowerSeries.coeff 11 (riccatiSeries z)) 1 := by
      rw [h]
      refine qMod4_of_modEq
        (qMod4_sub
          (qMod4_sub
            (qMod4_sub (qMod4_mul qs qc10)
              (qMod4_mul q3
                (qMod4_add (qMod4_add (qMod4_add (qMod4_add
                  (qMod4_mul qt1 qt9) (qMod4_mul qt3 qt7)) (qMod4_mul qt5 qt5))
                  (qMod4_mul qt7 qt3)) (qMod4_mul qt9 qt1))))
            (qMod4_mul q3
              (qMod4_add (qMod4_add (qMod4_add (qMod4_add
                (qMod4_mul qt1 qu9) (qMod4_mul qt3 qu7)) (qMod4_mul qt5 qu5))
                (qMod4_mul qt7 qu3)) (qMod4_mul qt9 qu1))))
          (qMod4_add (qMod4_add (qMod4_add (qMod4_add
            (qMod4_mul qu1 qu9) (qMod4_mul qu3 qu7)) (qMod4_mul qu5 qu5))
            (qMod4_mul qu7 qu3)) (qMod4_mul qu9 qu1)))
        (by norm_num [Int.ModEq])
    obtain ⟨w, hw, hw_eq⟩ := (qMod4_iff _ 1).mp hrhs
    refine (qMod4_iff _ 3).mpr ⟨((-8 : ℤ) : ℚ) / ((11 : ℤ) : ℚ) + w / ((11 : ℤ) : ℚ),
      isTwoInt_add (isTwoInt_of_int_mul (by omega)) (isTwoInt_div_odd hw (by omega)), ?_⟩
    push_cast at hw_eq ⊢; linarith
  have qu13 : QMod4 (PowerSeries.coeff 13 (riccatiSeries z)) 0 := by
    have h := riccati_step z 6
    simp only [if_neg (by omega : (6 : ℕ) ≠ 0), sub_zero,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    have hrhs : QMod4 (((13 : ℕ) : ℚ) * PowerSeries.coeff 13 (riccatiSeries z)) 0 := by
      rw [h]
      refine qMod4_of_modEq
        (qMod4_sub
          (qMod4_sub
            (qMod4_sub (qMod4_mul qs qc12)
              (qMod4_mul q3
                (qMod4_add (qMod4_add (qMod4_add (qMod4_add (qMod4_add
                  (qMod4_mul qt1 qt11) (qMod4_mul qt3 qt9)) (qMod4_mul qt5 qt7))
                  (qMod4_mul qt7 qt5)) (qMod4_mul qt9 qt3)) (qMod4_mul qt11 qt1))))
            (qMod4_mul q3
              (qMod4_add (qMod4_add (qMod4_add (qMod4_add (qMod4_add
                (qMod4_mul qt1 qu11) (qMod4_mul qt3 qu9)) (qMod4_mul qt5 qu7))
                (qMod4_mul qt7 qu5)) (qMod4_mul qt9 qu3)) (qMod4_mul qt11 qu1))))
          (qMod4_add (qMod4_add (qMod4_add (qMod4_add (qMod4_add
            (qMod4_mul qu1 qu11) (qMod4_mul qu3 qu9)) (qMod4_mul qu5 qu7))
            (qMod4_mul qu7 qu5)) (qMod4_mul qu9 qu3)) (qMod4_mul qu11 qu1)))
        (by norm_num [Int.ModEq])
    have heq : PowerSeries.coeff 13 (riccatiSeries z) =
        (((13 : ℕ) : ℚ) * PowerSeries.coeff 13 (riccatiSeries z)) / ((13 : ℤ) : ℚ) := by
      norm_num
    rw [heq]; exact qMod4_div_odd_zero hrhs (by omega)
  have qu15 : QMod4 (PowerSeries.coeff 15 (riccatiSeries z)) 0 := by
    have h := riccati_step z 7
    simp only [if_neg (by omega : (7 : ℕ) ≠ 0), sub_zero,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    have hrhs : QMod4 (((15 : ℕ) : ℚ) * PowerSeries.coeff 15 (riccatiSeries z)) 0 := by
      rw [h]
      refine qMod4_of_modEq
        (qMod4_sub
          (qMod4_sub
            (qMod4_sub (qMod4_mul qs qc14)
              (qMod4_mul q3
                (qMod4_add (qMod4_add (qMod4_add (qMod4_add (qMod4_add (qMod4_add
                  (qMod4_mul qt1 qt13) (qMod4_mul qt3 qt11)) (qMod4_mul qt5 qt9))
                  (qMod4_mul qt7 qt7)) (qMod4_mul qt9 qt5)) (qMod4_mul qt11 qt3))
                  (qMod4_mul qt13 qt1))))
            (qMod4_mul q3
              (qMod4_add (qMod4_add (qMod4_add (qMod4_add (qMod4_add (qMod4_add
                (qMod4_mul qt1 qu13) (qMod4_mul qt3 qu11)) (qMod4_mul qt5 qu9))
                (qMod4_mul qt7 qu7)) (qMod4_mul qt9 qu5)) (qMod4_mul qt11 qu3))
                (qMod4_mul qt13 qu1))))
          (qMod4_add (qMod4_add (qMod4_add (qMod4_add (qMod4_add (qMod4_add
            (qMod4_mul qu1 qu13) (qMod4_mul qu3 qu11)) (qMod4_mul qu5 qu9))
            (qMod4_mul qu7 qu7)) (qMod4_mul qu9 qu5)) (qMod4_mul qu11 qu3))
            (qMod4_mul qu13 qu1)))
        (by norm_num [Int.ModEq])
    have heq : PowerSeries.coeff 15 (riccatiSeries z) =
        (((15 : ℕ) : ℚ) * PowerSeries.coeff 15 (riccatiSeries z)) / ((15 : ℤ) : ℚ) := by
      norm_num
    rw [heq]; exact qMod4_div_odd_zero hrhs (by omega)
  have hL10 : IsTwoInt (PowerSeries.coeff 10 L) := by
    obtain ⟨w, hw, hw_eq⟩ := (qMod4_iff _ 0).mp qu9
    rw [hLu 5 (by omega), show (2 * 5 - 1 : ℕ) = 9 from rfl, hw_eq]
    have heq : ((0 : ℤ) + 4 * w) / ((10 : ℕ) : ℚ) = 2 * (w / ((5 : ℤ) : ℚ)) := by
      push_cast; ring
    rw [heq]
    exact isTwoInt_mul (isTwoInt_intCast 2) (isTwoInt_div_odd hw (by omega))
  have hL16 : IsTwoEven (((5 : ℕ).factorial : ℚ) * PowerSeries.coeff 16 L) := by
    obtain ⟨w, hw, hw_eq⟩ := (qMod4_iff _ 0).mp qu15
    rw [hLu 8 (by omega), show (2 * 8 - 1 : ℕ) = 15 from rfl, hw_eq]
    refine (isTwoEven_iff _).mpr ⟨15 * w, isTwoInt_mul (isTwoInt_intCast 15) hw, ?_⟩
    norm_num [Nat.factorial]; ring
  exact ⟨hL2, hL4, hL6, hL8, hL10, hL16⟩

private lemma padicValNat_two_fact_gt (m : ℕ) (hm : 9 ≤ m) :
    padicValNat 2 (2 * m) + 1 ≤ padicValNat 2 (2 * m / 3).factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set s := padicValNat 2 (2 * m)
  set d := 2 * m / 3
  have hd_mono : ∀ {a b : ℕ}, a ≤ b → padicValNat 2 a.factorial ≤ padicValNat 2 b.factorial := by
    intro a b hab
    exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero b)).mp
      (dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial hab))
  have h2s_dvd : 2 ^ s ∣ 2 * m := pow_padicValNat_dvd
  have h2s_le : 2 ^ s ≤ 2 * m := Nat.le_of_dvd (by omega) h2s_dvd
  by_cases hs4 : s ≤ 3
  · have hd6 : 6 ≤ d := by omega
    have hv6 : padicValNat 2 (6 : ℕ).factorial = 4 := by
      have : (6 : ℕ).factorial = 2 ^ 4 * 45 := by norm_num [Nat.factorial]
      rw [this, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by omega), add_zero]
    have := hd_mono hd6; omega
  · by_cases hs4e : s = 4
    · have h32 : 32 ≤ 2 * m := by
        obtain ⟨u, hu⟩ := h2s_dvd
        rw [hs4e] at hu; omega
      have hd10 : 10 ≤ d := by omega
      have hv10 : padicValNat 2 (10 : ℕ).factorial = 8 := by
        have : (10 : ℕ).factorial = 2 ^ 8 * 14175 := by norm_num [Nat.factorial]
        rw [this, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (by omega), add_zero]
      have := hd_mono hd10; omega
    · have hs5 : 5 ≤ s := by omega
      have hpow_le : 2 ^ (s - 2) ≤ d := by
        have h4 : 2 ^ s = 4 * 2 ^ (s - 2) := by
          conv_lhs => rw [show s = 2 + (s - 2) from by omega, pow_add]
          norm_num
        have hge8 : 8 ≤ 2 ^ (s - 2) :=
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (s - 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hv_pow : ∀ k : ℕ, padicValNat 2 (2 ^ k).factorial = 2 ^ k - 1 := by
        intro k
        induction k with
        | zero => simp
        | succ r ihr =>
            have hleg := padicValNat_two_factorial (2 ^ (r + 1))
            have hbs : ∀ q : ℕ, binaryDigitSum (2 ^ q) = 1 := by
              intro q
              induction q with
              | zero => simp [binaryDigitSum]
              | succ u ihu =>
                  have hne : 2 ^ u ≠ 0 := pow_ne_zero _ (by omega)
                  rw [binaryDigitSum, pow_succ', Nat.digits_def' (by omega)
                    (Nat.pos_of_ne_zero (mul_ne_zero (by omega) hne)),
                    Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega),
                    List.sum_cons, zero_add]
                  exact ihu
            have hbs1 : (Nat.digits 2 (2 ^ (r + 1))).sum = 1 := hbs (r + 1)
            rw [hbs1] at hleg; omega
      have hgt : s + 1 ≤ 2 ^ (s - 2) - 1 := by
        have haux : ∀ k : ℕ, 3 ≤ k → k + 3 ≤ 2 ^ k - 1 := by
          intro k hk
          induction k with
          | zero => omega
          | succ r ihr =>
              by_cases hr3 : 3 ≤ r
              · have := ihr hr3; rw [pow_succ]; omega
              · have hr2 : r = 2 := by omega
                subst hr2; norm_num
        have := haux (s - 2) (by omega); omega
      exact le_trans hgt (hv_pow (s - 2) ▸ hd_mono hpow_le)

private lemma logG_slack_even (z : ℤ) (hz : ¬(2 : ℤ) ∣ z) (m : ℕ)
    (hm : m ≠ 0 ∧ m ≠ 2 ∧ m ≠ 3) :
    IsTwoEven ((((2 * m / 3).factorial : ℕ) : ℚ) *
      PowerSeries.coeff (2 * m) (logOneSeries (cosCoshSeries z))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hL2, _, _, hL8, hL10, hL16⟩ := logG_small_and_mod4 z hz
  set L := logOneSeries (cosCoshSeries z)
  have hG0 : PowerSeries.coeff 0 (cosCoshSeries z) = 1 := by
    rw [cosCoshSeries, coeff_mul_range, Finset.sum_range_one, Nat.sub_zero,
      coeff_zero_cosSeries, coeff_zero_compSeries _ _
        (by rw [PowerSeries.coeff_C_mul, coeff_zero_sinSeries, mul_zero]),
      coeff_zero_coshSeries, mul_one]
  have hfac_div : ∀ k : ℕ, 1 ≤ k →
      padicValNat 2 (2 * k) + 1 ≤ padicValNat 2 (2 * k / 3).factorial →
      IsTwoEven ((((2 * k / 3).factorial : ℕ) : ℚ) * PowerSeries.coeff (2 * k) L) := by
    intro k hk hv
    have hd := congr_arg (PowerSeries.coeff (2 * k - 1)) (derivSeries_logOneSeries hG0)
    rw [coeff_derivSeries, show 2 * k - 1 + 1 = 2 * k from by omega] at hd
    have hne : ((2 * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hLk : PowerSeries.coeff (2 * k) L =
        PowerSeries.coeff (2 * k - 1) (riccatiSeries z) / ((2 * k : ℕ) : ℚ) := by
      rw [eq_div_iff hne, mul_comm]; exact hd
    set F := (2 * k / 3).factorial
    set vf := padicValNat 2 F
    obtain ⟨uf, hF⟩ : 2 ^ vf ∣ F := pow_padicValNat_dvd
    have hratio : IsTwoEven ((F : ℚ) / ((2 * k : ℕ) : ℚ)) := by
      refine (isTwoEven_iff _).mpr
        ⟨(uf : ℚ) * ((2 : ℚ) ^ (vf - 1) / ((2 * k : ℕ) : ℚ)),
          isTwoInt_mul (isTwoInt_natCast uf)
            (isTwoInt_pow_two_div_nat (by omega) (by omega)), ?_⟩
      have hpw : (2 : ℚ) ^ vf = 2 * (2 : ℚ) ^ (vf - 1) := by
        conv_lhs => rw [show vf = (vf - 1) + 1 from by omega, pow_succ']
      rw [hF, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpw]; ring
    rw [hLk, show (F : ℚ) * (PowerSeries.coeff (2 * k - 1) (riccatiSeries z) /
        ((2 * k : ℕ) : ℚ)) =
      ((F : ℚ) / ((2 * k : ℕ) : ℚ)) * PowerSeries.coeff (2 * k - 1) (riccatiSeries z)
      from by ring]
    exact isTwoEven_mul_left hratio (isTwoInt_coeff_riccatiSeries z _)
  by_cases hm9 : 9 ≤ m
  · exact hfac_div m (by omega) (padicValNat_two_fact_gt m hm9)
  · rcases (show m = 1 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 from by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [Nat.factorial] using hL2
    · rw [show (2 * 4 / 3 : ℕ) = 2 from rfl, show ((2 : ℕ).factorial : ℚ) = (2 : ℤ) from rfl]
      exact isTwoEven_mul_left (isTwoEven_of_even_int 2 (dvd_refl 2)) hL8
    · rw [show (2 * 5 / 3 : ℕ) = 3 from rfl, show ((3 : ℕ).factorial : ℚ) = (6 : ℤ) from rfl]
      exact isTwoEven_mul_left (isTwoEven_of_even_int 6 ⟨3, by ring⟩) hL10
    · refine hfac_div 6 (by omega) ?_
      have h12 : padicValNat 2 12 = 2 := by
        rw [show (12 : ℕ) = 2 ^ 2 * 3 from rfl, padicValNat.mul (by norm_num) (by norm_num),
          padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by omega), add_zero]
      have h24 : padicValNat 2 (4 : ℕ).factorial = 3 := by
        rw [show (4 : ℕ).factorial = 2 ^ 3 * 3 from rfl,
          padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (by omega), add_zero]
      change padicValNat 2 12 + 1 ≤ padicValNat 2 (4 : ℕ).factorial; omega
    · refine hfac_div 7 (by omega) ?_
      have h14 : padicValNat 2 14 = 1 := by
        rw [show (14 : ℕ) = 2 ^ 1 * 7 from rfl, padicValNat.mul (by norm_num) (by norm_num),
          padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by omega), add_zero]
      have h24 : padicValNat 2 (4 : ℕ).factorial = 3 := by
        rw [show (4 : ℕ).factorial = 2 ^ 3 * 3 from rfl,
          padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (by omega), add_zero]
      change padicValNat 2 14 + 1 ≤ padicValNat 2 (4 : ℕ).factorial; omega
    · simpa using hL16

private lemma multinom_pow_dvd_factorial (d : ℕ) (hd0 : 1 ≤ d) :
    ∀ r : ℕ, d.factorial ^ r * r.factorial ∣ (r * d).factorial
  | 0 => by simp
  | r + 1 => by
      have ih := multinom_pow_dvd_factorial d hd0 r
      rw [Nat.succ_mul]
      have hsplit : (r * d + d).factorial = (r * d + d) * (r * d + d - 1).factorial := by
        have hpos : 1 ≤ r * d + d := by omega
        conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.factorial_succ, Nat.sub_add_cancel hpos]
      have hch' : (r * d).factorial * (d - 1).factorial ∣ (r * d + d - 1).factorial := by
        have hle : r * d ≤ r * d + d - 1 := by omega
        have h := Nat.choose_mul_factorial_mul_factorial hle
        rw [show r * d + d - 1 - r * d = d - 1 from by omega] at h
        exact ⟨Nat.choose (r * d + d - 1) (r * d), by linarith⟩
      obtain ⟨C, hC⟩ := hch'
      obtain ⟨K, hK⟩ := ih
      refine ⟨C * K, ?_⟩
      have hdf : d.factorial = d * (d - 1).factorial := by
        conv_lhs => rw [← Nat.sub_add_cancel hd0, Nat.factorial_succ, Nat.sub_add_cancel hd0]
      symm
      have hpowd : d.factorial ^ (r + 1) = d.factorial ^ r * (d * (d - 1).factorial) := by
        rw [pow_succ, ← hdf]
      calc
        d.factorial ^ (r + 1) * (r + 1).factorial * (C * K)
            = (r * d + d) * ((d.factorial ^ r * r.factorial * K) *
                (d - 1).factorial * C) := by
              rw [hpowd, Nat.factorial_succ]; ring
        _ = (r * d + d) * ((r * d).factorial * (d - 1).factorial * C) := by rw [← hK]
        _ = (r * d + d) * (r * d + d - 1).factorial := by rw [hC]
        _ = (r * d + d).factorial := hsplit.symm

private def DPInt (f : PowerSeries ℚ) : Prop :=
  ∀ k : ℕ, IsTwoInt ((((k / 3).factorial : ℕ) : ℚ) * PowerSeries.coeff k f)

private def DPEvenPos (f : PowerSeries ℚ) : Prop :=
  PowerSeries.coeff 0 f = 1 ∧
    ∀ k : ℕ, 1 ≤ k → IsTwoEven ((((k / 3).factorial : ℕ) : ℚ) * PowerSeries.coeff k f)

private lemma dpInt_mul {f g : PowerSeries ℚ} (hf : DPInt f) (hg : DPInt g) : DPInt (f * g) := by
  intro k
  rw [coeff_mul_range, Finset.mul_sum]
  refine isTwoInt_sum _ _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  set a := i / 3
  set b := (k - i) / 3
  have hab : a + b ≤ k / 3 := by omega
  have hdvd : a.factorial * b.factorial ∣ (k / 3).factorial :=
    dvd_trans
      ⟨Nat.choose (a + b) a, by
        have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
        rw [Nat.add_sub_cancel_left] at h; linarith⟩
      (Nat.factorial_dvd_factorial hab)
  obtain ⟨M, hM⟩ := hdvd
  have heq :
      (((k / 3).factorial : ℕ) : ℚ) *
          (PowerSeries.coeff i f * PowerSeries.coeff (k - i) g) =
        (M : ℚ) * ((a.factorial : ℚ) * PowerSeries.coeff i f) *
          ((b.factorial : ℚ) * PowerSeries.coeff (k - i) g) := by
    rw [hM]; push_cast; ring
  rw [heq]
  exact isTwoInt_mul (isTwoInt_mul (isTwoInt_natCast M) (hf i)) (hg (k - i))

private lemma dpEvenPos_one : DPEvenPos 1 := by
  refine ⟨by simp, fun k hk => ?_⟩
  rw [PowerSeries.coeff_one, if_neg (by omega), mul_zero]
  exact isTwoEven_zero

private lemma dpEvenPos_mul {f g : PowerSeries ℚ} (hf : DPEvenPos f) (hg : DPEvenPos g) :
    DPEvenPos (f * g) := by
  refine ⟨by simp [coeff_mul_range, hf.1, hg.1], fun k hk => ?_⟩
  rw [coeff_mul_range, Finset.mul_sum]
  refine isTwoEven_sum _ _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hi0 : i = 0
  · subst hi0
    rw [hf.1, one_mul, Nat.sub_zero]
    exact hg.2 k hk
  · by_cases hik : i = k
    · subst hik
      rw [Nat.sub_self, hg.1, mul_one]
      exact hf.2 i (by omega)
    · set a := i / 3
      set b := (k - i) / 3
      have hdvd : a.factorial * b.factorial ∣ (k / 3).factorial :=
        dvd_trans
          ⟨Nat.choose (a + b) a, by
            have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
            rw [Nat.add_sub_cancel_left] at h; linarith⟩
          (Nat.factorial_dvd_factorial (by omega : a + b ≤ k / 3))
      obtain ⟨M, hM⟩ := hdvd
      rw [show (((k / 3).factorial : ℕ) : ℚ) *
            (PowerSeries.coeff i f * PowerSeries.coeff (k - i) g) =
          ((a.factorial : ℚ) * PowerSeries.coeff i f) *
            ((M : ℚ) * ((b.factorial : ℚ) * PowerSeries.coeff (k - i) g)) from by
          rw [hM]; push_cast; ring]
      exact isTwoEven_mul_left (hf.2 i (by omega))
        (isTwoInt_mul (isTwoInt_natCast M) (isTwoEven_to_int (hg.2 (k - i) (by omega))))

private lemma coeff_exp_monomial (c : ℚ) (j : ℕ) (hj : 1 ≤ j) (k : ℕ) :
    PowerSeries.coeff k (compSeries expSeries (PowerSeries.C c * PowerSeries.X ^ j)) =
      if j ∣ k then c ^ (k / j) / (((k / j).factorial : ℕ) : ℚ) else 0 := by
  rw [compSeries, PowerSeries.coeff_mk]
  by_cases hjk : j ∣ k
  · obtain ⟨r, rfl⟩ := hjk
    have hrk : r ≤ j * r := Nat.le_mul_of_pos_left r hj
    rw [if_pos ⟨r, rfl⟩, Nat.mul_div_cancel_left r hj, Finset.sum_eq_single r]
    · rw [expSeries, PowerSeries.coeff_mk, mul_pow, ← map_pow, ← pow_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl, mul_one]; ring
    · intro s _ hsr
      rw [mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
        if_neg (fun h => hsr (Nat.eq_of_mul_eq_mul_left hj h.symm)), mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hjk]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      if_neg (fun h => hjk ⟨s, h⟩), mul_zero, mul_zero]

private lemma dpEvenPos_exp_monomial (c : ℚ) (j : ℕ) (hj : 1 ≤ j)
    (hc : IsTwoEven ((((j / 3).factorial : ℕ) : ℚ) * c)) :
    DPEvenPos (compSeries expSeries (PowerSeries.C c * PowerSeries.X ^ j)) := by
  have hj0 : PowerSeries.coeff 0 (PowerSeries.C c * PowerSeries.X ^ j) = 0 := by
    simp [PowerSeries.coeff_X_pow, show 0 ≠ j from by omega]
  refine ⟨by rw [coeff_zero_compSeries _ _ hj0, coeff_zero_expSeries], fun k hk => ?_⟩
  rw [coeff_exp_monomial c j hj k]
  split_ifs with hjk
  · obtain ⟨r, rfl⟩ := hjk
    have hr1 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | h
      · omega
      · exact h
    rw [Nat.mul_div_cancel_left r hj]
    set d := j / 3
    by_cases hd0 : d = 0
    · have hc0 : IsTwoEven c := by simpa [hd0] using hc
      obtain ⟨q, hq, rfl⟩ := (isTwoEven_iff c).mp hc0
      have hv : padicValNat 2 r.factorial ≤ r - 1 := by
        have hleg := padicValNat_two_factorial r
        have hne : Nat.digits 2 r ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
        have hlast : (Nat.digits 2 r).getLast hne ≠ 0 :=
          Nat.getLast_digit_ne_zero 2 (by omega)
        have hs1 : 1 ≤ (Nat.digits 2 r).sum :=
          le_trans (by omega) (List.single_le_sum (fun _ _ => Nat.zero_le _) _
            (List.getLast_mem hne))
        omega
      have h2r : IsTwoInt ((2 : ℚ) ^ (r - 1) / ((r.factorial : ℕ) : ℚ)) :=
        isTwoInt_pow_two_div_nat (Nat.factorial_ne_zero r) hv
      refine (isTwoEven_iff _).mpr
        ⟨(((j * r / 3).factorial : ℕ) : ℚ) *
            ((2 : ℚ) ^ (r - 1) / ((r.factorial : ℕ) : ℚ)) * q ^ r,
          isTwoInt_mul (isTwoInt_mul (isTwoInt_natCast _) h2r) (isTwoInt_pow hq r), ?_⟩
      have hpw : (2 : ℚ) ^ r = 2 * (2 : ℚ) ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 from by omega, pow_succ']
      rw [mul_pow, hpw]; ring
    · have hd1 : 1 ≤ d := by omega
      have hdvd : d.factorial ^ r * r.factorial ∣ (j * r / 3).factorial :=
        dvd_trans (multinom_pow_dvd_factorial d hd1 r)
          (Nat.factorial_dvd_factorial (by
            have hjd : 3 * d ≤ j := Nat.mul_div_le j 3
            have : 3 * (r * d) ≤ j * r := by nlinarith
            omega : r * d ≤ j * r / 3))
      obtain ⟨M, hM⟩ := hdvd
      have hdf : ((d.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hrf : ((r.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have heq :
          (((j * r / 3).factorial : ℕ) : ℚ) * (c ^ r / ((r.factorial : ℕ) : ℚ)) =
            (M : ℚ) * (((d.factorial : ℕ) : ℚ) * c) ^ r := by
        rw [hM, mul_pow]; push_cast; field_simp
      rw [heq, show r = (r - 1) + 1 from by omega, pow_succ]
      have hprod := isTwoEven_mul_left hc
        (isTwoInt_mul (isTwoInt_natCast M) (isTwoInt_pow (isTwoEven_to_int hc) (r - 1)))
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hprod
  · rw [mul_zero]; exact isTwoEven_zero

private lemma dpEvenPos_of_rest (R : PowerSeries ℚ) (hR0 : PowerSeries.coeff 0 R = 0)
    (hR : ∀ k : ℕ, 1 ≤ k → IsTwoEven ((((k / 3).factorial : ℕ) : ℚ) * PowerSeries.coeff k R)) :
    DPEvenPos (compSeries expSeries R) := by
  refine ⟨by rw [coeff_zero_compSeries _ _ hR0, coeff_zero_expSeries], fun N hN => ?_⟩
  let trunc : ℕ → PowerSeries ℚ := fun M =>
    ∑ j ∈ Finset.Icc 1 M, PowerSeries.C (PowerSeries.coeff j R) * PowerSeries.X ^ j
  have htrunc0 : ∀ M, PowerSeries.coeff 0 (trunc M) = 0 := by
    intro M
    simp only [trunc, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [if_neg (by have := (Finset.mem_Icc.mp hj).1; omega), mul_zero]
  have hdp : ∀ M, DPEvenPos (compSeries expSeries (trunc M)) := by
    intro M
    induction M with
    | zero =>
        have : trunc 0 = 0 := by simp [trunc]
        rw [this, compSeries_expSeries_zero]; exact dpEvenPos_one
    | succ s ihs =>
        have hsplit : trunc (s + 1) = trunc s +
            PowerSeries.C (PowerSeries.coeff (s + 1) R) * PowerSeries.X ^ (s + 1) := by
          simp only [trunc]
          have hI : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp), add_comm]
        have hm0 : PowerSeries.coeff 0
            (PowerSeries.C (PowerSeries.coeff (s + 1) R) * PowerSeries.X ^ (s + 1)) = 0 := by
          simp [PowerSeries.coeff_X_pow]
        rw [hsplit, compSeries_expSeries_add (htrunc0 s) hm0]
        exact dpEvenPos_mul ihs
          (dpEvenPos_exp_monomial _ (s + 1) (by omega) (hR (s + 1) (by omega)))
  have hagree : ∀ k ≤ N, PowerSeries.coeff k R = PowerSeries.coeff k (trunc N) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; rw [hR0, htrunc0]
    · simp only [trunc, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; rw [if_neg (Ne.symm hjk), mul_zero]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hk⟩) h
  rw [compSeries_congr_trunc expSeries hagree N (le_refl N)]
  exact (hdp N).2 N hN

private lemma two_pow_mul_fact_dvd_double_fact :
    ∀ b : ℕ, 2 ^ b * b.factorial ∣ (2 * b).factorial ∧
      ¬2 ∣ (2 * b).factorial / (2 ^ b * b.factorial)
  | 0 => ⟨⟨1, rfl⟩, by norm_num⟩
  | b + 1 => by
      obtain ⟨⟨Q, hQ⟩, hQo⟩ := two_pow_mul_fact_dvd_double_fact b
      have hfac : (2 * (b + 1)).factorial = (2 * b + 1) * (2 * (b + 1)) * (2 * b).factorial := by
        rw [show 2 * (b + 1) = 2 * b + 2 from by ring, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have heq : (2 * (b + 1)).factorial =
          (2 ^ (b + 1) * (b + 1).factorial) * ((2 * b + 1) * Q) := by
        rw [hfac, hQ, pow_succ, Nat.factorial_succ]; ring
      refine ⟨⟨(2 * b + 1) * Q, heq⟩, ?_⟩
      have hpos : 0 < 2 ^ (b + 1) * (b + 1).factorial :=
        Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))) (Nat.factorial_pos _)
      have hQeq : (2 * b).factorial / (2 ^ b * b.factorial) = Q := by
        rw [hQ, Nat.mul_div_cancel_left _
          (Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))) (Nat.factorial_pos _))]
      rw [hQeq] at hQo
      rw [heq, Nat.mul_div_cancel_left _ hpos]
      intro h2
      exact (Nat.prime_two.dvd_mul.mp h2).elim (by omega) hQo

private lemma fact_div_term_nat (m a b : ℕ) (hab : 2 * a + 3 * b = m) :
    a.factorial * (2 ^ b * b.factorial) ∣ (2 * m / 3).factorial := by
  have hd : a + 2 * b ≤ 2 * m / 3 := by omega
  have h1 : 2 ^ b * b.factorial ∣ (2 * b).factorial := (two_pow_mul_fact_dvd_double_fact b).1
  have h2 : a.factorial * (2 * b).factorial ∣ (a + 2 * b).factorial :=
    ⟨Nat.choose (a + 2 * b) a, by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a (2 * b))
      rw [Nat.add_sub_cancel_left] at h; linarith⟩
  exact dvd_trans (Nat.mul_dvd_mul_left a.factorial h1)
    (dvd_trans h2 (Nat.factorial_dvd_factorial hd))

private lemma core_term_parity (m : ℕ) :
    (∑ a ∈ (Finset.range (m + 1)).filter (fun a => 2 * a ≤ m ∧ 3 ∣ m - 2 * a),
        (2 * m / 3).factorial /
          (a.factorial * (2 ^ ((m - 2 * a) / 3) * ((m - 2 * a) / 3).factorial))) % 2 =
      if (2 * m + 1) % 24 ∈ oddExactClasses then 1 else 0 := by
  let term : ℕ → ℕ := fun a =>
    let b := (m - 2 * a) / 3
    (2 * m / 3).factorial / (a.factorial * (2 ^ b * b.factorial))
  have hterm_even_of_two_le : ∀ a : ℕ, 2 * a ≤ m → 3 ∣ m - 2 * a →
      a + 2 * ((m - 2 * a) / 3) + 2 ≤ 2 * m / 3 → term a % 2 = 0 := by
    intro a hle h3 hgap
    set b := (m - 2 * a) / 3
    set s := a + 2 * b
    set D := 2 * m / 3
    have hD : (s + 2).factorial ∣ D.factorial := Nat.factorial_dvd_factorial hgap
    have hs2 : (s + 2).factorial = (s + 2) * (s + 1) * s.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    have hev : 2 ∣ (s + 2) * (s + 1) := by
      rcases Nat.even_or_odd s with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht]; exact ⟨(t + 1) * (2 * t + 1), by ring⟩
      · rw [ht]; exact ⟨(2 * t + 3) * (t + 1), by ring⟩
    obtain ⟨E, hE⟩ := hev
    have hbase : a.factorial * (2 ^ b * b.factorial) ∣ s.factorial :=
      dvd_trans (Nat.mul_dvd_mul_left a.factorial (two_pow_mul_fact_dvd_double_fact b).1)
        ⟨Nat.choose s a, by
          have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a (2 * b))
          rw [Nat.add_sub_cancel_left] at h; linarith⟩
    obtain ⟨U, hU⟩ := hbase
    obtain ⟨V, hV⟩ := hD
    have hfull : D.factorial = (a.factorial * (2 ^ b * b.factorial)) * (2 * (E * U * V)) := by
      rw [hV, hs2, hE, hU]; ring
    have hpos : 0 < a.factorial * (2 ^ b * b.factorial) :=
      Nat.mul_pos (Nat.factorial_pos a)
        (Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero b (by omega))) (Nat.factorial_pos b))
    change (D.factorial / (a.factorial * (2 ^ b * b.factorial))) % 2 = 0
    rw [hfull, Nat.mul_div_cancel_left _ hpos]; omega
  have hterm_even_of_even_top : ∀ a : ℕ, 2 * a ≤ m → 3 ∣ m - 2 * a →
      a + 2 * ((m - 2 * a) / 3) + 1 = 2 * m / 3 → (2 * m / 3) % 2 = 0 →
      term a % 2 = 0 := by
    intro a hle h3 hgap hDe
    set b := (m - 2 * a) / 3
    set s := a + 2 * b
    set D := 2 * m / 3
    have hDs : D.factorial = D * s.factorial := by
      rw [← hgap, Nat.factorial_succ]
    obtain ⟨E, hE⟩ : 2 ∣ D := ⟨D / 2, by omega⟩
    obtain ⟨U, hU⟩ : a.factorial * (2 ^ b * b.factorial) ∣ s.factorial :=
      dvd_trans (Nat.mul_dvd_mul_left a.factorial (two_pow_mul_fact_dvd_double_fact b).1)
        ⟨Nat.choose s a, by
          have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a (2 * b))
          rw [Nat.add_sub_cancel_left] at h; linarith⟩
    have hfull : D.factorial = (a.factorial * (2 ^ b * b.factorial)) * (2 * (E * U)) := by
      rw [hDs, hE, hU]; ring
    have hpos : 0 < a.factorial * (2 ^ b * b.factorial) :=
      Nat.mul_pos (Nat.factorial_pos a)
        (Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero b (by omega))) (Nat.factorial_pos b))
    change (D.factorial / (a.factorial * (2 ^ b * b.factorial))) % 2 = 0
    rw [hfull, Nat.mul_div_cancel_left _ hpos]; omega
  set S := (Finset.range (m + 1)).filter (fun a => 2 * a ≤ m ∧ 3 ∣ m - 2 * a)
  change (∑ a ∈ S, term a) % 2 = if (2 * m + 1) % 24 ∈ oddExactClasses then 1 else 0
  have hsum_mod : ∀ T : Finset ℕ, T ⊆ S → (∀ a ∈ S, a ∉ T → term a % 2 = 0) →
      (∑ a ∈ S, term a) % 2 = (∑ a ∈ T, term a) % 2 := by
    intro T hTS hzero
    rw [← Finset.sum_sdiff hTS, Nat.add_mod]
    have hz : (∑ a ∈ S \ T, term a) % 2 = 0 := by
      rw [Finset.sum_nat_mod]
      have : ∑ a ∈ S \ T, term a % 2 = 0 := Finset.sum_eq_zero fun a ha => by
        rw [Finset.mem_sdiff] at ha; exact hzero a ha.1 ha.2
      simp [this]
    rw [hz, zero_add, Nat.mod_mod]
  set q := m / 3
  rcases (show m = 3 * q ∨ m = 3 * q + 1 ∨ m = 3 * q + 2 from by omega) with hm | hm | hm
  · have hmem : (2 * m + 1) % 24 ∈ oddExactClasses := by
      have : (2 * m + 1) % 24 = 1 ∨ (2 * m + 1) % 24 = 7 ∨
          (2 * m + 1) % 24 = 13 ∨ (2 * m + 1) % 24 = 19 := by omega
      rcases this with h | h | h | h <;> simp [oddExactClasses, h]
    rw [if_pos hmem, hsum_mod {0} (by
      intro a ha; rw [Finset.mem_singleton.mp ha]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ⟨q, by omega⟩⟩)
      (fun a ha ha0 => by
        rw [Finset.mem_singleton] at ha0
        obtain ⟨_, hle, h3⟩ := Finset.mem_filter.mp ha
        have ha3 : a = 3 ∨ 6 ≤ a := by omega
        rcases ha3 with rfl | h6
        · exact hterm_even_of_even_top 3 hle h3 (by omega) (by omega)
        · exact hterm_even_of_two_le a hle h3 (by omega))]
    rw [Finset.sum_singleton]
    have h0 : term 0 = (2 * q).factorial / (2 ^ q * q.factorial) := by
      simp only [term, Nat.mul_zero, Nat.sub_zero, Nat.factorial_zero, one_mul,
        show m / 3 = q from by omega, show 2 * m / 3 = 2 * q from by omega]
    rw [h0]
    have ho := (two_pow_mul_fact_dvd_double_fact q).2
    omega
  · by_cases hq0 : q = 0
    · have hm1 : m = 1 := by omega
      have hnmem : (2 * m + 1) % 24 ∉ oddExactClasses := by
        rw [hm1]; simp [oddExactClasses]
      have hSempty : S = ∅ := by
        ext a; simp only [S, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
          iff_false]; omega
      rw [if_neg hnmem, hSempty, Finset.sum_empty, Nat.zero_mod]
    · rw [hsum_mod {2} (by
        intro a ha; rw [Finset.mem_singleton.mp ha]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, ⟨q - 1, by omega⟩⟩)
        (fun a ha ha2 => by
          rw [Finset.mem_singleton] at ha2
          obtain ⟨_, hle, h3⟩ := Finset.mem_filter.mp ha
          have ha5 : a = 5 ∨ 8 ≤ a := by omega
          rcases ha5 with rfl | h8
          · exact hterm_even_of_even_top 5 hle h3 (by omega) (by omega)
          · exact hterm_even_of_two_le a hle h3 (by omega))]
      rw [Finset.sum_singleton]
      obtain ⟨U, hU⟩ := (two_pow_mul_fact_dvd_double_fact (q - 1)).1
      have hUo : ¬2 ∣ U := by
        have := (two_pow_mul_fact_dvd_double_fact (q - 1)).2
        rwa [hU, Nat.mul_div_cancel_left _
          (Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
            (Nat.factorial_pos _))] at this
      have ht2 : term 2 = q * (2 * q - 1) * U := by
        have hD : 2 * m / 3 = 2 * q := by omega
        have hb : (m - 4) / 3 = q - 1 := by omega
        change ((2 * m / 3).factorial /
          ((2 : ℕ).factorial * (2 ^ ((m - 4) / 3) * ((m - 4) / 3).factorial))) = _
        rw [hD, hb]
        have hfac : (2 * q).factorial =
            ((2 : ℕ).factorial * (2 ^ (q - 1) * (q - 1).factorial)) *
              (q * (2 * q - 1) * U) := by
          conv_lhs => rw [show 2 * q = (2 * q - 2) + 2 from by omega,
            Nat.factorial_succ, Nat.factorial_succ,
            show 2 * q - 2 = 2 * (q - 1) from by omega, hU]
          rw [show (2 : ℕ).factorial = 2 from rfl,
            show 2 * (q - 1) + 1 + 1 = 2 * q from by omega,
            show 2 * (q - 1) + 1 = 2 * q - 1 from by omega]
          ring
        have hpos : 0 < (2 : ℕ).factorial * (2 ^ (q - 1) * (q - 1).factorial) :=
          Nat.mul_pos (by norm_num)
            (Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))) (Nat.factorial_pos _))
        rw [hfac, Nat.mul_div_cancel_left _ hpos]
      rw [ht2]
      by_cases hqo : q % 2 = 1
      · have hmem : (2 * m + 1) % 24 ∈ oddExactClasses := by
          have : (2 * m + 1) % 24 = 9 ∨ (2 * m + 1) % 24 = 21 := by omega
          rcases this with h | h <;> simp [oddExactClasses, h]
        have h1 : (q * (2 * q - 1)) % 2 = 1 := by
          rw [Nat.mul_mod, hqo, show (2 * q - 1) % 2 = 1 from by omega]
        rw [if_pos hmem, Nat.mul_mod, h1, show U % 2 = 1 from by omega]
      · have hnmem : (2 * m + 1) % 24 ∉ oddExactClasses := by
          have : (2 * m + 1) % 24 = 3 ∨ (2 * m + 1) % 24 = 15 := by omega
          rcases this with h | h <;> simp [oddExactClasses, h]
        have h0 : (q * (2 * q - 1)) % 2 = 0 := by
          rw [Nat.mul_mod, show q % 2 = 0 from by omega, zero_mul, Nat.zero_mod]
        rw [if_neg hnmem, Nat.mul_mod, h0, zero_mul, Nat.zero_mod]
  · obtain ⟨U0, hU0⟩ := (two_pow_mul_fact_dvd_double_fact q).1
    have hU0o : ¬2 ∣ U0 := by
      have := (two_pow_mul_fact_dvd_double_fact q).2
      rwa [hU0, Nat.mul_div_cancel_left _
        (Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
          (Nat.factorial_pos _))] at this
    have ht1 : term 1 % 2 = 1 := by
      have hD : 2 * m / 3 = 2 * q + 1 := by omega
      have hb : (m - 2) / 3 = q := by omega
      have hval : term 1 = (2 * q + 1) * U0 := by
        change ((2 * m / 3).factorial /
          ((1 : ℕ).factorial * (2 ^ ((m - 2) / 3) * ((m - 2) / 3).factorial))) = _
        rw [hD, hb, Nat.factorial_one, one_mul, Nat.factorial_succ, hU0,
          show (2 * q + 1) * (2 ^ q * q.factorial * U0) =
            (2 ^ q * q.factorial) * ((2 * q + 1) * U0) from by ring,
          Nat.mul_div_cancel_left _
            (Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
              (Nat.factorial_pos _))]
      rw [hval, Nat.mul_mod, show (2 * q + 1) % 2 = 1 from by omega,
        show U0 % 2 = 1 from by omega]
    by_cases hq2 : q < 2
    · have hmem : (2 * m + 1) % 24 ∈ oddExactClasses := by
        have : (2 * m + 1) % 24 = 5 ∨ (2 * m + 1) % 24 = 11 := by omega
        rcases this with h | h <;> simp [oddExactClasses, h]
      rw [if_pos hmem, hsum_mod {1} (by
        intro a ha; rw [Finset.mem_singleton.mp ha]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ⟨q, by omega⟩⟩)
        (fun a ha ha1 => by
          rw [Finset.mem_singleton] at ha1
          obtain ⟨_, hle, h3⟩ := Finset.mem_filter.mp ha
          omega), Finset.sum_singleton, ht1]
    · rw [hsum_mod {1, 4} (by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega, ⟨q, by omega⟩⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), by omega, ⟨q - 2, by omega⟩⟩)
        (fun a ha ha14 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha14
          obtain ⟨_, hle, h3⟩ := Finset.mem_filter.mp ha
          exact hterm_even_of_two_le a hle h3 (by omega))]
      rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ 4)]
      obtain ⟨U2, hU2⟩ := (two_pow_mul_fact_dvd_double_fact (q - 2)).1
      have hU2o : ¬2 ∣ U2 := by
        have := (two_pow_mul_fact_dvd_double_fact (q - 2)).2
        rwa [hU2, Nat.mul_div_cancel_left _
          (Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
            (Nat.factorial_pos _))] at this
      have ht4 : term 4 % 2 = (q * (q - 1) / 2) % 2 := by
        have hD : 2 * m / 3 = 2 * q + 1 := by omega
        have hb : (m - 8) / 3 = q - 2 := by omega
        have hhalf : q * (q - 1) = 2 * (q * (q - 1) / 2) := by
          have h2 : 2 ∣ q * (q - 1) := by
            rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
            all_goals rw [ht]
            · exact ⟨t * (2 * t - 1), by rw [show t + t = 2 * t from by ring]; ring⟩
            · exact ⟨(2 * t + 1) * t, by rw [Nat.add_sub_cancel]; ring⟩
          omega
        have h3d : 3 ∣ (2 * q + 1) * (2 * q - 1) * (2 * q - 3) := by
          rcases (show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 from by omega) with h | h | h
          · have hd : 3 * ((2 * q - 3) / 3) = 2 * q - 3 := by omega
            exact ⟨((2 * q + 1) * (2 * q - 1)) * ((2 * q - 3) / 3), by
              calc (2 * q + 1) * (2 * q - 1) * (2 * q - 3)
                  = (2 * q + 1) * (2 * q - 1) * (3 * ((2 * q - 3) / 3)) := by rw [hd]
                _ = 3 * ((2 * q + 1) * (2 * q - 1) * ((2 * q - 3) / 3)) := by ring⟩
          · have hd : 3 * ((2 * q + 1) / 3) = 2 * q + 1 := by omega
            exact ⟨((2 * q + 1) / 3) * (2 * q - 1) * (2 * q - 3), by
              calc (2 * q + 1) * (2 * q - 1) * (2 * q - 3)
                  = (3 * ((2 * q + 1) / 3)) * (2 * q - 1) * (2 * q - 3) := by rw [hd]
                _ = 3 * (((2 * q + 1) / 3) * (2 * q - 1) * (2 * q - 3)) := by ring⟩
          · have hd : 3 * ((2 * q - 1) / 3) = 2 * q - 1 := by omega
            exact ⟨(2 * q + 1) * ((2 * q - 1) / 3) * (2 * q - 3), by
              have : 3 * ((2 * q - 1) / 3) = 2 * q - 1 := by omega
              calc (2 * q + 1) * (2 * q - 1) * (2 * q - 3)
                  = (2 * q + 1) * (3 * ((2 * q - 1) / 3)) * (2 * q - 3) := by rw [this]
                _ = 3 * ((2 * q + 1) * ((2 * q - 1) / 3) * (2 * q - 3)) := by ring⟩
        obtain ⟨W, hW⟩ := h3d
        have hWo : W % 2 = 1 := by
          have : ((2 * q + 1) * (2 * q - 1) * (2 * q - 3)) % 2 = 1 := by
            have h12 : ((2 * q + 1) * (2 * q - 1)) % 2 = 1 := by
              rw [Nat.mul_mod, show (2 * q + 1) % 2 = 1 from by omega,
                show (2 * q - 1) % 2 = 1 from by omega]
            rw [Nat.mul_mod, h12, show (2 * q - 3) % 2 = 1 from by omega]
          rw [hW] at this; omega
        have hval : term 4 = (q * (q - 1) / 2) * W * U2 := by
          change ((2 * m / 3).factorial /
            ((4 : ℕ).factorial * (2 ^ ((m - 8) / 3) * ((m - 8) / 3).factorial))) = _
          rw [hD, hb]
          have hfac : (2 * q + 1).factorial =
              ((4 : ℕ).factorial * (2 ^ (q - 2) * (q - 2).factorial)) *
                ((q * (q - 1) / 2) * W * U2) := by
            have hstep : (2 * q + 1).factorial =
                (2 * q + 1) * (2 * q) * (2 * q - 1) * (2 * q - 2) * (2 * q - 3) *
                  (2 * (q - 2)).factorial := by
              conv_lhs => rw [show 2 * q + 1 = 2 * (q - 2) + 5 from by omega,
                Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
                Nat.factorial_succ, Nat.factorial_succ]
              rw [show 2 * (q - 2) + 4 = 2 * q from by omega,
                show 2 * (q - 2) + 3 = 2 * q - 1 from by omega,
                show 2 * (q - 2) + 2 = 2 * q - 2 from by omega,
                show 2 * (q - 2) + 1 = 2 * q - 3 from by omega]
              ring
            have hprod : (2 * q) * (2 * q - 2) = 8 * (q * (q - 1) / 2) := by
              have hq2' : 2 * q - 2 = 2 * (q - 1) := by omega
              calc (2 * q) * (2 * q - 2) = 4 * (q * (q - 1)) := by rw [hq2']; ring
                _ = 4 * (2 * (q * (q - 1) / 2)) := by rw [← hhalf]
                _ = 8 * (q * (q - 1) / 2) := by ring
            have h5 : (2 * q + 1) * (2 * q) * (2 * q - 1) * (2 * q - 2) * (2 * q - 3) =
                24 * (q * (q - 1) / 2) * W := by
              calc (2 * q + 1) * (2 * q) * (2 * q - 1) * (2 * q - 2) * (2 * q - 3)
                  = ((2 * q) * (2 * q - 2)) *
                      ((2 * q + 1) * (2 * q - 1) * (2 * q - 3)) := by ring
                _ = 8 * (q * (q - 1) / 2) * (3 * W) := by rw [hprod, hW]
                _ = 24 * (q * (q - 1) / 2) * W := by ring
            rw [hstep, h5, hU2, show (4 : ℕ).factorial = 24 from rfl]; ring
          have hpos : 0 < (4 : ℕ).factorial * (2 ^ (q - 2) * (q - 2).factorial) :=
            Nat.mul_pos (Nat.factorial_pos 4)
              (Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
                (Nat.factorial_pos _))
          rw [hfac, Nat.mul_div_cancel_left _ hpos]
        rw [hval, Nat.mul_mod, show U2 % 2 = 1 from by omega, mul_one, Nat.mod_mod,
          Nat.mul_mod, hWo, mul_one, Nat.mod_mod]
      rw [Nat.add_mod, ht1, ht4]
      rcases (show q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 from by omega) with
        hq | hq | hq | hq
      · have hmem : (2 * m + 1) % 24 ∈ oddExactClasses := by
          have : (2 * m + 1) % 24 = 5 := by omega
          simp [oddExactClasses, this]
        have hbin : (q * (q - 1) / 2) % 2 = 0 := by
          set r := q / 4
          have hqr : q = 4 * r := by omega
          rw [hqr, show 4 * r * (4 * r - 1) = 2 * (2 * r * (4 * r - 1)) from by ring,
            Nat.mul_div_cancel_left _ (by omega), Nat.mul_assoc]; simp
        rw [if_pos hmem, hbin]
      · have hmem : (2 * m + 1) % 24 ∈ oddExactClasses := by
          have : (2 * m + 1) % 24 = 11 := by omega
          simp [oddExactClasses, this]
        have hbin : (q * (q - 1) / 2) % 2 = 0 := by
          set r := q / 4
          have hqr : q = 4 * r + 1 := by omega
          rw [hqr, Nat.add_sub_cancel,
            show (4 * r + 1) * (4 * r) = 2 * (2 * r * (4 * r + 1)) from by ring,
            Nat.mul_div_cancel_left _ (by omega), Nat.mul_assoc]; simp
        rw [if_pos hmem, hbin]
      · have hnmem : (2 * m + 1) % 24 ∉ oddExactClasses := by
          have : (2 * m + 1) % 24 = 17 := by omega
          simp [oddExactClasses, this]
        have hbin : (q * (q - 1) / 2) % 2 = 1 := by
          set r := q / 4
          have hqr : q = 4 * r + 2 := by omega
          rw [hqr, show 4 * r + 2 - 1 = 4 * r + 1 from by omega,
            show (4 * r + 2) * (4 * r + 1) = 2 * ((2 * r + 1) * (4 * r + 1)) from by ring,
            Nat.mul_div_cancel_left _ (by omega), Nat.mul_mod,
            show (2 * r + 1) % 2 = 1 from by omega]; omega
        rw [if_neg hnmem, hbin]
      · have hnmem : (2 * m + 1) % 24 ∉ oddExactClasses := by
          have : (2 * m + 1) % 24 = 23 := by omega
          simp [oddExactClasses, this]
        have hbin : (q * (q - 1) / 2) % 2 = 1 := by
          set r := q / 4
          have hqr : q = 4 * r + 3 := by omega
          rw [hqr, show 4 * r + 3 - 1 = 4 * r + 2 from by omega,
            show (4 * r + 3) * (4 * r + 2) = 2 * ((4 * r + 3) * (2 * r + 1)) from by ring,
            Nat.mul_div_cancel_left _ (by omega), Nat.mul_mod,
            show (2 * r + 1) % 2 = 1 from by omega]; omega
        rw [if_neg hnmem, hbin]

private lemma cosCoshSeries_dp_parity (z : ℤ) (hz : ¬(2 : ℤ) ∣ z) (m : ℕ) :
    let val : ℚ := (((2 * m / 3).factorial : ℕ) : ℚ) *
      PowerSeries.coeff (2 * m) (cosCoshSeries z)
    IsTwoInt val ∧
      (IsTwoUnit val ↔ (2 * m + 1) % 24 ∈ oddExactClasses) := by
  obtain ⟨_, hL4, hL6, _, _, _⟩ := logG_small_and_mod4 z hz
  set L := logOneSeries (cosCoshSeries z)
  have hG0 : PowerSeries.coeff 0 (cosCoshSeries z) = 1 := by
    rw [cosCoshSeries, coeff_mul_range, Finset.sum_range_one, Nat.sub_zero,
      coeff_zero_cosSeries, coeff_zero_compSeries _ _
        (by rw [PowerSeries.coeff_C_mul, coeff_zero_sinSeries, mul_zero]),
      coeff_zero_coshSeries, mul_one]
  have hL0 : PowerSeries.coeff 0 L = 0 := by
    have hg : PowerSeries.coeff 0 (cosCoshSeries z - 1) = 0 := by
      rw [map_sub, hG0, PowerSeries.coeff_one, if_pos rfl, sub_self]
    change PowerSeries.coeff 0 (compSeries _ (cosCoshSeries z - 1)) = 0
    rw [coeff_zero_compSeries _ _ hg, PowerSeries.coeff_mk, if_pos rfl]
  set c4 := PowerSeries.coeff 4 L
  set c6 := PowerSeries.coeff 6 L
  set M4 : PowerSeries ℚ := PowerSeries.C c4 * PowerSeries.X ^ 4
  set M6 : PowerSeries ℚ := PowerSeries.C c6 * PowerSeries.X ^ 6
  set R : PowerSeries ℚ := L - M4 - M6
  have hM40 : PowerSeries.coeff 0 M4 = 0 := by simp [M4]
  have hM60 : PowerSeries.coeff 0 M6 = 0 := by simp [M6]
  have hR0 : PowerSeries.coeff 0 R = 0 := by simp only [R, map_sub, hL0, hM40, hM60, sub_zero]
  have hR_even : ∀ k : ℕ, 1 ≤ k →
      IsTwoEven ((((k / 3).factorial : ℕ) : ℚ) * PowerSeries.coeff k R) := by
    intro k hk
    by_cases hke : k % 2 = 0
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
      by_cases hj2 : j = 2
      · subst hj2; simp [R, M4, M6, c4, PowerSeries.coeff_X_pow, isTwoEven_zero]
      · by_cases hj3 : j = 3
        · subst hj3; simp [R, M4, M6, c6, PowerSeries.coeff_X_pow, isTwoEven_zero]
        · have hco : PowerSeries.coeff (2 * j) R = PowerSeries.coeff (2 * j) L := by
            simp [R, M4, M6, PowerSeries.coeff_X_pow,
              show 2 * j ≠ 4 from by omega, show 2 * j ≠ 6 from by omega]
          rw [hco]
          exact logG_slack_even z hz j ⟨by omega, hj2, hj3⟩
    · have hLo : PowerSeries.coeff k L = 0 := by
        have hd := congr_arg (PowerSeries.coeff (2 * ((k - 1) / 2)))
          (derivSeries_logOneSeries hG0)
        have hric : PowerSeries.coeff (2 * ((k - 1) / 2))
            (derivSeries (cosCoshSeries z) * invOneSeries (cosCoshSeries z)) = 0 :=
          coeff_even_riccatiSeries z ((k - 1) / 2)
        rw [coeff_derivSeries, hric,
          show 2 * ((k - 1) / 2) + 1 = k from by omega] at hd
        have hne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact mul_left_cancel₀ hne (by simpa only [mul_zero] using hd)
      simp [R, M4, M6, hLo, PowerSeries.coeff_X_pow,
        show k ≠ 4 from by omega, show k ≠ 6 from by omega, isTwoEven_zero]
  set E4 := compSeries expSeries M4
  set E6 := compSeries expSeries M6
  set ER := compSeries expSeries R
  have hfac : cosCoshSeries z = (E4 * E6) * ER := by
    have hLsplit : logOneSeries (cosCoshSeries z) = (M4 + M6) + R := by simp [L, R]
    rw [← exp_logOneSeries hG0, hLsplit,
      compSeries_expSeries_add (by rw [map_add, hM40, hM60, add_zero]) hR0,
      compSeries_expSeries_add hM40 hM60]
  have hdp4 : DPInt E4 := by
    intro k
    rw [coeff_exp_monomial c4 4 (by omega) k]
    split_ifs with h4
    · obtain ⟨a, rfl⟩ := h4
      rw [Nat.mul_div_cancel_left a (by omega)]
      obtain ⟨M, hM⟩ : a.factorial ∣ (4 * a / 3).factorial :=
        Nat.factorial_dvd_factorial (by omega)
      have haf : ((a.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      rw [hM, Nat.cast_mul, show ((a.factorial : ℚ) * (M : ℚ)) * (c4 ^ a / (a.factorial : ℚ)) =
        (M : ℚ) * c4 ^ a from by field_simp]
      exact isTwoInt_mul (isTwoInt_natCast M) (isTwoInt_pow hL4.1 a)
    · rw [mul_zero]; exact isTwoInt_zero
  have hdp6 : DPInt E6 := by
    intro k
    rw [coeff_exp_monomial c6 6 (by omega) k]
    split_ifs with h6
    · obtain ⟨b, rfl⟩ := h6
      rw [Nat.mul_div_cancel_left b (by omega), show 6 * b / 3 = 2 * b from by omega]
      obtain ⟨M, hM⟩ := (two_pow_mul_fact_dvd_double_fact b).1
      have hbf : ((b.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
      have h2b : (2 : ℚ) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
      have heq : (((2 * b).factorial : ℕ) : ℚ) * (c6 ^ b / ((b.factorial : ℕ) : ℚ)) =
          (M : ℚ) * (2 * c6) ^ b := by
        rw [hM, mul_pow]; push_cast; field_simp
      rw [heq]
      exact isTwoInt_mul (isTwoInt_natCast M) (isTwoInt_pow hL6.1 b)
    · rw [mul_zero]; exact isTwoInt_zero
  have hdp46 : DPInt (E4 * E6) := dpInt_mul hdp4 hdp6
  have hER : DPEvenPos ER := dpEvenPos_of_rest R hR0 hR_even
  have hdpR : DPInt ER := fun k => by
    cases k with
    | zero => simp [hER.1, isTwoInt_one]
    | succ r => exact (hER.2 (r + 1) (by omega)).1
  have hdpG : DPInt (cosCoshSeries z) := hfac ▸ dpInt_mul hdp46 hdpR
  have hdiff1 : IsTwoEven ((((2 * m / 3).factorial : ℕ) : ℚ) *
      PowerSeries.coeff (2 * m) (cosCoshSeries z) -
      (((2 * m / 3).factorial : ℕ) : ℚ) * PowerSeries.coeff (2 * m) (E4 * E6)) := by
    rw [hfac, coeff_mul_range, Finset.mul_sum]
    rw [Finset.sum_range_succ, Nat.sub_self, hER.1, mul_one, add_sub_cancel_right]
    refine isTwoEven_sum _ _ fun i hi => ?_
    rw [Finset.mem_range] at hi
    set d1 := i / 3
    set d2 := (2 * m - i) / 3
    obtain ⟨M, hM⟩ : d1.factorial * d2.factorial ∣ (2 * m / 3).factorial :=
      dvd_trans ⟨Nat.choose (d1 + d2) d1, by
        have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d1 d2)
        rw [Nat.add_sub_cancel_left] at h; linarith⟩
        (Nat.factorial_dvd_factorial (by omega))
    rw [show (((2 * m / 3).factorial : ℕ) : ℚ) *
          (PowerSeries.coeff i (E4 * E6) * PowerSeries.coeff (2 * m - i) ER) =
        ((M : ℚ) * ((d1.factorial : ℚ) * PowerSeries.coeff i (E4 * E6))) *
          ((d2.factorial : ℚ) * PowerSeries.coeff (2 * m - i) ER) from by
        rw [hM]; push_cast; ring]
    exact isTwoEven_mul_right (isTwoInt_mul (isTwoInt_natCast M) (hdp46 i))
      (hER.2 (2 * m - i) (by omega))
  set S := (Finset.range (m + 1)).filter (fun a => 2 * a ≤ m ∧ 3 ∣ m - 2 * a)
  set natSum : ℕ := ∑ a ∈ S,
    (2 * m / 3).factorial /
      (a.factorial * (2 ^ ((m - 2 * a) / 3) * ((m - 2 * a) / 3).factorial))
  have hdiff2 : IsTwoEven
      ((((2 * m / 3).factorial : ℕ) : ℚ) * PowerSeries.coeff (2 * m) (E4 * E6) -
        (natSum : ℚ)) := by
    have hexpand :
        (((2 * m / 3).factorial : ℕ) : ℚ) * PowerSeries.coeff (2 * m) (E4 * E6) =
          ∑ a ∈ S,
            ((((2 * m / 3).factorial /
              (a.factorial * (2 ^ ((m - 2 * a) / 3) * ((m - 2 * a) / 3).factorial)) : ℕ) : ℚ) *
              (c4 ^ a * (2 * c6) ^ ((m - 2 * a) / 3))) := by
      rw [coeff_mul_range, Finset.mul_sum]
      rw [sum_range_filter_eq (2 * m + 1) (fun i => 4 ∣ i ∧ 6 ∣ 2 * m - i) _ (fun i _ h => by
        by_cases h4 : 4 ∣ i
        · have h6 : ¬6 ∣ 2 * m - i := fun h6 => h ⟨h4, h6⟩
          rw [coeff_exp_monomial c6 6 (by omega) (2 * m - i), if_neg h6, mul_zero, mul_zero]
        · rw [coeff_exp_monomial c4 4 (by omega) i, if_neg h4, zero_mul, mul_zero])]
      symm
      refine Finset.sum_bij (fun a _ => 4 * a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [S, Finset.mem_filter, Finset.mem_range] at ha ⊢
        obtain ⟨_, hle, k, hk⟩ := ha
        exact ⟨by omega, ⟨a, rfl⟩, ⟨k, by omega⟩⟩
      · intro a₁ _ a₂ _ h; omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨hlt, ⟨a, rfl⟩, ⟨b, hb⟩⟩ := hi
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega,
          ⟨b, by omega⟩⟩, rfl⟩
      · intro a ha
        simp only [S, Finset.mem_filter, Finset.mem_range] at ha
        set b := (m - 2 * a) / 3
        have hab : 2 * a + 3 * b = m := by omega
        have h6i : 2 * m - 4 * a = 6 * b := by omega
        rw [coeff_exp_monomial c4 4 (by omega) (4 * a), if_pos ⟨a, rfl⟩,
          Nat.mul_div_cancel_left a (by omega), h6i,
          coeff_exp_monomial c6 6 (by omega) (6 * b), if_pos ⟨b, rfl⟩,
          Nat.mul_div_cancel_left b (by omega)]
        set Q := (2 * m / 3).factorial / (a.factorial * (2 ^ b * b.factorial))
        have hdiv : (2 * m / 3).factorial = a.factorial * (2 ^ b * b.factorial) * Q :=
          (Nat.mul_div_cancel' (fact_div_term_nat m a b hab)).symm
        have haf : ((a.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
        have hbf : ((b.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
        have h2b : (2 : ℚ) ^ b ≠ 0 := pow_ne_zero b (by norm_num)
        rw [hdiv, mul_pow]; push_cast; field_simp
    rw [hexpand, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine isTwoEven_sum _ _ fun a _ => ?_
    set b := (m - 2 * a) / 3
    set Q := (2 * m / 3).factorial / (a.factorial * (2 ^ b * b.factorial))
    have hu : IsTwoUnit (c4 ^ a * (2 * c6) ^ b) :=
      isTwoUnit_mul (isTwoUnit_pow hL4 a) (isTwoUnit_pow hL6 b)
    rw [show (Q : ℚ) * (c4 ^ a * (2 * c6) ^ b) - (Q : ℚ) =
      (Q : ℚ) * (c4 ^ a * (2 * c6) ^ b - 1) from by ring]
    exact isTwoEven_mul_right (isTwoInt_natCast Q) (isTwoUnit_sub_one hu)
  have hdiff : IsTwoEven
      ((((2 * m / 3).factorial : ℕ) : ℚ) * PowerSeries.coeff (2 * m) (cosCoshSeries z) -
        (natSum : ℚ)) := by
    have := isTwoEven_add hdiff1 hdiff2
    simpa only [sub_add_sub_cancel] using this
  have hpar := core_term_parity m
  change _ ∧ _
  refine ⟨hdpG (2 * m), ?_⟩
  by_cases hmem : (2 * m + 1) % 24 ∈ oddExactClasses
  · rw [if_pos hmem] at hpar
    have hns1 : natSum % 2 = 1 := hpar
    have hnu : IsTwoUnit (natSum : ℚ) := ⟨isTwoInt_natCast natSum, by
      simp only [Rat.num_natCast]; omega⟩
    exact ⟨fun _ => hmem, fun _ => isTwoUnit_of_sub_even hdiff hnu⟩
  · rw [if_neg hmem] at hpar
    have hns0 : natSum % 2 = 0 := hpar
    have hne : IsTwoEven (natSum : ℚ) :=
      isTwoEven_of_even_int (natSum : ℤ) ⟨((natSum / 2 : ℕ) : ℤ), by omega⟩
    refine ⟨fun hu => ?_, fun h => absurd h hmem⟩
    have hve : IsTwoEven
        ((((2 * m / 3).factorial : ℕ) : ℚ) * PowerSeries.coeff (2 * m) (cosCoshSeries z)) := by
      have := isTwoEven_add hdiff hne
      simpa only [sub_add_cancel] using this
    exact absurd hve.2 hu.2

private lemma padicValNat_two_fact_ge_third (m : ℕ) :
    padicValNat 2 (2 * m / 3).factorial ≤ padicValNat 2 (2 * m).factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
    (dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial (by omega)))

/-- **Universal Odd-Index 2-Adic Valuation Theorem for `P_n(z) = n! * [x^n] exp(z * sin(x))`**:
for every odd integer `z` and every odd integer `n ≥ 1`,
1. `2^{v_2((n - 1)!) - v_2(⌊(n - 1) / 3⌋!)} ∣ P_n(z)` (so either `P_n(z) = 0` or
   `v_2(P_n(z)) ≥ v_2((n - 1)!) - v_2(⌊(n - 1) / 3⌋!)`);
2. `P_n(z) ≠ 0 ∧ v_2(P_n(z)) = v_2((n - 1)!) - v_2(⌊(n - 1) / 3⌋!)` if and only if
   `n mod 24 ∈ {1, 5, 7, 9, 11, 13, 19, 21}`;
3. whenever `n mod 24 ∉ {1, 5, 7, 9, 11, 13, 19, 21}`,
   `2^{v_2((n - 1)!) - v_2(⌊(n - 1) / 3⌋!) + 1} ∣ P_n(z)`. -/
theorem expSinPoly_odd_two_adic (z : ℤ) (hz : ¬(2 : ℤ) ∣ z) (n : ℕ) (hn : n % 2 = 1) :
    let e := padicValNat 2 (n - 1).factorial - padicValNat 2 ((n - 1) / 3).factorial
    ((2 : ℤ) ^ e ∣ expSinPoly n z) ∧
      ((expSinPoly n z ≠ 0 ∧ padicValInt 2 (expSinPoly n z) = e) ↔
        n % 24 ∈ oddExactClasses) ∧
      (n % 24 ∉ oddExactClasses → (2 : ℤ) ^ (e + 1) ∣ expSinPoly n z) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  set e := padicValNat 2 (2 * m).factorial - padicValNat 2 (2 * m / 3).factorial
  have hle := padicValNat_two_fact_ge_third m
  set g : PowerSeries ℚ := PowerSeries.C (z : ℚ) * sinSeries
  have hg0 : PowerSeries.coeff 0 g = 0 := by
    simp only [g, PowerSeries.coeff_C_mul, coeff_zero_sinSeries, mul_zero]
  have hlink :
      (expSinPoly (2 * m + 1) z : ℚ) =
        (z : ℚ) * (((2 * m).factorial : ℕ) : ℚ) *
          PowerSeries.coeff (2 * m) (cosCoshSeries z) := by
    have hsplit : compSeries expSeries g =
        compSeries coshSeries g + compSeries sinhSeries g := by
      rw [expSeries_eq_cosh_add_sinh, compSeries_add]
    have hce : PowerSeries.coeff (2 * m + 1) (compSeries coshSeries g) = 0 := by
      rw [compSeries, PowerSeries.coeff_mk]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hke : k % 2 = 0
      · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
        have hodd_zero : ∀ r t : ℕ, t % 2 = 1 → PowerSeries.coeff t (sinSeries ^ (2 * r)) = 0 := by
          intro r
          induction r with
          | zero => intro t ht; simp [PowerSeries.coeff_one, show t ≠ 0 from by omega]
          | succ r ihr =>
              intro t ht
              rw [show 2 * (r + 1) = 2 * r + 1 + 1 from by ring, pow_succ, coeff_mul_range]
              refine Finset.sum_eq_zero fun i hi => ?_
              rw [Finset.mem_range] at hi
              by_cases hie : i % 2 = 0
              · have hiz : PowerSeries.coeff i (sinSeries ^ (2 * r + 1)) = 0 := by
                  simpa [show 2 * (i / 2) = i from by omega] using
                    coeff_even_sinSeries_odd_pow (i / 2) r
                rw [hiz, zero_mul]
              · conv_lhs => rhs; rw [sinSeries, PowerSeries.coeff_mk, if_neg (by omega)]
                rw [mul_zero]
        rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, hodd_zero j (2 * m + 1) (by omega),
          mul_zero, mul_zero]
      · rw [coshSeries, PowerSeries.coeff_mk, if_neg hke, zero_mul]
    have hd := congr_arg (PowerSeries.coeff (2 * m)) (derivSeries_compSeries sinhSeries hg0)
    rw [coeff_derivSeries, derivSeries_sinhSeries, derivSeries_C_mul, derivSeries_sinSeries] at hd
    have hc := coeff_exp_mul_sin z (2 * m + 1)
    rw [hsplit, map_add, hce, zero_add] at hc
    rw [hc, Nat.factorial_succ, Nat.cast_mul] at hd
    have hne : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfm : (((2 * m).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcc : PowerSeries.coeff (2 * m)
        (compSeries coshSeries g * (PowerSeries.C (z : ℚ) * cosSeries)) =
        (z : ℚ) * PowerSeries.coeff (2 * m) (cosCoshSeries z) := by
      rw [show compSeries coshSeries g * (PowerSeries.C (z : ℚ) * cosSeries) =
        PowerSeries.C (z : ℚ) * cosCoshSeries z from by simp only [cosCoshSeries]; ring,
        PowerSeries.coeff_C_mul]
    rw [hcc] at hd
    field_simp at hd
    linarith
  set F1 := (2 * m).factorial
  set F2 := (2 * m / 3).factorial
  set v1 := padicValNat 2 F1
  set v2 := padicValNat 2 F2
  obtain ⟨u1, hu1⟩ : 2 ^ v1 ∣ F1 := pow_padicValNat_dvd
  obtain ⟨u2, hu2⟩ : 2 ^ v2 ∣ F2 := pow_padicValNat_dvd
  have hu1o : ¬2 ∣ u1 := by
    intro ⟨t, ht⟩
    have hd1 : 2 ^ (v1 + 1) ∣ F1 := ⟨t, by rw [hu1, ht, pow_succ]; ring⟩
    have hle1 : v1 + 1 ≤ v1 :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp hd1
    omega
  have hu2o : ¬2 ∣ u2 := by
    intro ⟨t, ht⟩
    have hd2 : 2 ^ (v2 + 1) ∣ F2 := ⟨t, by rw [hu2, ht, pow_succ]; ring⟩
    have hle2 : v2 + 1 ≤ v2 :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp hd2
    omega
  set val : ℚ := (F2 : ℚ) * PowerSeries.coeff (2 * m) (cosCoshSeries z)
  obtain ⟨hval_int, hval_iff⟩ := cosCoshSeries_dp_parity z hz m
  have hP_eq :
      (expSinPoly (2 * m + 1) z : ℚ) =
        (2 : ℚ) ^ e * (((z * (u1 : ℤ) : ℤ) : ℚ) / (((u2 : ℕ) : ℤ) : ℚ) * val) := by
    have hpw : (2 : ℚ) ^ v1 = (2 : ℚ) ^ e * (2 : ℚ) ^ v2 := by
      rw [← pow_add, show e + v2 = v1 from Nat.sub_add_cancel hle]
    have hF20 : (F2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2v2 : (2 : ℚ) ^ v2 ≠ 0 := pow_ne_zero v2 (by norm_num)
    have hu20 : (u2 : ℚ) ≠ 0 := fun h => hu2o (by
      have : u2 = 0 := Nat.cast_eq_zero.mp h; omega)
    rw [hlink]
    simp only [val]
    have hF1q : (F1 : ℚ) = (2 : ℚ) ^ e * (2 : ℚ) ^ v2 * (u1 : ℚ) := by
      rw [hu1, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpw]
    have hF2q : (F2 : ℚ) = (2 : ℚ) ^ v2 * (u2 : ℚ) := by
      rw [hu2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hF1q, hF2q]; push_cast; field_simp
  set w : ℚ := ((z * (u1 : ℤ) : ℤ) : ℚ) / (((u2 : ℕ) : ℤ) : ℚ) * val
  have hzu1 : ¬(2 : ℤ) ∣ z * (u1 : ℤ) := fun h =>
    (Int.prime_two.dvd_mul.mp h).elim hz (by exact_mod_cast hu1o)
  have hu2z : ¬(2 : ℤ) ∣ ((u2 : ℕ) : ℤ) := by exact_mod_cast hu2o
  have hfac_unit : IsTwoUnit (((z * (u1 : ℤ) : ℤ) : ℚ) / (((u2 : ℕ) : ℤ) : ℚ)) := by
    refine ⟨isTwoInt_of_int_mul hu2z, fun h2 => ?_⟩
    set r : ℚ := ((z * (u1 : ℤ) : ℤ) : ℚ) / (((u2 : ℕ) : ℤ) : ℚ)
    have hmul : r.num * (u2 : ℤ) = z * (u1 : ℤ) * (r.den : ℤ) := by
      have hq : (r.num : ℚ) / (r.den : ℚ) =
          ((z * (u1 : ℤ) : ℤ) : ℚ) / (((u2 : ℕ) : ℤ) : ℚ) := r.num_div_den
      have hd0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hu0 : ((u2 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h => hu2z (h ▸ dvd_zero 2)
      field_simp at hq; rw [mul_comm (r.den : ℚ)] at hq; exact_mod_cast hq
    have hd : (2 : ℤ) ∣ z * (u1 : ℤ) * (r.den : ℤ) := hmul ▸ dvd_mul_of_dvd_left h2 _
    have hrd : ¬(2 : ℤ) ∣ (r.den : ℤ) := by
      have hr2 : IsTwoInt r := isTwoInt_of_int_mul (a := z * (u1 : ℤ)) hu2z
      unfold IsTwoInt at hr2; omega
    exact hzu1 ((Int.prime_two.dvd_mul.mp hd).resolve_right hrd)
  have hw_int : IsTwoInt w := isTwoInt_mul hfac_unit.1 hval_int
  have hdvd_of_twoInt : ∀ (k : ℕ) (r : ℚ), IsTwoInt r →
      (expSinPoly (2 * m + 1) z : ℚ) = (2 : ℚ) ^ k * r →
      (2 : ℤ) ^ k ∣ expSinPoly (2 * m + 1) z := by
    intro k r hr heq
    have hmul : expSinPoly (2 * m + 1) z * (r.den : ℤ) = (2 : ℤ) ^ k * r.num := by
      have hrd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      rw [← r.num_div_den] at heq
      have heq' : (expSinPoly (2 * m + 1) z : ℚ) * (r.den : ℚ) =
          (2 : ℚ) ^ k * (r.num : ℚ) := by field_simp at heq; linarith
      exact_mod_cast heq'
    have hrd2 : ¬(2 : ℤ) ∣ (r.den : ℤ) := by unfold IsTwoInt at hr; omega
    exact prime_pow_dvd_of_dvd_mul_left Nat.prime_two hrd2 k
      ⟨r.num, by rw [mul_comm]; exact hmul⟩
  have hdvd_e : (2 : ℤ) ^ e ∣ expSinPoly (2 * m + 1) z := hdvd_of_twoInt e w hw_int hP_eq
  have hdvd_succ : (2 * m + 1) % 24 ∉ oddExactClasses →
      (2 : ℤ) ^ (e + 1) ∣ expSinPoly (2 * m + 1) z := by
    intro hnm
    have hve : IsTwoEven val :=
      (isTwoInt_or_unit val hval_int).resolve_right (mt hval_iff.mp hnm)
    obtain ⟨r, hr, hwr⟩ := (isTwoEven_iff w).mp (isTwoEven_mul_right hfac_unit.1 hve)
    refine hdvd_of_twoInt (e + 1) r hr ?_
    rw [hP_eq, hwr, pow_succ]; ring
  refine ⟨hdvd_e, ?_, hdvd_succ⟩
  refine ⟨fun ⟨hP0, hPv⟩ => ?_, fun hmem => ?_⟩
  · by_cases hmem : (2 * m + 1) % 24 ∈ oddExactClasses
    · exact hmem
    · exfalso
      have h1 := hdvd_succ hmem
      have : e + 1 ≤ padicValInt 2 (expSinPoly (2 * m + 1) z) :=
        (padicValInt_dvd_iff_le' hP0).mp h1
      omega
  · have hw_unit : IsTwoUnit w := isTwoUnit_mul hfac_unit (hval_iff.mpr hmem)
    obtain ⟨Q, hQ⟩ := hdvd_e
    have hQo : ¬(2 : ℤ) ∣ Q := by
      intro ⟨t, hQt⟩
      subst hQt
      have hmul : (2 : ℤ) ^ e * (2 * t) * (w.den : ℤ) = (2 : ℤ) ^ e * w.num := by
        have hwd : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.den_nz
        have h2e : (2 : ℚ) ^ e ≠ 0 := pow_ne_zero e (by norm_num)
        rw [hQ, ← w.num_div_den] at hP_eq
        have h1 : (2 : ℚ) * (t : ℚ) * (w.den : ℚ) = (w.num : ℚ) := by
          push_cast at hP_eq; field_simp at hP_eq; linarith
        have h2 : (2 : ℤ) * t * (w.den : ℤ) = w.num := by exact_mod_cast h1
        calc (2 : ℤ) ^ e * (2 * t) * (w.den : ℤ)
            = (2 : ℤ) ^ e * (2 * t * (w.den : ℤ)) := by ring
          _ = (2 : ℤ) ^ e * w.num := by rw [h2]
      have hcancel : w.num = 2 * (t * (w.den : ℤ)) := by
        have h2e : (2 : ℤ) ^ e ≠ 0 := pow_ne_zero e (by norm_num)
        exact (mul_left_cancel₀ h2e (by linarith)).symm
      exact hw_unit.2 ⟨t * (w.den : ℤ), hcancel⟩
    rw [hQ]
    exact padicValInt_two_mul_pow_of_odd e hQo

/-- **Complete Odd-Index 2-Adic Valuation Theorem for OEIS A334856**:
for every odd integer `n ≥ 1`, let `e(n) = v_2((n - 1)!) - v_2(⌊(n - 1) / 3⌋!)`. Then:
1. `2^{e(n)} ∣ a(n)` universally;
2. `a(n) ≠ 0 ∧ v_2(a(n)) = e(n)` if and only if `n mod 24 ∈ {1, 5, 7, 9, 11, 13, 19, 21}`;
3. `2^{e(n) + 1} ∣ a(n)` whenever `n mod 24 ∈ {3, 15, 17, 23}`. -/
theorem padicValInt_two_a_odd (n : ℕ) (hn : n % 2 = 1) :
    let e := padicValNat 2 (n - 1).factorial - padicValNat 2 ((n - 1) / 3).factorial
    ((2 : ℤ) ^ e ∣ a n) ∧
      ((a n ≠ 0 ∧ padicValInt 2 (a n) = e) ↔ n % 24 ∈ oddExactClasses) ∧
      (n % 24 ∉ oddExactClasses → (2 : ℤ) ^ (e + 1) ∣ a n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hno : ¬(2 : ℤ) ∣ (n : ℤ) := by omega
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hrel : expSinPoly n (n : ℤ) = (n : ℤ) * a n := a293021_eq_mul_a n (by omega)
  obtain ⟨hd, hiff, hd1⟩ := expSinPoly_odd_two_adic (n : ℤ) hno n hn
  set e := padicValNat 2 (n - 1).factorial - padicValNat 2 ((n - 1) / 3).factorial
  rw [hrel] at hd hiff hd1
  refine ⟨prime_pow_dvd_of_dvd_mul_left Nat.prime_two hno e hd, ?_,
    fun h => prime_pow_dvd_of_dvd_mul_left Nat.prime_two hno (e + 1) (hd1 h)⟩
  rw [← hiff]
  refine ⟨fun ⟨ha0, hav⟩ => ⟨mul_ne_zero hn0 ha0, ?_⟩, fun ⟨hm0, hmv⟩ => ?_⟩
  · rw [padicValInt.mul hn0 ha0, padicValInt.eq_zero_of_not_dvd hno, zero_add, hav]
  · have ha0 : a n ≠ 0 := right_ne_zero_of_mul hm0
    rw [padicValInt.mul hn0 ha0, padicValInt.eq_zero_of_not_dvd hno, zero_add] at hmv
    exact ⟨ha0, hmv⟩

/-- **Complete Odd-Index 2-Adic Valuation Theorem for OEIS A002017**
(`A002017(n) = n! * [x^n] exp(sin(x))`): holds with the identical 12-class mod-24 criterion. -/
theorem padicValInt_two_a002017_odd (n : ℕ) (hn : n % 2 = 1) :
    let e := padicValNat 2 (n - 1).factorial - padicValNat 2 ((n - 1) / 3).factorial
    ((2 : ℤ) ^ e ∣ a002017 n) ∧
      ((a002017 n ≠ 0 ∧ padicValInt 2 (a002017 n) = e) ↔ n % 24 ∈ oddExactClasses) ∧
      (n % 24 ∉ oddExactClasses → (2 : ℤ) ^ (e + 1) ∣ a002017 n) :=
  expSinPoly_odd_two_adic 1 (by omega) n hn

/-- Exact binary-digit closed form on the full progression `n = 6q + 1` (`q ≥ 0`):
`v_2(a(6q + 1)) = v_2((6q)!) - v_2((2q)!) = 4q + s_2(q) - s_2(3q)`. -/
theorem padicValInt_two_a_six_mul_add_one (q : ℕ) :
    a (6 * q + 1) ≠ 0 ∧
      padicValInt 2 (a (6 * q + 1)) =
        padicValNat 2 (6 * q).factorial - padicValNat 2 (2 * q).factorial ∧
      padicValInt 2 (a (6 * q + 1)) + binaryDigitSum (3 * q) =
        4 * q + binaryDigitSum q := by
  have hmem : (6 * q + 1) % 24 ∈ oddExactClasses := by
    have : (6 * q + 1) % 24 = 1 ∨ (6 * q + 1) % 24 = 7 ∨
        (6 * q + 1) % 24 = 13 ∨ (6 * q + 1) % 24 = 19 := by omega
    rcases this with h | h | h | h <;> simp [oddExactClasses, h]
  obtain ⟨_, hiff, _⟩ := padicValInt_two_a_odd (6 * q + 1) (by omega)
  obtain ⟨hne, hv⟩ := hiff.mpr hmem
  simp only [Nat.add_sub_cancel, show 6 * q / 3 = 2 * q from by omega] at hv
  refine ⟨hne, hv, ?_⟩
  have hle := padicValNat_two_fact_ge_third (3 * q)
  simp only [show 2 * (3 * q) = 6 * q from by ring, show 6 * q / 3 = 2 * q from by omega] at hle
  have hds : ∀ k : ℕ, (Nat.digits 2 (2 * k)).sum = (Nat.digits 2 k).sum := by
    intro k
    cases k with
    | zero => simp
    | succ r =>
        rw [Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < 2 * (r + 1)),
          show 2 * (r + 1) % 2 = 0 from by omega,
          show 2 * (r + 1) / 2 = r + 1 from by omega, List.sum_cons, zero_add]
  have hf6 := padicValNat_two_factorial (6 * q)
  have hf2 := padicValNat_two_factorial (2 * q)
  rw [show 6 * q = 2 * (3 * q) from by ring, hds (3 * q),
    show 2 * (3 * q) = 6 * q from by ring] at hf6
  rw [hds q] at hf2
  have hs3 : (Nat.digits 2 (3 * q)).sum ≤ 6 * q := by
    simpa [show 2 * (3 * q) = 6 * q from by ring] using
      le_trans (Nat.digit_sum_le 2 (3 * q)) (by omega : 3 * q ≤ 6 * q)
  have hs1 : (Nat.digits 2 q).sum ≤ 2 * q :=
    le_trans (Nat.digit_sum_le 2 q) (by omega)
  simp only [binaryDigitSum]
  omega

/-- Sharp parity dichotomy between even indices (2-adic slope `1`) and odd indices (2-adic slope
`2/3`, attained across all eight classes `n mod 24 ∈ oddExactClasses`):
- For every even `n ≥ 2`, `n - 1 ≤ v_2(a(n))`, with equality on `n ≡ 2, 6 (mod 12)`.
- For every odd `n ≥ 1` with `a(n) ≠ 0`,
  `3 * v_2(a(n)) + 3 * s_2(n - 1) ≥ 2 * (n - 1)`, and on `n mod 24 ∈ oddExactClasses`,
  `a(n) ≠ 0` and `3 * v_2(a(n)) ≤ 2 * (n - 1) + 3 * s_2(⌊(n - 1) / 3⌋)`. -/
theorem parity_slope_dichotomy :
    (∀ n : ℕ, 2 ≤ n → n % 2 = 0 → n - 1 ≤ padicValInt 2 (a n)) ∧
    (∀ n : ℕ, n % 12 = 2 ∨ n % 12 = 6 → padicValInt 2 (a n) = n - 1) ∧
    (∀ n : ℕ, n % 2 = 1 → a n ≠ 0 →
      2 * (n - 1) ≤ 3 * padicValInt 2 (a n) + 3 * binaryDigitSum (n - 1)) ∧
    (∀ n : ℕ, n % 24 ∈ oddExactClasses →
      a n ≠ 0 ∧
        3 * padicValInt 2 (a n) ≤
          2 * (n - 1) + 3 * binaryDigitSum ((n - 1) / 3)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn he
    obtain ⟨_, hv⟩ := padicValInt_two_a_even n hn he
    rw [hv]
    split_ifs with h4 h10
    · have hn0 : n ≠ 0 := by omega
      have h2 : 2 ≤ padicValNat 2 n :=
        (padicValNat_dvd_iff_le hn0).mp (Nat.dvd_of_mod_eq_zero h4)
      exact_mod_cast (by omega : n - 1 ≤ n - 2 + padicValNat 2 n)
    · omega
    · omega
  · intro n hn
    obtain ⟨_, hv⟩ := padicValInt_two_a_even n (by omega) (by omega)
    rw [hv, if_neg (by omega), if_neg (by omega)]
  · intro n hn ha0
    obtain ⟨hd, _, _⟩ := padicValInt_two_a_odd n hn
    have hge : padicValNat 2 (n - 1).factorial - padicValNat 2 ((n - 1) / 3).factorial ≤
        padicValInt 2 (a n) := (padicValInt_dvd_iff_le' ha0).mp hd
    have hf1 := padicValNat_two_factorial (n - 1)
    have hf2 := padicValNat_two_factorial ((n - 1) / 3)
    simp only [binaryDigitSum]; omega
  · intro n hmem
    have hodd : n % 2 = 1 := by
      simp only [oddExactClasses, Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    obtain ⟨_, hiff, _⟩ := padicValInt_two_a_odd n hodd
    obtain ⟨ha0, hv⟩ := hiff.mpr hmem
    have hle := padicValNat_two_fact_ge_third ((n - 1) / 2)
    rw [show 2 * ((n - 1) / 2) = n - 1 from by omega] at hle
    have hf1 := padicValNat_two_factorial (n - 1)
    have hf2 := padicValNat_two_factorial ((n - 1) / 3)
    have hs2 : (Nat.digits 2 ((n - 1) / 3)).sum ≤ (n - 1) / 3 := Nat.digit_sum_le 2 _
    refine ⟨ha0, ?_⟩
    by_cases hn1 : n = 1
    · subst hn1; rw [hv]; simp [binaryDigitSum]
    · have hns1 : 1 ≤ (Nat.digits 2 (n - 1)).sum := by
        have hpos : 0 < n - 1 := by omega
        have hne : Nat.digits 2 (n - 1) ≠ [] :=
          Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
        have hlast : (Nat.digits 2 (n - 1)).getLast hne ≠ 0 :=
          Nat.getLast_digit_ne_zero 2 (by omega)
        have hmem := List.getLast_mem hne
        exact le_trans (by omega : 1 ≤ (Nat.digits 2 (n - 1)).getLast hne)
          (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem)
      simp only [binaryDigitSum]; omega

/-! ## Section 5. Composite Modulo-`n^4` and Odd-Prime Modulo-`p^{4r+1}` Wieferich Laws -/

private lemma sinBell_even_odd (j m : ℕ) : sinBell (2 * j) (2 * m + 1) = 0 := by
  have hc := coeff_sinSeries_pow (2 * j) (2 * m + 1)
  have hz : PowerSeries.coeff (2 * m + 1) (sinSeries ^ (2 * j)) = 0 := by
    induction j generalizing m with
    | zero => simp [PowerSeries.coeff_one]
    | succ r ihr =>
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 from by ring, pow_succ, coeff_mul_range]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        by_cases hie : i % 2 = 0
        · have h0 := coeff_even_sinSeries_odd_pow (i / 2) r
          rw [show 2 * (i / 2) = i from by omega] at h0
          rw [h0, zero_mul]
        · conv_lhs => rhs; rw [sinSeries, PowerSeries.coeff_mk, if_neg (by omega)]
          rw [mul_zero]
  rw [hz] at hc
  have hfn : (((2 * m + 1).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfk : (((2 * j).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq : (sinBell (2 * j) (2 * m + 1) : ℚ) = 0 := by
    have := (div_eq_zero_iff.mp hc.symm).resolve_right hfn
    exact (mul_eq_zero.mp this).resolve_left hfk
  exact_mod_cast hq

private lemma sinBell_one_even (m : ℕ) : sinBell 1 (2 * m) = 0 := by
  have hc := coeff_sinSeries_pow 1 (2 * m)
  rw [pow_one, sinSeries, PowerSeries.coeff_mk, if_neg (by omega)] at hc
  have hfn : (((2 * m).factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq : (sinBell 1 (2 * m) : ℚ) = 0 := by
    simpa [Nat.factorial_one] using (div_eq_zero_iff.mp hc.symm).resolve_right hfn
  exact_mod_cast hq

private lemma sinBell_one_odd (m : ℕ) : sinBell 1 (2 * m + 1) = (-1 : ℤ) ^ m := by
  have hc := coeff_sinSeries_pow 1 (2 * m + 1)
  rw [pow_one, sinSeries, PowerSeries.coeff_mk, if_pos (by omega),
    show (2 * m + 1) / 2 = m from by omega, Nat.factorial_one, Nat.cast_one, one_mul] at hc
  have hfn : (((2 * m + 1).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq : (sinBell 1 (2 * m + 1) : ℚ) = (-1 : ℚ) ^ m := (div_left_inj' hfn).mp hc.symm
  exact_mod_cast hq

private lemma coeff_sin_scale (c : ℚ) (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (compSeries sinSeries (PowerSeries.C c * PowerSeries.X)) =
      (-1 : ℚ) ^ m * c ^ (2 * m + 1) / (((2 * m + 1).factorial : ℕ) : ℚ) := by
  rw [compSeries, PowerSeries.coeff_mk, Finset.sum_eq_single (2 * m + 1)]
  · rw [sinSeries, PowerSeries.coeff_mk, if_pos (by omega),
      show (2 * m + 1) / 2 = m from by omega, mul_pow, ← map_pow,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl, mul_one]; ring
  · intro k _ hk
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      if_neg (Ne.symm hk), mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

private lemma sin_cos_scale_eq (a : ℕ) :
    let sa := compSeries sinSeries (PowerSeries.C (a : ℚ) * PowerSeries.X)
    let ca := compSeries cosSeries (PowerSeries.C (a : ℚ) * PowerSeries.X)
    let s1 := sinSeries
    let c1 := cosSeries
    compSeries sinSeries (PowerSeries.C ((a + 1 : ℕ) : ℚ) * PowerSeries.X) =
        sa * c1 + ca * s1 ∧
      compSeries cosSeries (PowerSeries.C ((a + 1 : ℕ) : ℚ) * PowerSeries.X) =
        ca * c1 - sa * s1 := by
  set sa := compSeries sinSeries (PowerSeries.C (a : ℚ) * PowerSeries.X)
  set ca := compSeries cosSeries (PowerSeries.C (a : ℚ) * PowerSeries.X)
  set sb := compSeries sinSeries (PowerSeries.C ((a + 1 : ℕ) : ℚ) * PowerSeries.X)
  set cb := compSeries cosSeries (PowerSeries.C ((a + 1 : ℕ) : ℚ) * PowerSeries.X)
  set U := sb - (sa * cosSeries + ca * sinSeries)
  set V := cb - (ca * cosSeries - sa * sinSeries)
  have ha0 : PowerSeries.coeff 0 (PowerSeries.C (a : ℚ) * PowerSeries.X) = 0 := by simp
  have hb0 : PowerSeries.coeff 0 (PowerSeries.C ((a + 1 : ℕ) : ℚ) * PowerSeries.X) = 0 := by simp
  have hdsa : derivSeries sa = PowerSeries.C (a : ℚ) * ca := by
    rw [derivSeries_compSeries _ ha0, derivSeries_sinSeries, derivSeries_C_mul,
      derivSeries_X, mul_one, mul_comm]
  have hdca : derivSeries ca = -(PowerSeries.C (a : ℚ) * sa) := by
    rw [derivSeries_compSeries _ ha0, derivSeries_cosSeries, compSeries_neg,
      derivSeries_C_mul, derivSeries_X, mul_one]; ring
  have hdsb : derivSeries sb = PowerSeries.C ((a + 1 : ℕ) : ℚ) * cb := by
    rw [derivSeries_compSeries _ hb0, derivSeries_sinSeries, derivSeries_C_mul,
      derivSeries_X, mul_one, mul_comm]
  have hdcb : derivSeries cb = -(PowerSeries.C ((a + 1 : ℕ) : ℚ) * sb) := by
    rw [derivSeries_compSeries _ hb0, derivSeries_cosSeries, compSeries_neg,
      derivSeries_C_mul, derivSeries_X, mul_one]; ring
  have hdU : derivSeries U = PowerSeries.C ((a + 1 : ℕ) : ℚ) * V := by
    simp only [U, V]
    rw [derivSeries_sub, hdsb, derivSeries_add, derivSeries_mul, derivSeries_mul,
      hdsa, hdca, derivSeries_sinSeries, derivSeries_cosSeries]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
  have hdV : derivSeries V = -(PowerSeries.C ((a + 1 : ℕ) : ℚ) * U) := by
    simp only [U, V]
    rw [derivSeries_sub, hdcb, derivSeries_sub, derivSeries_mul, derivSeries_mul,
      hdca, hdsa, derivSeries_sinSeries, derivSeries_cosSeries]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
  have hUV : ∀ n : ℕ, PowerSeries.coeff n U = 0 ∧ PowerSeries.coeff n V = 0 := by
    intro n
    induction n with
    | zero =>
        have hs0 : PowerSeries.coeff 0 sa = 0 := by
          rw [coeff_zero_compSeries _ _ ha0, coeff_zero_sinSeries]
        have hc0 : PowerSeries.coeff 0 ca = 1 := by
          rw [coeff_zero_compSeries _ _ ha0, coeff_zero_cosSeries]
        have hsb0 : PowerSeries.coeff 0 sb = 0 := by
          rw [coeff_zero_compSeries _ _ hb0, coeff_zero_sinSeries]
        have hcb0 : PowerSeries.coeff 0 cb = 1 := by
          rw [coeff_zero_compSeries _ _ hb0, coeff_zero_cosSeries]
        refine ⟨?_, ?_⟩
        · rw [map_sub, map_add, coeff_mul_range, coeff_mul_range, Finset.sum_range_one,
            Finset.sum_range_one, Nat.sub_zero, hsb0, hs0, hc0, coeff_zero_cosSeries,
            coeff_zero_sinSeries]; ring
        · rw [map_sub, map_sub, coeff_mul_range, coeff_mul_range, Finset.sum_range_one,
            Finset.sum_range_one, Nat.sub_zero, hcb0, hc0, hs0, coeff_zero_cosSeries,
            coeff_zero_sinSeries]; ring
    | succ m ih =>
        have h1 := congr_arg (PowerSeries.coeff m) hdU
        have h2 := congr_arg (PowerSeries.coeff m) hdV
        rw [coeff_derivSeries, PowerSeries.coeff_C_mul, ih.2, mul_zero] at h1
        rw [coeff_derivSeries, map_neg, PowerSeries.coeff_C_mul, ih.1, mul_zero, neg_zero] at h2
        have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        exact ⟨mul_left_cancel₀ hne (by simpa only [mul_zero] using h1),
          mul_left_cancel₀ hne (by simpa only [mul_zero] using h2)⟩
  have hU0 : U = 0 := PowerSeries.ext fun n => (hUV n).1
  have hV0 : V = 0 := PowerSeries.ext fun n => (hUV n).2
  exact ⟨sub_eq_zero.mp hU0, sub_eq_zero.mp hV0⟩

private lemma sin_cube_and_fifth :
    PowerSeries.C 4 * sinSeries ^ 3 =
        PowerSeries.C 3 * sinSeries -
          compSeries sinSeries (PowerSeries.C 3 * PowerSeries.X) ∧
      PowerSeries.C 16 * sinSeries ^ 5 =
        PowerSeries.C 10 * sinSeries -
          PowerSeries.C 5 * compSeries sinSeries (PowerSeries.C 3 * PowerSeries.X) +
          compSeries sinSeries (PowerSeries.C 5 * PowerSeries.X) := by
  set s := sinSeries
  set c := cosSeries
  have hc2 : c ^ 2 = 1 - s ^ 2 := by rw [← sin_sq_add_cos_sq]; ring
  have h1 := sin_cos_scale_eq 1
  have h2 := sin_cos_scale_eq 2
  have h3 := sin_cos_scale_eq 3
  have h4 := sin_cos_scale_eq 4
  have hs1 : compSeries sinSeries (PowerSeries.C ((1 : ℕ) : ℚ) * PowerSeries.X) = s := by
    simp [s, compSeries_id_right]
  have hc1 : compSeries cosSeries (PowerSeries.C ((1 : ℕ) : ℚ) * PowerSeries.X) = c := by
    simp [c, compSeries_id_right]
  have hs2 : compSeries sinSeries (PowerSeries.C ((2 : ℕ) : ℚ) * PowerSeries.X) =
      PowerSeries.C 2 * s * c := by
    rw [h1.1, hs1, hc1]; simp only [map_ofNat]; ring
  have hc2s : compSeries cosSeries (PowerSeries.C ((2 : ℕ) : ℚ) * PowerSeries.X) =
      1 - PowerSeries.C 2 * s ^ 2 := by
    rw [h1.2, hs1, hc1, show c * c = c ^ 2 from (sq c).symm, hc2]; simp only [map_ofNat]; ring
  have hs3 : compSeries sinSeries (PowerSeries.C 3 * PowerSeries.X) =
      PowerSeries.C 3 * s - PowerSeries.C 4 * s ^ 3 := by
    have h : compSeries sinSeries (PowerSeries.C ((3 : ℕ) : ℚ) * PowerSeries.X) =
      PowerSeries.C 3 * s - PowerSeries.C 4 * s ^ 3 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, h2.1, hs2, hc2s,
        show PowerSeries.C 2 * s * c * c = PowerSeries.C 2 * s * c ^ 2 from by ring, hc2]
      simp only [map_ofNat]; ring
    simpa using h
  have hc3 : compSeries cosSeries (PowerSeries.C ((3 : ℕ) : ℚ) * PowerSeries.X) =
      c * (1 - PowerSeries.C 4 * s ^ 2) := by
    rw [h2.2, hs2, hc2s]; simp only [map_ofNat]; ring
  have hs4 : compSeries sinSeries (PowerSeries.C ((4 : ℕ) : ℚ) * PowerSeries.X) =
      c * (PowerSeries.C 4 * s - PowerSeries.C 8 * s ^ 3) := by
    have := h3.1
    simp only [Nat.cast_ofNat] at hc3 this
    rw [this, hs3, hc3]; simp only [map_ofNat]; ring
  have hc4 : compSeries cosSeries (PowerSeries.C ((4 : ℕ) : ℚ) * PowerSeries.X) =
      1 - PowerSeries.C 8 * s ^ 2 + PowerSeries.C 8 * s ^ 4 := by
    have := h3.2
    simp only [Nat.cast_ofNat] at hc3 this
    rw [this, hs3, hc3, show c * (1 - PowerSeries.C 4 * s ^ 2) * c =
      c ^ 2 * (1 - PowerSeries.C 4 * s ^ 2) from by ring, hc2]
    simp only [map_ofNat]; ring
  have hs5 : compSeries sinSeries (PowerSeries.C 5 * PowerSeries.X) =
      PowerSeries.C 5 * s - PowerSeries.C 20 * s ^ 3 + PowerSeries.C 16 * s ^ 5 := by
    have h : compSeries sinSeries (PowerSeries.C ((5 : ℕ) : ℚ) * PowerSeries.X) =
        PowerSeries.C 5 * s - PowerSeries.C 20 * s ^ 3 + PowerSeries.C 16 * s ^ 5 := by
      rw [show (5 : ℕ) = 4 + 1 from rfl, h4.1, hs4, hc4,
        show c * (PowerSeries.C 4 * s - PowerSeries.C 8 * s ^ 3) * c =
        c ^ 2 * (PowerSeries.C 4 * s - PowerSeries.C 8 * s ^ 3) from by ring, hc2]
      simp only [map_ofNat]; ring
    simpa using h
  refine ⟨by rw [hs3]; ring, by rw [hs3, hs5]; simp only [map_ofNat]; ring⟩

private lemma eight_dvd_three_even_sub_one (m : ℕ) : (8 : ℤ) ∣ (3 : ℤ) ^ (2 * m) - 1 := by
  rw [pow_mul, show (3 : ℤ) ^ 2 = 9 from rfl]
  induction m with
  | zero => simp
  | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨9 * t + 1, by rw [pow_succ', show (9 : ℤ) * 9 ^ k - 1 =
        9 * (9 ^ k - 1) + 8 from by ring, ht]; ring⟩

private lemma sinBell_three_and_five (m : ℕ) :
    sinBell 3 (2 * m + 1) = -(-1 : ℤ) ^ m * (((3 : ℤ) ^ (2 * m) - 1) / 8) ∧
      1920 * sinBell 5 (2 * m + 1) =
        (-1 : ℤ) ^ m * (10 - 5 * (3 : ℤ) ^ (2 * m + 1) + (5 : ℤ) ^ (2 * m + 1)) := by
  obtain ⟨hc3, hc5⟩ := sin_cube_and_fifth
  have hfn : (((2 * m + 1).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsc3 : PowerSeries.coeff (2 * m + 1)
      (compSeries sinSeries (PowerSeries.C 3 * PowerSeries.X)) =
      (-1 : ℚ) ^ m * (3 : ℚ) ^ (2 * m + 1) / (((2 * m + 1).factorial : ℕ) : ℚ) := by
    simpa using coeff_sin_scale 3 m
  have hsc5 : PowerSeries.coeff (2 * m + 1)
      (compSeries sinSeries (PowerSeries.C 5 * PowerSeries.X)) =
      (-1 : ℚ) ^ m * (5 : ℚ) ^ (2 * m + 1) / (((2 * m + 1).factorial : ℕ) : ℚ) := by
    simpa using coeff_sin_scale 5 m
  refine ⟨?_, ?_⟩
  · have h := congr_arg (PowerSeries.coeff (2 * m + 1)) hc3
    rw [PowerSeries.coeff_C_mul, coeff_sinSeries_pow 3 (2 * m + 1), map_sub,
      PowerSeries.coeff_C_mul, hsc3, show sinSeries = sinSeries ^ 1 from (pow_one _).symm,
      coeff_sinSeries_pow 1 (2 * m + 1), sinBell_one_odd] at h
    rw [show ((3 : ℕ).factorial : ℚ) = 6 from rfl,
      show ((1 : ℕ).factorial : ℚ) = 1 from rfl] at h
    field_simp at h
    have hz : 24 * sinBell 3 (2 * m + 1) = (-1 : ℤ) ^ m * (3 - (3 : ℤ) ^ (2 * m + 1)) := by
      have hq : (24 : ℚ) * (sinBell 3 (2 * m + 1) : ℚ) =
          (-1 : ℚ) ^ m * (3 - (3 : ℚ) ^ (2 * m + 1)) := by push_cast at h; linarith
      exact_mod_cast hq
    obtain ⟨t, ht⟩ := eight_dvd_three_even_sub_one m
    rw [ht, Int.mul_ediv_cancel_left _ (by norm_num)]
    have : 24 * sinBell 3 (2 * m + 1) = 24 * (-(-1 : ℤ) ^ m * t) := by
      rw [hz, pow_succ, show (3 : ℤ) - 3 ^ (2 * m) * 3 = -3 * (3 ^ (2 * m) - 1) from by ring,
        ht]; ring
    omega
  · have h := congr_arg (PowerSeries.coeff (2 * m + 1)) hc5
    rw [PowerSeries.coeff_C_mul, coeff_sinSeries_pow 5 (2 * m + 1), map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hsc3, hsc5,
      show sinSeries = sinSeries ^ 1 from (pow_one _).symm,
      coeff_sinSeries_pow 1 (2 * m + 1), sinBell_one_odd] at h
    rw [show ((5 : ℕ).factorial : ℚ) = 120 from by norm_num [Nat.factorial],
      show ((1 : ℕ).factorial : ℚ) = 1 from rfl] at h
    field_simp at h
    have hq : (1920 : ℚ) * (sinBell 5 (2 * m + 1) : ℚ) =
        (-1 : ℚ) ^ m * (10 - 5 * (3 : ℚ) ^ (2 * m + 1) + (5 : ℚ) ^ (2 * m + 1)) := by
      push_cast at h; linarith
    exact_mod_cast hq

private lemma a_odd_decomp (m : ℕ) :
    let n : ℤ := ((2 * m + 1 : ℕ) : ℤ)
    ∃ R : ℤ,
      a (2 * m + 1) =
        (-1 : ℤ) ^ m * (1 - n ^ 2 * (((3 : ℤ) ^ (2 * m) - 1) / 8)) +
          n ^ 4 * sinBell 5 (2 * m + 1) + n ^ 6 * R := by
  have ha := a_eq_sum_sinBell (2 * m + 1) (by omega)
  have hodd :
      ∑ k ∈ Finset.Icc 1 (2 * m + 1),
          sinBell k (2 * m + 1) * ((2 * m + 1 : ℕ) : ℤ) ^ (k - 1) =
        ∑ j ∈ Finset.range (m + 1),
          sinBell (2 * j + 1) (2 * m + 1) * ((2 * m + 1 : ℕ) : ℤ) ^ (2 * j) := by
    have hflt :
        ∑ k ∈ Finset.Icc 1 (2 * m + 1),
            sinBell k (2 * m + 1) * ((2 * m + 1 : ℕ) : ℤ) ^ (k - 1) =
          ∑ k ∈ (Finset.Icc 1 (2 * m + 1)).filter (fun k => k % 2 = 1),
            sinBell k (2 * m + 1) * ((2 * m + 1 : ℕ) : ℤ) ^ (k - 1) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnk => ?_
      have hke : k % 2 = 0 := by
        by_cases h1 : k % 2 = 1
        · exact absurd (Finset.mem_filter.mpr ⟨hk, h1⟩) hnk
        · omega
      rw [show k = 2 * (k / 2) from by omega, sinBell_even_odd, zero_mul]
    rw [hflt]
    symm
    refine Finset.sum_bij (fun j _ => 2 * j + 1) ?_ ?_ ?_ (fun _ _ => by simp)
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
      exact ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hodd] at ha
  have hsb_gt : ∀ k r : ℕ, r < k → sinBell k r = 0 := by
    intro k r hlt
    have hc := coeff_sinSeries_pow k r
    rw [coeff_pow_eq_zero_of_lt coeff_zero_sinSeries hlt] at hc
    have hfr : ((r.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfk : ((k.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hq : (sinBell k r : ℚ) = 0 :=
      (mul_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right hfr)).resolve_left hfk
    exact_mod_cast hq
  obtain ⟨hs3, _⟩ := sinBell_three_and_five m
  set n : ℤ := ((2 * m + 1 : ℕ) : ℤ)
  rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m from by omega) with rfl | rfl | hm2
  · refine ⟨0, ?_⟩
    rw [ha, Finset.sum_range_one, sinBell_one_odd 0, hsb_gt 5 1 (by omega)]
    norm_num
  · refine ⟨0, ?_⟩
    rw [ha, Finset.sum_range_succ, Finset.sum_range_one, sinBell_one_odd 1, hs3,
      hsb_gt 5 3 (by omega)]
    ring
  · refine ⟨∑ j ∈ Finset.Ico 3 (m + 1),
        sinBell (2 * j + 1) (2 * m + 1) * n ^ (2 * j - 6), ?_⟩
    have hsplit : Finset.range (m + 1) = insert 0 (insert 1 (insert 2 (Finset.Ico 3 (m + 1)))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [ha, hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), sinBell_one_odd m, hs3, Finset.mul_sum]
    have htail :
        ∑ j ∈ Finset.Ico 3 (m + 1), sinBell (2 * j + 1) (2 * m + 1) * n ^ (2 * j) =
          ∑ j ∈ Finset.Ico 3 (m + 1),
            n ^ 6 * (sinBell (2 * j + 1) (2 * m + 1) * n ^ (2 * j - 6)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj3 : 3 ≤ j := (Finset.mem_Ico.mp hj).1
      rw [show n ^ (2 * j) = n ^ 6 * n ^ (2 * j - 6) from by rw [← pow_add]; congr 1; omega]
      ring
    rw [htail]; ring

/-- Universal composite modulo-`n^4` congruence for every odd integer `n = 2m + 1 ≥ 1`, and its
modulo-`n^2` corollary (squaring Peter Bala's modulo-`(4k + 1)` and modulo-`(4k + 3)`
congruences). -/
theorem a_odd_mod_fourth_and_sq (m : ℕ) :
    a (2 * m + 1) ≡
        (-1 : ℤ) ^ m *
          (1 - ((2 * m + 1 : ℕ) : ℤ) ^ 2 * (((3 : ℤ) ^ (2 * m) - 1) / 8))
        [ZMOD ((2 * m + 1 : ℕ) : ℤ) ^ 4] ∧
      a (2 * m + 1) ≡ (-1 : ℤ) ^ m [ZMOD ((2 * m + 1 : ℕ) : ℤ) ^ 2] := by
  set n : ℤ := ((2 * m + 1 : ℕ) : ℤ)
  obtain ⟨R, hR⟩ := a_odd_decomp m
  have h4 : a (2 * m + 1) ≡
      (-1 : ℤ) ^ m * (1 - n ^ 2 * (((3 : ℤ) ^ (2 * m) - 1) / 8)) [ZMOD n ^ 4] := by
    rw [Int.modEq_iff_dvd, hR]
    exact ⟨-(sinBell 5 (2 * m + 1) + n ^ 2 * R), by ring⟩
  refine ⟨h4, ?_⟩
  rw [Int.modEq_iff_dvd, hR]
  exact ⟨(-1 : ℤ) ^ m * (((3 : ℤ) ^ (2 * m) - 1) / 8) - n ^ 2 * sinBell 5 (2 * m + 1) -
    n ^ 4 * R, by ring⟩

private lemma fermat_pow_prime_pow {p : ℕ} (hp : p.Prime) (a : ℤ) :
    ∀ r : ℕ, a ^ (p ^ r) ≡ a [ZMOD (p : ℤ)]
  | 0 => by simp [Int.ModEq]
  | r + 1 => by
      have hf : ∀ b : ℤ, b ^ p ≡ b [ZMOD (p : ℤ)] := by
        intro b
        have hnat : ∀ k : ℕ, ((k : ℤ) ^ p) ≡ (k : ℤ) [ZMOD (p : ℤ)] := by
          intro k
          induction k with
          | zero => rw [Nat.cast_zero, zero_pow hp.ne_zero]
          | succ t iht =>
              have hbin : ((t : ℤ) + 1) ^ p ≡ (t : ℤ) ^ p + 1 [ZMOD (p : ℤ)] := by
                rw [add_pow, Int.modEq_iff_dvd]
                have hsplit : Finset.range (p + 1) =
                    insert 0 (insert p (Finset.Ioo 0 p)) := by
                  ext i
                  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
                  have := hp.two_le; omega
                have h0nmem : (0 : ℕ) ∉ insert p (Finset.Ioo 0 p) := by
                  simp [hp.ne_zero.symm]
                have hpnmem : p ∉ Finset.Ioo 0 p := by simp
                rw [hsplit, Finset.sum_insert h0nmem, Finset.sum_insert hpnmem]
                simp only [pow_zero, one_pow, mul_one, Nat.sub_zero, Nat.sub_self,
                  Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
                have hsub : (t : ℤ) ^ p + 1 -
                    (1 + ((t : ℤ) ^ p + ∑ i ∈ Finset.Ioo 0 p,
                      (t : ℤ) ^ i * (Nat.choose p i : ℤ))) =
                    -(∑ i ∈ Finset.Ioo 0 p, (t : ℤ) ^ i * (Nat.choose p i : ℤ)) := by ring
                rw [hsub]
                refine dvd_neg.mpr (Finset.dvd_sum fun i hi => ?_)
                rw [Finset.mem_Ioo] at hi
                exact dvd_mul_of_dvd_right
                  (Int.natCast_dvd_natCast.mpr (prime_dvd_choose hp hi.1.ne' hi.2)) _
              push_cast
              exact hbin.trans (iht.add Int.ModEq.rfl)
        have hmod : b ≡ ((b % (p : ℤ)).toNat : ℤ) [ZMOD (p : ℤ)] := by
          have hnn : 0 ≤ b % (p : ℤ) := Int.emod_nonneg b (by exact_mod_cast hp.ne_zero)
          rw [Int.toNat_of_nonneg hnn, Int.ModEq, Int.emod_emod]
        exact (hmod.pow p).trans ((hnat _).trans hmod.symm)
      rw [pow_succ, pow_mul]
      exact (hf (a ^ p ^ r)).trans (fermat_pow_prime_pow hp a r)

private lemma padicValInt_three_pow_prime_pow_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (r : ℕ) (hr : 1 ≤ r) :
    padicValInt p ((3 : ℤ) ^ (p ^ r - 1) - 1) = padicValInt p ((3 : ℤ) ^ (p - 1) - 1) ∧
      1 ≤ padicValInt p ((3 : ℤ) ^ (p - 1) - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set K : ℕ := ∑ i ∈ Finset.range r, p ^ i
  have hKeq : p ^ r - 1 = (p - 1) * K := by
    induction r with
    | zero => simp [K]
    | succ s ihs =>
        by_cases hs0 : s = 0
        · subst hs0; simp [K]
        · have ih := ihs (by omega)
          simp only [K, Finset.sum_range_succ] at ih ⊢
          have hp1 : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
          zify [hp1, Nat.one_le_pow (s + 1) p hp.pos, hp.pos] at ih ⊢
          rw [pow_succ', show ((p : ℤ) * (p : ℤ) ^ s - 1) =
            (p : ℤ) ^ s * ((p : ℤ) - 1) + ((p : ℤ) ^ s - 1) from by ring, ih]
          ring
  have hKmod : ¬(p : ℤ) ∣ (K : ℤ) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hsum : (K : ℤ) = 1 + (p : ℤ) * ∑ i ∈ Finset.range s, (p : ℤ) ^ i := by
      simp only [K, Finset.sum_range_succ', pow_zero, Nat.cast_add, Nat.cast_one, Nat.cast_sum,
        Nat.cast_pow, Finset.mul_sum]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']
    intro hd
    have h1 : (p : ℤ) ∣ 1 := by
      rw [show (1 : ℤ) = (K : ℤ) - (p : ℤ) * ∑ i ∈ Finset.range s, (p : ℤ) ^ i from
        by linarith]
      exact dvd_sub hd (dvd_mul_right _ _)
    have : p ≤ 1 := Int.le_of_dvd one_pos h1 |> fun h => by exact_mod_cast h
    omega
  have hKpos : 1 ≤ K := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simp only [K, Finset.sum_range_succ', pow_zero]; omega
  set y : ℤ := (3 : ℤ) ^ (p - 1) - 1
  have hy_pos : 0 < y := by
    have : (1 : ℤ) < (3 : ℤ) ^ (p - 1) := one_lt_pow₀ (by norm_num) (by omega)
    omega
  have hyp : (p : ℤ) ∣ y := by
    have hf := fermat_pow_prime_pow hp 3 1
    rw [pow_one, show (3 : ℤ) ^ p = 3 * (3 : ℤ) ^ (p - 1) from by
      conv_lhs => rw [show p = (p - 1) + 1 from by omega, pow_succ']] at hf
    have hd : (p : ℤ) ∣ 3 * y := by
      simpa [y, mul_sub, mul_one] using Int.modEq_iff_dvd.mp hf.symm
    have hnp3 : ¬(p : ℤ) ∣ 3 := fun h => by
      have : p ≤ 3 := by exact_mod_cast Int.le_of_dvd (by norm_num) h
      omega
    exact prime_dvd_of_dvd_mul_left hp hnp3 hd
  have hgeom : (3 : ℤ) ^ (p ^ r - 1) - 1 = y * ∑ j ∈ Finset.range K, (1 + y) ^ j := by
    rw [hKeq, pow_mul, show (3 : ℤ) ^ (p - 1) = 1 + y from by simp [y]]
    have : ∀ m : ℕ, (1 + y) ^ m - 1 = y * ∑ j ∈ Finset.range m, (1 + y) ^ j := by
      intro m
      induction m with
      | zero => simp
      | succ t iht =>
          rw [Finset.sum_range_succ, mul_add, ← iht, pow_succ]; ring
    exact this K
  set G : ℤ := ∑ j ∈ Finset.range K, (1 + y) ^ j
  have hGmod : G ≡ (K : ℤ) [ZMOD (p : ℤ)] := by
    have h1y : 1 + y ≡ 1 [ZMOD (p : ℤ)] := by
      rw [Int.modEq_iff_dvd]; simpa using hyp.neg_right
    have : (K : ℤ) = ∑ _j ∈ Finset.range K, (1 : ℤ) := by simp
    rw [this, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun j _ => Int.modEq_iff_dvd.mp (by simpa using h1y.pow j)
  have hGnd : ¬(p : ℤ) ∣ G := fun hd => hKmod (by
    obtain ⟨a, ha⟩ := hd
    obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp hGmod
    exact ⟨a + b, by linarith⟩)
  have hG0 : G ≠ 0 := fun h => hGnd (h ▸ dvd_zero _)
  refine ⟨?_, (padicValInt_dvd_iff_le' hy_pos.ne').mp (by rwa [pow_one])⟩
  rw [hgeom, padicValInt.mul hy_pos.ne' hG0, padicValInt.eq_zero_of_not_dvd hGnd, add_zero]

/-- **Sharpened Odd-Prime Modulo-`p^{4r+1}` and Base-3 Wieferich Supercongruence (`p ≥ 7`)**:
for every prime `p ≥ 7` and every `r ≥ 1` (writing `q = p^r`, `ε = (-1)^{(q - 1) / 2}`),
1. `a(q) ≡ ε * (1 - p^{2r} * (3^{q - 1} - 1) / 8) (mod p^{4r + 1})`;
2. `a(q) ≡ ε (mod p^{2r + 1})`, and for every `s ≤ 2r + 1`,
   `a(q) ≡ ε (mod p^{2r + s}) ↔ 3^{p - 1} ≡ 1 (mod p^s)` (in particular `mod p^{2r + 2}` holds
   if and only if `p` is a base-3 Wieferich prime);
3. whenever `v_p(3^{p - 1} - 1) ≤ 2r` (including all non-Wieferich and ordinary `v_p = 2`
   base-3 Wieferich primes for every `r ≥ 1`), `a(q) ≠ ε` and
   `v_p(a(q) - ε) = 2r + v_p(3^{p - 1} - 1)`. -/
theorem a_prime_pow_ge_seven {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (r : ℕ) (hr : 1 ≤ r) :
    let q := p ^ r
    let eps : ℤ := (-1 : ℤ) ^ ((q - 1) / 2)
    (a q ≡ eps * (1 - (p : ℤ) ^ (2 * r) * (((3 : ℤ) ^ (q - 1) - 1) / 8))
        [ZMOD (p : ℤ) ^ (4 * r + 1)]) ∧
      (a q ≡ eps [ZMOD (p : ℤ) ^ (2 * r + 1)]) ∧
      (∀ s : ℕ, s ≤ 2 * r + 1 →
        (a q ≡ eps [ZMOD (p : ℤ) ^ (2 * r + s)] ↔
          (3 : ℤ) ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ s])) ∧
      (padicValInt p ((3 : ℤ) ^ (p - 1) - 1) ≤ 2 * r →
        a q ≠ eps ∧
          padicValInt p (a q - eps) = 2 * r + padicValInt p ((3 : ℤ) ^ (p - 1) - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hqo : p ^ r % 2 = 1 := by
    obtain ⟨t, ht⟩ : Odd (p ^ r) := Odd.pow ⟨p / 2, by omega⟩
    omega
  set m := (p ^ r - 1) / 2
  have hqm : p ^ r = 2 * m + 1 := by omega
  have h2m : 2 * m = p ^ r - 1 := by omega
  obtain ⟨R, hR⟩ := a_odd_decomp m
  obtain ⟨_, hs5⟩ := sinBell_three_and_five m
  rw [← hqm] at hR hs5
  rw [h2m] at hR
  have hp_s5 : (p : ℤ) ∣ sinBell 5 (p ^ r) := by
    have hf3 := fermat_pow_prime_pow hp 3 r
    have hf5 := fermat_pow_prime_pow hp 5 r
    have hcomb : (10 : ℤ) - 5 * (3 : ℤ) ^ (p ^ r) + (5 : ℤ) ^ (p ^ r) ≡ 0 [ZMOD (p : ℤ)] := by
      have := ((Int.ModEq.refl (10 : ℤ)).sub ((Int.ModEq.refl (5 : ℤ)).mul hf3)).add hf5
      simpa using this
    have hd1920 : (p : ℤ) ∣ 1920 * sinBell 5 (p ^ r) := by
      rw [hs5]; exact dvd_mul_of_dvd_right (Int.modEq_zero_iff_dvd.mp hcomb) _
    have hnp1920 : ¬(p : ℤ) ∣ 1920 := by
      intro hd
      have hdnat : p ∣ 2 ^ 7 * (3 * 5) := by
        have : p ∣ 1920 := Int.natCast_dvd_natCast.mp hd
        simpa using this
      rcases hp.dvd_mul.mp hdnat with h2 | h35
      · have := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow h2); omega
      · rcases hp.dvd_mul.mp h35 with h3 | h5
        · have := Nat.le_of_dvd (by omega) h3; omega
        · have := Nat.le_of_dvd (by omega) h5; omega
    exact prime_dvd_of_dvd_mul_left hp hnp1920 hd1920
  have hmod4r1 :
      a (p ^ r) ≡ (-1 : ℤ) ^ m *
          (1 - (p : ℤ) ^ (2 * r) * (((3 : ℤ) ^ (p ^ r - 1) - 1) / 8))
        [ZMOD (p : ℤ) ^ (4 * r + 1)] := by
    obtain ⟨u, hu⟩ := hp_s5
    rw [Int.modEq_iff_dvd, hR, hu]
    have hq2 : (((p ^ r : ℕ) : ℤ)) ^ 2 = (p : ℤ) ^ (2 * r) := by
      rw [Nat.cast_pow, ← pow_mul, mul_comm]
    have hq4 : (((p ^ r : ℕ) : ℤ)) ^ 4 * ((p : ℤ) * u) = (p : ℤ) ^ (4 * r + 1) * u := by
      rw [Nat.cast_pow, ← pow_mul, show r * 4 = 4 * r from by ring, pow_succ, mul_assoc]
    have hq6 : (((p ^ r : ℕ) : ℤ)) ^ 6 * R =
        (p : ℤ) ^ (4 * r + 1) * ((p : ℤ) ^ (2 * r - 1) * R) := by
      rw [Nat.cast_pow, ← pow_mul, ← mul_assoc, ← pow_add]; congr 2; omega
    rw [hq2, hq4, hq6]
    exact ⟨-(u + (p : ℤ) ^ (2 * r - 1) * R), by ring⟩
  obtain ⟨hveq, hv1⟩ := padicValInt_three_pow_prime_pow_sub_one hp (by omega) r hr
  set w := padicValInt p ((3 : ℤ) ^ (p - 1) - 1)
  have hy_ne : (3 : ℤ) ^ (p - 1) - 1 ≠ 0 := by
    have : (1 : ℤ) < (3 : ℤ) ^ (p - 1) := one_lt_pow₀ (by norm_num) (by omega)
    omega
  set Q3 : ℤ := ((3 : ℤ) ^ (p ^ r - 1) - 1) / 8
  have hQ3_eq : 8 * Q3 = (3 : ℤ) ^ (p ^ r - 1) - 1 :=
    Int.mul_ediv_cancel' (by rw [← h2m]; exact eight_dvd_three_even_sub_one m)
  have hQ3_ne : Q3 ≠ 0 := by
    intro h0
    have : (1 : ℤ) < (3 : ℤ) ^ (p ^ r - 1) := by
      have : 2 ≤ p ^ r := le_trans (by omega : 2 ≤ p) (Nat.le_self_pow (by omega) p)
      exact one_lt_pow₀ (by norm_num) (by omega)
    rw [h0, mul_zero] at hQ3_eq; omega
  have hQ3_val : padicValInt p Q3 = w := by
    have h8nd : ¬(p : ℤ) ∣ 8 := fun h => by
      have hd : p ∣ 2 ^ 3 := Int.natCast_dvd_natCast.mp h
      have := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow hd); omega
    have hv8 := congr_arg (padicValInt p) hQ3_eq
    rw [padicValInt.mul (by norm_num) hQ3_ne, padicValInt.eq_zero_of_not_dvd h8nd,
      zero_add, hveq] at hv8
    exact hv8
  set eps : ℤ := (-1 : ℤ) ^ m
  obtain ⟨K, hK⟩ := Int.modEq_iff_dvd.mp hmod4r1.symm
  have hdiff : a (p ^ r) - eps =
      (p : ℤ) ^ (2 * r) * (-eps * Q3 + (p : ℤ) ^ (2 * r + 1) * K) := by
    have : a (p ^ r) - eps = -eps * (p : ℤ) ^ (2 * r) * Q3 + (p : ℤ) ^ (4 * r + 1) * K := by
      linarith
    rw [this, show (p : ℤ) ^ (4 * r + 1) = (p : ℤ) ^ (2 * r) * (p : ℤ) ^ (2 * r + 1) from by
      rw [← pow_add]; congr 1; omega]; ring
  have heps_unit : ∀ s : ℕ, (p : ℤ) ^ s ∣ -eps * Q3 ↔ (p : ℤ) ^ s ∣ Q3 := by
    intro s
    rcases neg_one_pow_eq_or ℤ m with h | h <;> simp [eps, h]
  have hs_iff : ∀ s : ℕ, s ≤ 2 * r + 1 →
      (a (p ^ r) ≡ eps [ZMOD (p : ℤ) ^ (2 * r + s)] ↔
        (3 : ℤ) ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ s]) := by
    intro s hs
    have h1 : a (p ^ r) ≡ eps [ZMOD (p : ℤ) ^ (2 * r + s)] ↔ (p : ℤ) ^ s ∣ Q3 := by
      rw [Int.modEq_iff_dvd, show eps - a (p ^ r) = -(a (p ^ r) - eps) from by ring,
        dvd_neg, hdiff, pow_add,
        mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))]
      have htail : (p : ℤ) ^ s ∣ (p : ℤ) ^ (2 * r + 1) * K :=
        dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hs) K
      refine ⟨fun hd => (heps_unit s).mp (by
        have := dvd_sub hd htail; simpa using this),
        fun hd => dvd_add ((heps_unit s).mpr hd) htail⟩
    have h2 : (p : ℤ) ^ s ∣ Q3 ↔ s ≤ w := by
      rw [← hQ3_val]; exact padicValInt_dvd_iff_le' hQ3_ne
    have h3 : (3 : ℤ) ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ s] ↔ s ≤ w := by
      rw [Int.modEq_iff_dvd, show (1 : ℤ) - 3 ^ (p - 1) = -(3 ^ (p - 1) - 1) from by ring,
        dvd_neg]
      exact padicValInt_dvd_iff_le' hy_ne
    exact h1.trans (h2.trans h3.symm)
  have hmod2r1 : a (p ^ r) ≡ eps [ZMOD (p : ℤ) ^ (2 * r + 1)] := by
    refine (hs_iff 1 (by omega)).mpr ?_
    rw [pow_one, Int.modEq_iff_dvd, show (1 : ℤ) - 3 ^ (p - 1) = -(3 ^ (p - 1) - 1) from by ring,
      dvd_neg]
    simpa using (padicValInt_dvd_iff_le' hy_ne).mpr hv1
  refine ⟨hmod4r1, hmod2r1, hs_iff, fun hw_le => ?_⟩
  obtain ⟨U, hU⟩ : (p : ℤ) ^ w ∣ Q3 :=
    (padicValInt_dvd_iff_le' hQ3_ne).mpr (le_of_eq hQ3_val.symm)
  have hUnd : ¬(p : ℤ) ∣ U := by
    intro ⟨t, hUt⟩; subst hUt
    have : (p : ℤ) ^ (w + 1) ∣ Q3 := ⟨t, by rw [hU, pow_succ]; ring⟩
    have := (padicValInt_dvd_iff_le' hQ3_ne).mp this; omega
  have hrem : a (p ^ r) - eps =
      (p : ℤ) ^ (2 * r + w) * (-eps * U + (p : ℤ) ^ (2 * r + 1 - w) * K) := by
    have hsplitp : (p : ℤ) ^ (2 * r + 1) =
        (p : ℤ) ^ w * (p : ℤ) ^ (2 * r + 1 - w) := by
      rw [← pow_add]; congr 1; omega
    rw [hdiff, hU, hsplitp, pow_add (p : ℤ) (2 * r) w]; ring
  set V : ℤ := -eps * U + (p : ℤ) ^ (2 * r + 1 - w) * K
  have hVnd : ¬(p : ℤ) ∣ V := by
    intro hd
    have hpt : (p : ℤ) ∣ (p : ℤ) ^ (2 * r + 1 - w) * K :=
      dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) K
    have heU : (p : ℤ) ∣ -eps * U := by
      have := dvd_sub hd hpt; simpa [V] using this
    have : (p : ℤ) ∣ U := by
      rcases neg_one_pow_eq_or ℤ m with h | h
      · simp only [eps, h, neg_one_mul, dvd_neg] at heU; exact heU
      · simp only [eps, h, neg_neg, one_mul] at heU; exact heU
    exact hUnd this
  have hV0 : V ≠ 0 := fun h => hVnd (h ▸ dvd_zero _)
  have hp0 : (p : ℤ) ^ (2 * r + w) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  refine ⟨fun heq => mul_ne_zero hp0 hV0 (hrem ▸ sub_eq_zero.mpr heq), ?_⟩
  rw [hrem, padicValInt.mul hp0 hV0, padicValInt_prime_pow (p := p),
    padicValInt.eq_zero_of_not_dvd hVnd, add_zero]

/-- Base-3 Wieferich prime enhancement at `p = 11` (`3^{10} - 1 = 59048 = 11^2 * 488`):
for every `r ≥ 1`, `a(11^r) ≡ (-1)^r (mod 11^{2r + 2})` with exact 11-adic valuation `2r + 2`. -/
theorem a_eleven_pow_wieferich (r : ℕ) (hr : 1 ≤ r) :
    a (11 ^ r) ≠ (-1 : ℤ) ^ r ∧
      padicValInt 11 (a (11 ^ r) - (-1 : ℤ) ^ r) = 2 * r + 2 ∧
      a (11 ^ r) ≡ (-1 : ℤ) ^ r [ZMOD (11 : ℤ) ^ (2 * r + 2)] := by
  have hp11 : Nat.Prime 11 := Nat.prime_def_lt'.mpr ⟨by omega, fun m hm1 hm2 hd => by
    rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
      m = 8 ∨ m = 9 ∨ m = 10 from by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega⟩
  have : Fact (Nat.Prime 11) := ⟨hp11⟩
  have heps : (-1 : ℤ) ^ ((11 ^ r - 1) / 2) = (-1 : ℤ) ^ r := by
    have hmod : ∀ k : ℕ, 11 ^ k % 4 = if k % 2 = 0 then 1 else 3 := by
      intro k
      induction k with
      | zero => simp
      | succ s ihs =>
          rw [pow_succ, Nat.mul_mod, ihs]
          by_cases hs : s % 2 = 0
          · rw [if_pos hs, if_neg (by omega)]
          · rw [if_neg hs, if_pos (by omega)]
    have hr4 := hmod r
    by_cases hre : r % 2 = 0
    · rw [if_pos hre] at hr4
      have h1 : Even ((11 ^ r - 1) / 2) := ⟨((11 ^ r - 1) / 2) / 2, by
        have : 11 ^ r % 4 = 1 := hr4; omega⟩
      have h2 : Even r := ⟨r / 2, by omega⟩
      rw [h1.neg_one_pow, h2.neg_one_pow]
    · rw [if_neg hre] at hr4
      have h1 : Odd ((11 ^ r - 1) / 2) := ⟨((11 ^ r - 1) / 2) / 2, by
        generalize 11 ^ r = N at hr4 ⊢; omega⟩
      have h2 : Odd r := ⟨r / 2, by omega⟩
      rw [h1.neg_one_pow, h2.neg_one_pow]
  have hw : padicValInt 11 ((3 : ℤ) ^ (11 - 1) - 1) = 2 := by
    rw [show (3 : ℤ) ^ (11 - 1) - 1 = (11 : ℤ) ^ 2 * 488 from by norm_num,
      padicValInt.mul (by norm_num) (by norm_num),
      show padicValInt 11 ((11 : ℤ) ^ 2) = 2 from padicValInt_prime_pow (p := 11) 2,
      padicValInt.eq_zero_of_not_dvd (by omega), add_zero]
  obtain ⟨_, _, hs_iff, hexact⟩ := a_prime_pow_ge_seven hp11 (by omega) r hr
  obtain ⟨hne, hval⟩ := hexact (by omega)
  rw [heps] at hne hval hs_iff
  rw [hw] at hval
  exact ⟨hne, hval, (hs_iff 2 (by omega)).mpr (by norm_num [Int.ModEq])⟩

/-- **Sharpened Modulo-`5^{4r}` Supercongruence and Exact 5-Adic Valuation for `a(5^r)`**:
for every `r ≥ 1`, `a(5^r) ≡ 1 - 5^{2r} * (3^{5^r - 1} - 1) / 8 (mod 5^{4r})`, `a(5^r) ≠ 1`,
`v_5(a(5^r) - 1) = 2r + 1`, and `a(5^r) ≡ 1 (mod 5^{2r + 1})`. -/
theorem a_five_pow (r : ℕ) (hr : 1 ≤ r) :
    a (5 ^ r) ≡ 1 - (5 : ℤ) ^ (2 * r) * (((3 : ℤ) ^ (5 ^ r - 1) - 1) / 8)
        [ZMOD (5 : ℤ) ^ (4 * r)] ∧
      a (5 ^ r) ≠ 1 ∧
      padicValInt 5 (a (5 ^ r) - 1) = 2 * r + 1 ∧
      a (5 ^ r) ≡ 1 [ZMOD (5 : ℤ) ^ (2 * r + 1)] := by
  have hp5 : Nat.Prime 5 := Nat.prime_def_lt'.mpr ⟨by omega, fun m hm1 hm2 hd => by
    rcases (show m = 2 ∨ m = 3 ∨ m = 4 from by omega) with
      rfl | rfl | rfl <;> omega⟩
  have : Fact (Nat.Prime 5) := ⟨hp5⟩
  have h5all : ∀ k : ℕ, 5 ^ k % 4 = 1 := fun k => by
    induction k with
    | zero => rfl
    | succ s ihs => rw [pow_succ, Nat.mul_mod, ihs]
  have h5mod4 : 5 ^ r % 4 = 1 := h5all r
  set m := (5 ^ r - 1) / 2
  have hm_even : Even m := ⟨m / 2, by omega⟩
  have hmod4 := (a_odd_mod_fourth_and_sq m).1
  have h5r1 : 2 * m + 1 = 5 ^ r := by dsimp only [m]; generalize 5 ^ r = N at h5mod4 ⊢; omega
  have h5r2 : 2 * m = 5 ^ r - 1 := by omega
  rw [h5r1, h5r2,
    hm_even.neg_one_pow, one_mul,
    show (((5 ^ r : ℕ) : ℤ)) ^ 2 = (5 : ℤ) ^ (2 * r) from by
      rw [Nat.cast_pow, ← pow_mul, mul_comm]; rfl,
    show (((5 ^ r : ℕ) : ℤ)) ^ 4 = (5 : ℤ) ^ (4 * r) from by
      rw [Nat.cast_pow, ← pow_mul, mul_comm]; rfl] at hmod4
  obtain ⟨hveq, _⟩ := padicValInt_three_pow_prime_pow_sub_one hp5 (le_refl 5) r hr
  have hw : padicValInt 5 ((3 : ℤ) ^ (5 - 1) - 1) = 1 := by
    rw [show (3 : ℤ) ^ (5 - 1) - 1 = 5 * 16 from by norm_num,
      padicValInt.mul (by norm_num) (by norm_num),
      show padicValInt 5 (5 : ℤ) = 1 from by
        simpa using padicValInt_prime_pow (p := 5) 1,
      padicValInt.eq_zero_of_not_dvd (by omega), add_zero]
  set Q3 : ℤ := ((3 : ℤ) ^ (5 ^ r - 1) - 1) / 8
  have hQ3_eq : 8 * Q3 = (3 : ℤ) ^ (5 ^ r - 1) - 1 :=
    Int.mul_ediv_cancel' (by
      rw [show 5 ^ r - 1 = 2 * m from by omega]; exact eight_dvd_three_even_sub_one m)
  have hQ3_ne : Q3 ≠ 0 := by
    intro h0
    have : (1 : ℤ) < (3 : ℤ) ^ (5 ^ r - 1) := by
      have : 5 ≤ 5 ^ r := Nat.le_self_pow (by omega) 5
      exact one_lt_pow₀ (by norm_num) (by omega)
    rw [h0, mul_zero] at hQ3_eq; omega
  have hQ3_val : padicValInt 5 Q3 = 1 := by
    have hv := congr_arg (padicValInt 5) hQ3_eq
    rw [padicValInt.mul (by norm_num) hQ3_ne, padicValInt.eq_zero_of_not_dvd (by omega),
      zero_add, hveq, hw] at hv
    exact hv
  obtain ⟨U, hU⟩ : (5 : ℤ) ∣ Q3 := by
    simpa using (padicValInt_dvd_iff_le' hQ3_ne).mpr (by omega : 1 ≤ padicValInt 5 Q3)
  have hUnd : ¬(5 : ℤ) ∣ U := by
    intro ⟨t, hUt⟩; subst hUt
    have hd25 : (5 : ℤ) ^ 2 ∣ Q3 := ⟨t, by rw [hU]; ring⟩
    have hle2 : 2 ≤ padicValInt 5 Q3 := (padicValInt_dvd_iff_le' hQ3_ne).mp hd25
    omega
  obtain ⟨K, hK⟩ := Int.modEq_iff_dvd.mp hmod4.symm
  have hrem : a (5 ^ r) - 1 =
      (5 : ℤ) ^ (2 * r + 1) * (-U + (5 : ℤ) ^ (2 * r - 1) * K) := by
    have h1 : a (5 ^ r) - 1 = -(5 : ℤ) ^ (2 * r) * Q3 + (5 : ℤ) ^ (4 * r) * K := by linarith
    rw [h1, hU, show (5 : ℤ) ^ (4 * r) = (5 : ℤ) ^ (2 * r + 1) * (5 : ℤ) ^ (2 * r - 1) from by
      rw [← pow_add]; congr 1; omega, pow_succ]; ring
  set V : ℤ := -U + (5 : ℤ) ^ (2 * r - 1) * K
  have hVnd : ¬(5 : ℤ) ∣ V := fun hd => hUnd (by
    have hp : (5 : ℤ) ∣ (5 : ℤ) ^ (2 * r - 1) * K :=
      dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) K
    have := dvd_sub hp hd
    simpa [V] using this)
  have hV0 : V ≠ 0 := fun h => hVnd (h ▸ dvd_zero _)
  have hp0 : (5 : ℤ) ^ (2 * r + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨hmod4, fun heq => mul_ne_zero hp0 hV0 (hrem ▸ sub_eq_zero.mpr heq), ?_, ?_⟩
  · rw [hrem, padicValInt.mul hp0 hV0,
      show padicValInt 5 ((5 : ℤ) ^ (2 * r + 1)) = 2 * r + 1 from
        padicValInt_prime_pow (p := 5) (2 * r + 1),
      padicValInt.eq_zero_of_not_dvd hVnd, add_zero]
  · rw [Int.modEq_iff_dvd]; exact ⟨-V, by linarith⟩

/-- **Sharpened Modulo-`3^{4r+1}` Supercongruence and Exact 3-Adic Valuation for `a(3^r)`**:
for every `r ≥ 1`, `a(3^r) ≡ (-1)^r * (1 - 3^{2r} * (3^{3^r - 1} - 1) / 8) (mod 3^{4r + 1})`,
`a(3^r) ≠ (-1)^r`, `v_3(a(3^r) - (-1)^r) = 2r`, and `a(3^r) ≡ (-1)^r (mod 3^{2r})`. -/
theorem a_three_pow (r : ℕ) (hr : 1 ≤ r) :
    a (3 ^ r) ≡
        (-1 : ℤ) ^ r * (1 - (3 : ℤ) ^ (2 * r) * (((3 : ℤ) ^ (3 ^ r - 1) - 1) / 8))
        [ZMOD (3 : ℤ) ^ (4 * r + 1)] ∧
      a (3 ^ r) ≠ (-1 : ℤ) ^ r ∧
      padicValInt 3 (a (3 ^ r) - (-1 : ℤ) ^ r) = 2 * r ∧
      a (3 ^ r) ≡ (-1 : ℤ) ^ r [ZMOD (3 : ℤ) ^ (2 * r)] := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have : Fact (Nat.Prime 3) := ⟨hp3⟩
  have h3mod4 : ∀ k : ℕ, 3 ^ k % 4 = if k % 2 = 0 then 1 else 3 := by
    intro k
    induction k with
    | zero => simp
    | succ s ihs =>
        rw [pow_succ, Nat.mul_mod, ihs]
        by_cases hs : s % 2 = 0
        · rw [if_pos hs, if_neg (by omega)]
        · rw [if_neg hs, if_pos (by omega)]
  set m := (3 ^ r - 1) / 2
  have hqm : 3 ^ r = 2 * m + 1 := by
    have h4 := h3mod4 r
    dsimp only [m]
    by_cases h : r % 2 = 0
    · rw [if_pos h] at h4; generalize 3 ^ r = N at h4 ⊢; omega
    · rw [if_neg h] at h4; generalize 3 ^ r = N at h4 ⊢; omega
  have h2m : 2 * m = 3 ^ r - 1 := by omega
  have heps : (-1 : ℤ) ^ m = (-1 : ℤ) ^ r := by
    have hr4 := h3mod4 r
    by_cases hre : r % 2 = 0
    · rw [if_pos hre] at hr4
      have h1 : Even m := ⟨m / 2, by have : 3 ^ r % 4 = 1 := hr4; omega⟩
      have h2 : Even r := ⟨r / 2, by omega⟩
      rw [h1.neg_one_pow, h2.neg_one_pow]
    · rw [if_neg hre] at hr4
      have h1 : Odd m := ⟨m / 2, by have : 3 ^ r % 4 = 3 := hr4; omega⟩
      have h2 : Odd r := ⟨r / 2, by omega⟩
      rw [h1.neg_one_pow, h2.neg_one_pow]
  obtain ⟨R, hR⟩ := a_odd_decomp m
  obtain ⟨_, hs5⟩ := sinBell_three_and_five m
  rw [← hqm, heps] at hR hs5
  rw [h2m] at hR
  have h3_s5 : (3 : ℤ) ∣ sinBell 5 (3 ^ r) := by
    have h5mod9 : ∀ k : ℕ, 1 ≤ k → ((5 : ℤ) ^ (3 ^ k)) ≡ 8 [ZMOD 9] := by
      intro k hk
      induction k with
      | zero => omega
      | succ s ihs =>
          cases s with
          | zero => norm_num [Int.ModEq]
          | succ t =>
              rw [pow_succ, pow_mul]
              exact ((ihs (by omega)).pow 3).trans (by norm_num [Int.ModEq])
    have h3pow9 : (9 : ℤ) ∣ (3 : ℤ) ^ (3 ^ r) := by
      have hge : 2 ≤ 3 ^ r := le_trans (by omega : 2 ≤ 3) (Nat.le_self_pow (by omega) 3)
      rw [show (9 : ℤ) = (3 : ℤ) ^ 2 from by norm_num]
      exact pow_dvd_pow 3 hge
    have h9 : (9 : ℤ) ∣ 10 - 5 * (3 : ℤ) ^ (3 ^ r) + (5 : ℤ) ^ (3 ^ r) := by
      obtain ⟨u, hu⟩ := h3pow9
      obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp (h5mod9 r hr).symm
      exact ⟨2 - 5 * u + v, by linarith⟩
    have hd : (9 : ℤ) ∣ 1920 * sinBell 5 (3 ^ r) := by
      rw [hs5]; exact dvd_mul_of_dvd_right h9 _
    obtain ⟨w, hw⟩ := hd
    have h640 : (3 : ℤ) ∣ 640 * sinBell 5 (3 ^ r) := ⟨w, by linarith⟩
    exact prime_dvd_of_dvd_mul_left Nat.prime_three (by omega) h640
  have hmod4r1 :
      a (3 ^ r) ≡ (-1 : ℤ) ^ r *
          (1 - (3 : ℤ) ^ (2 * r) * (((3 : ℤ) ^ (3 ^ r - 1) - 1) / 8))
        [ZMOD (3 : ℤ) ^ (4 * r + 1)] := by
    obtain ⟨u, hu⟩ := h3_s5
    rw [Int.modEq_iff_dvd, hR, hu,
      show (((3 ^ r : ℕ) : ℤ)) ^ 2 = (3 : ℤ) ^ (2 * r) from by
        rw [Nat.cast_pow, ← pow_mul, mul_comm]; rfl,
      show (((3 ^ r : ℕ) : ℤ)) ^ 4 * ((3 : ℤ) * u) = (3 : ℤ) ^ (4 * r + 1) * u from by
        rw [Nat.cast_pow, ← pow_mul, show 4 * r = r * 4 from by ring, pow_succ]; ring,
      show (((3 ^ r : ℕ) : ℤ)) ^ 6 * R =
        (3 : ℤ) ^ (4 * r + 1) * ((3 : ℤ) ^ (2 * r - 1) * R) from by
        rw [Nat.cast_pow, ← pow_mul, ← mul_assoc, ← pow_add]; congr 2; omega]
    exact ⟨-(u + (3 : ℤ) ^ (2 * r - 1) * R), by ring⟩
  set Q3 : ℤ := ((3 : ℤ) ^ (3 ^ r - 1) - 1) / 8
  have hQ3_eq : 8 * Q3 = (3 : ℤ) ^ (3 ^ r - 1) - 1 :=
    Int.mul_ediv_cancel' (by rw [← h2m]; exact eight_dvd_three_even_sub_one m)
  have hQ3_nd : ¬(3 : ℤ) ∣ Q3 := by
    intro hd
    have h8 : (3 : ℤ) ∣ (3 : ℤ) ^ (3 ^ r - 1) - 1 := hQ3_eq ▸ dvd_mul_of_dvd_right hd 8
    have h3p : (3 : ℤ) ∣ (3 : ℤ) ^ (3 ^ r - 1) := by
      have : 3 ≤ 3 ^ r := Nat.le_self_pow (by omega) 3
      exact dvd_pow_self 3 (by omega)
    have : (3 : ℤ) ∣ 1 := by
      have hsub := dvd_sub h3p h8; simp only [sub_sub_cancel] at hsub; exact hsub
    omega
  obtain ⟨K, hK⟩ := Int.modEq_iff_dvd.mp hmod4r1.symm
  have hrem : a (3 ^ r) - (-1 : ℤ) ^ r =
      (3 : ℤ) ^ (2 * r) * (-(-1 : ℤ) ^ r * Q3 + (3 : ℤ) ^ (2 * r + 1) * K) := by
    have h1 : a (3 ^ r) - (-1 : ℤ) ^ r =
        -(-1 : ℤ) ^ r * (3 : ℤ) ^ (2 * r) * Q3 + (3 : ℤ) ^ (4 * r + 1) * K := by linarith
    rw [h1, show (3 : ℤ) ^ (4 * r + 1) = (3 : ℤ) ^ (2 * r) * (3 : ℤ) ^ (2 * r + 1) from by
      rw [← pow_add]; congr 1; omega]; ring
  set V : ℤ := -(-1 : ℤ) ^ r * Q3 + (3 : ℤ) ^ (2 * r + 1) * K
  have hVnd : ¬(3 : ℤ) ∣ V := fun hd => hQ3_nd (by
    have hp : (3 : ℤ) ∣ (3 : ℤ) ^ (2 * r + 1) * K :=
      dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) K
    have he := dvd_sub hd hp
    simp only [V, add_sub_cancel_right] at he
    rcases neg_one_pow_eq_or ℤ r with h | h
    · simp only [h, neg_one_mul, dvd_neg] at he; exact he
    · simp only [h, neg_neg, one_mul] at he; exact he)
  have hV0 : V ≠ 0 := fun h => hVnd (h ▸ dvd_zero _)
  have hp0 : (3 : ℤ) ^ (2 * r) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨hmod4r1, fun heq => mul_ne_zero hp0 hV0 (hrem ▸ sub_eq_zero.mpr heq), ?_, ?_⟩
  · rw [hrem, padicValInt.mul hp0 hV0,
      show padicValInt 3 ((3 : ℤ) ^ (2 * r)) = 2 * r from
        padicValInt_prime_pow (p := 3) (2 * r),
      padicValInt.eq_zero_of_not_dvd hVnd, add_zero]
  · rw [Int.modEq_iff_dvd]; exact ⟨-V, by linarith⟩

/-- Direct corollary recovering all of Peter Bala's prime-power supercongruences (Sep. 6, 2026):
`a(p^r) ≡ 1 (mod p^{2r + 1})` for primes `p ≡ 1 (mod 4)`, `a(p^r) ≡ (-1)^r (mod p^{2r + 1})`
for primes `p > 3` with `p ≡ 3 (mod 4)`, and `a(3^r) ≡ (-1)^r (mod 3^{2r})`. -/
theorem bala_prime_pow_supercongruences (r : ℕ) (hr : 1 ≤ r) :
    (∀ p : ℕ, p.Prime → p % 4 = 1 → a (p ^ r) ≡ 1 [ZMOD (p : ℤ) ^ (2 * r + 1)]) ∧
      (∀ p : ℕ, p.Prime → 3 < p → p % 4 = 3 →
        a (p ^ r) ≡ (-1 : ℤ) ^ r [ZMOD (p : ℤ) ^ (2 * r + 1)]) ∧
      a (3 ^ r) ≡ (-1 : ℤ) ^ r [ZMOD (3 : ℤ) ^ (2 * r)] := by
  refine ⟨?_, ?_, (a_three_pow r hr).2.2.2⟩
  · intro p hp hp1
    by_cases hp5 : p = 5
    · subst hp5; exact (a_five_pow r hr).2.2.2
    · have hall : ∀ k : ℕ, p ^ k % 4 = 1 := fun k => by
        induction k with
        | zero => rfl
        | succ s ihs => rw [pow_succ, Nat.mul_mod, ihs, hp1]
      have hmod : p ^ r % 4 = 1 := hall r
      have he : Even ((p ^ r - 1) / 2) := ⟨((p ^ r - 1) / 2) / 2, by omega⟩
      have hp7 : 7 ≤ p := by
        have := hp.two_le; omega
      have h := (a_prime_pow_ge_seven hp hp7 r hr).2.1
      rwa [he.neg_one_pow] at h
  · intro p hp hp3 hp4
    have hmod : ∀ k : ℕ, p ^ k % 4 = if k % 2 = 0 then 1 else 3 := by
      intro k
      induction k with
      | zero => simp
      | succ s ihs =>
          rw [pow_succ, Nat.mul_mod, ihs, hp4]
          by_cases hs : s % 2 = 0
          · rw [if_pos hs, if_neg (by omega)]
          · rw [if_neg hs, if_pos (by omega)]
    have heps : (-1 : ℤ) ^ ((p ^ r - 1) / 2) = (-1 : ℤ) ^ r := by
      have hr4 := hmod r
      by_cases hre : r % 2 = 0
      · rw [if_pos hre] at hr4
        have h1 : Even ((p ^ r - 1) / 2) := ⟨((p ^ r - 1) / 2) / 2, by omega⟩
        have h2 : Even r := ⟨r / 2, by omega⟩
        rw [h1.neg_one_pow, h2.neg_one_pow]
      · rw [if_neg hre] at hr4
        have h1 : Odd ((p ^ r - 1) / 2) := ⟨((p ^ r - 1) / 2) / 2, by omega⟩
        have h2 : Odd r := ⟨r / 2, by omega⟩
        rw [h1.neg_one_pow, h2.neg_one_pow]
    have h := (a_prime_pow_ge_seven hp (by omega) r hr).2.1
    rwa [heps] at h

/-- Even-index divisibility `a(2m) ≡ 0 (mod 2m)` (`m ≥ 1`) and odd-prime shift congruence
`a(p + 1) ≡ 1 + (-1)^{(p - 1) / 2} (mod p)` (odd primes `p ≥ 3`; Peter Bala, Sep. 6, 2026). -/
theorem a_even_dvd_and_prime_add_one :
    (∀ m : ℕ, 1 ≤ m → a (2 * m) ≡ 0 [ZMOD ((2 * m : ℕ) : ℤ)]) ∧
      (∀ p : ℕ, p.Prime → 3 ≤ p →
        a (p + 1) ≡ 1 + (-1 : ℤ) ^ ((p - 1) / 2) [ZMOD (p : ℤ)]) := by
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [Int.modEq_zero_iff_dvd, a_eq_sum_sinBell (2 * m) (by omega)]
    have hsplit : Finset.Icc 1 (2 * m) = insert 1 (Finset.Icc 2 (2 * m)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), sinBell_one_even, zero_mul, zero_add]
    exact Finset.dvd_sum fun k hk =>
      dvd_mul_of_dvd_right (dvd_pow_self _ (by have := (Finset.mem_Icc.mp hk).1; omega)) _
  · intro p hp hp3
    have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hsb_gt : ∀ k r : ℕ, r < k → sinBell k r = 0 := by
      intro k r hlt
      have hc := coeff_sinSeries_pow k r
      rw [coeff_pow_eq_zero_of_lt coeff_zero_sinSeries hlt] at hc
      have hfr : ((r.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfk : ((k.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hq : (sinBell k r : ℚ) = 0 :=
        (mul_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right hfr)).resolve_left hfk
      exact_mod_cast hq
    have h1 : a (p + 1) ≡ a002017 (p + 1) [ZMOD (p : ℤ)] := by
      rw [a_eq_sum_sinBell (p + 1) (by omega), a002017, expSinPoly]
      have h0 : Finset.range (p + 2) = insert 0 (Finset.Icc 1 (p + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp), show sinBell 0 (p + 1) = 0 from rfl,
        zero_mul, zero_add]
      have hp1 : ((p + 1 : ℕ) : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
        rw [Int.modEq_iff_dvd]; exact ⟨-1, by push_cast; ring⟩
      rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun k _ => ?_
      have hpk : ((p + 1 : ℕ) : ℤ) ^ (k - 1) ≡ 1 [ZMOD (p : ℤ)] := by
        simpa only [one_pow] using hp1.pow (k - 1)
      have hmk := (Int.ModEq.refl (sinBell k (p + 1))).mul hpk
      rw [mul_one] at hmk
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmk
      exact ⟨t, by rw [one_pow, mul_one]; exact ht⟩
    have h2 : a002017 (p + 1) ≡ a002017 p [ZMOD (p : ℤ)] := by
      have hrec : a002017 (p + 1) =
          ∑ j ∈ Finset.range (p / 2 + 1),
            (-1 : ℤ) ^ j * (Nat.choose p (2 * j) : ℤ) * a002017 (p - 2 * j) := by
        have hd := congr_arg (PowerSeries.coeff p)
          (derivSeries_compSeries expSeries
            (show PowerSeries.coeff 0 (PowerSeries.C ((1 : ℤ) : ℚ) * sinSeries) = 0 from by
              rw [PowerSeries.coeff_C_mul, coeff_zero_sinSeries, mul_zero]))
        rw [coeff_derivSeries, derivSeries_expSeries, derivSeries_C_mul, derivSeries_sinSeries,
          coeff_exp_mul_sin 1 (p + 1)] at hd
        have hrhs : PowerSeries.coeff p
            (compSeries expSeries (PowerSeries.C ((1 : ℤ) : ℚ) * sinSeries) *
              (PowerSeries.C ((1 : ℤ) : ℚ) * cosSeries)) =
            PowerSeries.coeff p
              (cosSeries * compSeries expSeries (PowerSeries.C ((1 : ℤ) : ℚ) * sinSeries)) := by
          congr 1; simp [mul_comm]
        rw [hrhs, coeff_cos_mul_exp_sin 1 p,
          Nat.factorial_succ, Nat.cast_mul] at hd
        have hpq : ((p + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hfp : ((p.factorial : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
        field_simp at hd
        exact_mod_cast hd
      rw [hrec]
      have h0 : Finset.range (p / 2 + 1) = insert 0 (Finset.Ico 1 (p / 2 + 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h0, Finset.sum_insert (by simp)]
      simp only [pow_zero, Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.sub_zero]
      rw [Int.modEq_iff_dvd]
      refine ⟨-(∑ j ∈ Finset.Ico 1 (p / 2 + 1),
          (-1 : ℤ) ^ j * ((Nat.choose p (2 * j) / p : ℕ) : ℤ) * a002017 (p - 2 * j)), ?_⟩
      have htail :
          ∑ j ∈ Finset.Ico 1 (p / 2 + 1),
              (-1 : ℤ) ^ j * (Nat.choose p (2 * j) : ℤ) * a002017 (p - 2 * j) =
            (p : ℤ) * ∑ j ∈ Finset.Ico 1 (p / 2 + 1),
              (-1 : ℤ) ^ j * ((Nat.choose p (2 * j) / p : ℕ) : ℤ) * a002017 (p - 2 * j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have hdvd : p ∣ Nat.choose p (2 * j) := prime_dvd_choose hp (by omega) (by omega)
        have heq : (Nat.choose p (2 * j) : ℤ) =
            (p : ℤ) * ((Nat.choose p (2 * j) / p : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
        rw [heq]; ring
      rw [htail]; ring
    have h3 : a002017 p ≡ 1 + (-1 : ℤ) ^ ((p - 1) / 2) [ZMOD (p : ℤ)] := by
      have hmid : ∀ s : ℕ, 1 ≤ s → s + 1 < p → (p : ℤ) ∣ sinBell (s + 1) p := by
        intro s hs1 hsp
        set Z : ℤ := ∑ i ∈ Finset.range (p + 1),
          (Nat.choose p i : ℤ) * ((s.factorial : ℤ) * sinBell s i) *
            (if (p - i) % 2 = 1 then (-1 : ℤ) ^ ((p - i) / 2) else 0)
        have hZeq : (((s + 1).factorial : ℕ) : ℤ) * sinBell (s + 1) p = Z := by
          have hc := coeff_sinSeries_pow (s + 1) p
          have hfp : ((p.factorial : ℕ) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
          have hlhs : ((p.factorial : ℕ) : ℚ) * PowerSeries.coeff p (sinSeries ^ (s + 1)) =
              (((s + 1).factorial : ℕ) : ℚ) * (sinBell (s + 1) p : ℚ) := by
            rw [hc, mul_div_cancel₀ _ hfp]
          have hrhs : ((p.factorial : ℕ) : ℚ) * PowerSeries.coeff p (sinSeries ^ (s + 1)) =
              (Z : ℚ) := by
            rw [pow_succ, coeff_mul_range, Finset.mul_sum]
            simp only [Z, Int.cast_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.mem_range] at hi
            rw [coeff_sinSeries_pow s i, sinSeries, PowerSeries.coeff_mk]
            split_ifs with hpi
            · have hch : ((p.factorial : ℕ) : ℚ) =
                  ((Nat.choose p i : ℕ) : ℚ) * ((i.factorial : ℕ) : ℚ) *
                    (((p - i).factorial : ℕ) : ℚ) := by
                exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ p)).symm
              have hfi : ((i.factorial : ℕ) : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have hfn : (((p - i).factorial : ℕ) : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              rw [hch]; push_cast; field_simp
            · simp
          exact_mod_cast hlhs.symm.trans hrhs
        have hZdvd : (p : ℤ) ∣ Z := by
          refine Finset.dvd_sum fun i hi => ?_
          rw [Finset.mem_range] at hi
          split_ifs with hpi
          · by_cases his : i < s
            · simp [hsb_gt s i his]
            · have hdvd : (p : ℤ) ∣ (Nat.choose p i : ℤ) :=
                Int.natCast_dvd_natCast.mpr (prime_dvd_choose hp (by omega) (by omega))
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
          · simp
        have hnps : ¬(p : ℤ) ∣ (((s + 1).factorial : ℕ) : ℤ) := fun h => by
          exact not_prime_dvd_factorial hp hsp (Int.natCast_dvd_natCast.mp h)
        exact prime_dvd_of_dvd_mul_left hp hnps (hZeq.symm ▸ hZdvd)
      have hdiag : ∀ n : ℕ, sinBell n n = 1 := by
        intro n
        induction n with
        | zero => rfl
        | succ r ihr =>
            simp only [sinBell]
            rw [Finset.sum_eq_single 0]
            · simpa using ihr
            · intro j hj hj0
              rw [Finset.mem_range] at hj
              simp [hsb_gt r (r - 2 * j) (by omega)]
            · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
      rw [a002017, expSinPoly]
      have hsplit : Finset.range (p + 1) = insert 0 (insert 1 (insert p (Finset.Ioo 1 p))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
      have h0m : (0 : ℕ) ∉ insert 1 (insert p (Finset.Ioo 1 p)) := by simp; omega
      have h1m : (1 : ℕ) ∉ insert p (Finset.Ioo 1 p) := by simp; omega
      have hpm : p ∉ Finset.Ioo 1 p := by simp
      rw [hsplit, Finset.sum_insert h0m, Finset.sum_insert h1m, Finset.sum_insert hpm]
      simp only [one_pow, mul_one, show sinBell 0 p = 0 from by
        obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero; rfl, zero_add, hdiag p]
      have hs1 : sinBell 1 p = (-1 : ℤ) ^ ((p - 1) / 2) := by
        conv_lhs => rw [show p = 2 * ((p - 1) / 2) + 1 from by omega]
        exact sinBell_one_odd _
      rw [hs1, Int.modEq_iff_dvd, show 1 + (-1 : ℤ) ^ ((p - 1) / 2) -
          ((-1 : ℤ) ^ ((p - 1) / 2) + (1 + ∑ k ∈ Finset.Ioo 1 p, sinBell k p)) =
        -(∑ k ∈ Finset.Ioo 1 p, sinBell k p) from by ring]
      refine dvd_neg.mpr (Finset.dvd_sum fun k hk => ?_)
      rw [Finset.mem_Ioo] at hk
      rw [show k = (k - 1) + 1 from by omega]
      exact hmid (k - 1) (by omega) (by omega)
    exact h1.trans (h2.trans h3)

/-! ## Section 6. Combined Resolution of Peter Bala's Conjectures for OEIS A334856 -/

/-- Complete unconditional resolution of Peter Bala's three-part 2-adic valuation conjecture for
OEIS A334856 (Sep. 6, 2026), together with the fourth even branch `8n`, the complete 12-class
mod-24 odd-index 2-adic valuation theorem, and the e.g.f. functional equation. -/
theorem oeis_a334856 :
    (egf = compSeries sinSeries (PowerSeries.X * compSeries expSeries egf)) ∧
      (∀ n : ℕ, a (8 * n + 4) ≠ 0 ∧ padicValInt 2 (a (8 * n + 4)) = 8 * n + 4) ∧
      (∀ n : ℕ, a (8 * n + 2) ≠ 0 ∧ padicValInt 2 (a (8 * n + 2)) = 8 * n + pSeq n) ∧
      (∀ n : ℕ, a (8 * n + 6) ≠ 0 ∧ padicValInt 2 (a (8 * n + 6)) = 8 * n + qSeq n) ∧
      (∀ n : ℕ, 1 ≤ n →
        a (8 * n) ≠ 0 ∧ padicValInt 2 (a (8 * n)) = 8 * n + 1 + padicValNat 2 n) ∧
      (∀ n : ℕ, n % 2 = 1 →
        let e := padicValNat 2 (n - 1).factorial - padicValNat 2 ((n - 1) / 3).factorial
        ((2 : ℤ) ^ e ∣ a n) ∧
          ((a n ≠ 0 ∧ padicValInt 2 (a n) = e) ↔ n % 24 ∈ oddExactClasses)) :=
  ⟨egf_functional_eq.1,
    padicValInt_two_a_eight_mul_add_four,
    padicValInt_two_a_eight_mul_add_two,
    padicValInt_two_a_eight_mul_add_six,
    padicValInt_two_a_eight_mul,
    fun n hn => ⟨(padicValInt_two_a_odd n hn).1, (padicValInt_two_a_odd n hn).2.1⟩⟩

end OeisA334856

end
