module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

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

/-- Coefficient formula for `exp(z * sin(x))`: `n! * [x^n] exp(z * sin(x)) = P_n(z)`. -/
theorem coeff_exp_mul_sin (z : ℤ) (n : ℕ) :
    PowerSeries.coeff n (compSeries expSeries (PowerSeries.C (z : ℚ) * sinSeries)) =
      (expSinPoly n z : ℚ) / ((n.factorial : ℕ) : ℚ) := by
  sorry

/-- Differential recurrence `P_{m + 1}(z) = z * ∑_{j = 0}^{⌊m/2⌋} (-1)^j C(m, 2j) P_{m - 2j}(z)`,
expressed equivalently via `[x^m] (cos(x) * exp(z * sin(x)))`. -/
theorem coeff_cos_mul_exp_sin (z : ℤ) (m : ℕ) :
    PowerSeries.coeff m
        (cosSeries * compSeries expSeries (PowerSeries.C (z : ℚ) * sinSeries)) =
      (∑ j ∈ Finset.range (m / 2 + 1),
          (-1 : ℤ) ^ j * (Nat.choose m (2 * j) : ℤ) * expSinPoly (m - 2 * j) z : ℤ) /
        ((m.factorial : ℕ) : ℚ) := by
  sorry

/-- Polynomial identity `P_n(c * n) = c * n * a_c(n)` for every `c ∈ ℤ` and `n ≥ 1`. -/
theorem expSinPoly_eq_mul_aParam (c : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    expSinPoly n (c * (n : ℤ)) = c * (n : ℤ) * aParam c n := by
  sorry

/-- Relation `A293021(n) = n * a(n)` and `P_n(n) = n * a(n)` for every `n ≥ 1`. -/
theorem a293021_eq_mul_a (n : ℕ) (hn : 1 ≤ n) :
    a293021 n = (n : ℤ) * a n := by
  sorry

/-- Bala's Proposition 1: `a(n) = (n - 1)! * [x^n] exp(n * sin(x))` for every `n ≥ 1`. -/
theorem a_eq_factorial_mul_coeff_exp_sin (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) =
      (((n - 1).factorial : ℕ) : ℚ) *
        PowerSeries.coeff n (compSeries expSeries (PowerSeries.C (n : ℚ) * sinSeries)) := by
  sorry

/-- Expansion `a(n) = ∑_{k = 1}^n S(k, n) * n^{k - 1}` for every `n ≥ 1`. -/
theorem a_eq_sum_sinBell (n : ℕ) (hn : 1 ≤ n) :
    a n = ∑ k ∈ Finset.Icc 1 n, sinBell k n * (n : ℤ) ^ (k - 1) := by
  sorry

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
  sorry

/-- Specialization to OEIS A334856 (`c = 1`): `A(x) = sin(x * exp(A(x)))` holds, uniquely
characterizes `egf`, and `A(x)` is the compositional inverse of `arcsin(x) * exp(-x)`. -/
theorem egf_functional_eq :
    egf = compSeries sinSeries (PowerSeries.X * compSeries expSeries egf) ∧
      (∀ B : PowerSeries ℚ,
        B = compSeries sinSeries (PowerSeries.X * compSeries expSeries B) → B = egf) ∧
      compSeries (arcsinSeries * compSeries expSeries (-PowerSeries.X)) egf =
        PowerSeries.X := by
  sorry

/-- Exact verification of the initial values `a(1)` through `a(10)` of OEIS A334856:
`[1, 2, 8, 48, 376, 3552, 38072, 433664, 4677184, 29762560]`. -/
theorem a_initial_values :
    a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 8 ∧ a 4 = 48 ∧ a 5 = 376 ∧
      a 6 = 3552 ∧ a 7 = 38072 ∧ a 8 = 433664 ∧ a 9 = 4677184 ∧ a 10 = 29762560 := by
  sorry

/-- Central-factorial representation of `P_{2m}(2w)` for all `m ≥ 1` and `w ∈ ℤ`:
`P_{2m}(2w) = (-1)^{m - 1} * 2^{2m} * ∑_{k = 1}^m (-1)^{k - 1} T(2m, 2k) w^{2k}`. -/
theorem expSinPoly_two_mul (m : ℕ) (hm : 1 ≤ m) (w : ℤ) :
    expSinPoly (2 * m) (2 * w) =
      (-1 : ℤ) ^ (m - 1) * (2 : ℤ) ^ (2 * m) *
        ∑ k ∈ Finset.Icc 1 m, (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * w ^ (2 * k) := by
  sorry

/-- Central-factorial formula for `a_c(2m)` (`c ≠ 0`, `m ≥ 1`):
`a_c(2m) = (-1)^{m - 1} * 2^{2m - 1} * ∑_{k = 1}^m (-1)^{k - 1} T(2m, 2k) (c m)^{2k - 1}`. -/
theorem aParam_two_mul (c : ℤ) (hc : c ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    aParam c (2 * m) =
      (-1 : ℤ) ^ (m - 1) * (2 : ℤ) ^ (2 * m - 1) *
        ∑ k ∈ Finset.Icc 1 m,
          (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * (c * (m : ℤ)) ^ (2 * k - 1) := by
  sorry

/-- Central-factorial formula for the even terms `a(2m)` of OEIS A334856 (`m ≥ 1`):
`a(2m) = (-1)^{m - 1} * 2^{2m - 1} * ∑_{k = 1}^m (-1)^{k - 1} T(2m, 2k) m^{2k - 1}`. -/
theorem a_two_mul (m : ℕ) (hm : 1 ≤ m) :
    a (2 * m) =
      (-1 : ℤ) ^ (m - 1) * (2 : ℤ) ^ (2 * m - 1) *
        ∑ k ∈ Finset.Icc 1 m,
          (-1 : ℤ) ^ (k - 1) * (centralFact m k : ℤ) * (m : ℤ) ^ (2 * k - 1) := by
  sorry

/-- Modulo-4 Fibonacci law for the alternating central-factorial row sum:
`∑_{k = 1}^m (-1)^{k - 1} T(2m, 2k) ≡ F_m - F_{m - 1} (mod 4)` for all `m ≥ 1`. -/
theorem altCentralSum_mod_four_fib (m : ℕ) (hm : 1 ≤ m) :
    altCentralSum m ≡ (Nat.fib m : ℤ) - (Nat.fib (m - 1) : ℤ) [ZMOD 4] := by
  sorry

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
  sorry

/-- Complete two-parameter even-index 2-adic valuation theorem: for every nonzero `c ∈ ℤ` and
every `m ≥ 1`, `a_c(2m) ≠ 0` and `v_2(a_c(2m))` equals `2m - 1 + v_2(c m)` when `c m` is even,
`2m` when `c m` is odd and `m ≡ 5 (mod 6)`, and `2m - 1` otherwise. -/
theorem padicValInt_two_aParam_even (c : ℤ) (hc : c ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    aParam c (2 * m) ≠ 0 ∧
      padicValInt 2 (aParam c (2 * m)) =
        if (2 : ℤ) ∣ c * (m : ℤ) then 2 * m - 1 + padicValInt 2 (c * (m : ℤ))
        else if m % 6 = 5 then 2 * m
        else 2 * m - 1 := by
  sorry

/-- Resolution of Peter Bala's first conjecture (Sep. 6, 2026):
`v_2(a(8n + 4)) = 8n + 4` for every `n ≥ 0`. -/
theorem padicValInt_two_a_eight_mul_add_four (n : ℕ) :
    a (8 * n + 4) ≠ 0 ∧ padicValInt 2 (a (8 * n + 4)) = 8 * n + 4 := by
  sorry

/-- Resolution of Peter Bala's second conjecture (Sep. 6, 2026), including `n = 0`:
`v_2(a(8n + 2)) = 8n + p(n)` for every `n ≥ 0`, where `p(n) = 2` if `n ≡ 1 (mod 3)` and
`p(n) = 1` otherwise (`{p(n)}_{n ≥ 1} = [2, 1, 1, 2, 1, 1, ...]`). -/
theorem padicValInt_two_a_eight_mul_add_two (n : ℕ) :
    a (8 * n + 2) ≠ 0 ∧ padicValInt 2 (a (8 * n + 2)) = 8 * n + pSeq n := by
  sorry

/-- Resolution of Peter Bala's third conjecture (Sep. 6, 2026), including `n = 0`:
`v_2(a(8n + 6)) = 8n + q(n)` for every `n ≥ 0`, where `q(n) = 6` if `n ≡ 2 (mod 3)` and
`q(n) = 5` otherwise (`{q(n)}_{n ≥ 1} = [5, 6, 5, 5, 6, 5, ...]`). -/
theorem padicValInt_two_a_eight_mul_add_six (n : ℕ) :
    a (8 * n + 6) ≠ 0 ∧ padicValInt 2 (a (8 * n + 6)) = 8 * n + qSeq n := by
  sorry

/-- Fourth even branch completing all positive even integers:
`v_2(a(8n)) = 8n + 1 + v_2(n)` for every `n ≥ 1`. -/
theorem padicValInt_two_a_eight_mul (n : ℕ) (hn : 1 ≤ n) :
    a (8 * n) ≠ 0 ∧ padicValInt 2 (a (8 * n)) = 8 * n + 1 + padicValNat 2 n := by
  sorry

/-- Complete unified 2-adic valuation of `a(M)` for every positive even integer `M ≥ 2`. -/
theorem padicValInt_two_a_even (M : ℕ) (hM : 2 ≤ M) (heven : M % 2 = 0) :
    a M ≠ 0 ∧
      padicValInt 2 (a M) =
        if M % 4 = 0 then M - 2 + padicValNat 2 M
        else if M % 12 = 10 then M
        else M - 1 := by
  sorry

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
  sorry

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
  sorry

/-- **The 2-Adic Riccati Integrality Theorem**: for every integer `z` and every `n ≥ 0`, the
coefficient `[x^n] u_z(x) = [x^n] (d/dx) log(cos(x) * cosh(z * sin(x)))` is 2-integral. -/
theorem isTwoInt_coeff_riccatiSeries (z : ℤ) (n : ℕ) :
    IsTwoInt (PowerSeries.coeff n (riccatiSeries z)) := by
  sorry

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
  sorry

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
  sorry

/-- **Complete Odd-Index 2-Adic Valuation Theorem for OEIS A002017**
(`A002017(n) = n! * [x^n] exp(sin(x))`): holds with the identical 12-class mod-24 criterion. -/
theorem padicValInt_two_a002017_odd (n : ℕ) (hn : n % 2 = 1) :
    let e := padicValNat 2 (n - 1).factorial - padicValNat 2 ((n - 1) / 3).factorial
    ((2 : ℤ) ^ e ∣ a002017 n) ∧
      ((a002017 n ≠ 0 ∧ padicValInt 2 (a002017 n) = e) ↔ n % 24 ∈ oddExactClasses) ∧
      (n % 24 ∉ oddExactClasses → (2 : ℤ) ^ (e + 1) ∣ a002017 n) := by
  sorry

/-- Exact binary-digit closed form on the full progression `n = 6q + 1` (`q ≥ 0`):
`v_2(a(6q + 1)) = v_2((6q)!) - v_2((2q)!) = 4q + s_2(q) - s_2(3q)`. -/
theorem padicValInt_two_a_six_mul_add_one (q : ℕ) :
    a (6 * q + 1) ≠ 0 ∧
      padicValInt 2 (a (6 * q + 1)) =
        padicValNat 2 (6 * q).factorial - padicValNat 2 (2 * q).factorial ∧
      padicValInt 2 (a (6 * q + 1)) + binaryDigitSum (3 * q) =
        4 * q + binaryDigitSum q := by
  sorry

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
  sorry

/-- Universal composite modulo-`n^4` congruence for every odd integer `n = 2m + 1 ≥ 1`, and its
modulo-`n^2` corollary (squaring Peter Bala's modulo-`(4k + 1)` and modulo-`(4k + 3)`
congruences). -/
theorem a_odd_mod_fourth_and_sq (m : ℕ) :
    a (2 * m + 1) ≡
        (-1 : ℤ) ^ m *
          (1 - ((2 * m + 1 : ℕ) : ℤ) ^ 2 * (((3 : ℤ) ^ (2 * m) - 1) / 8))
        [ZMOD ((2 * m + 1 : ℕ) : ℤ) ^ 4] ∧
      a (2 * m + 1) ≡ (-1 : ℤ) ^ m [ZMOD ((2 * m + 1 : ℕ) : ℤ) ^ 2] := by
  sorry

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
  sorry

/-- Base-3 Wieferich prime enhancement at `p = 11` (`3^{10} - 1 = 59048 = 11^2 * 488`):
for every `r ≥ 1`, `a(11^r) ≡ (-1)^r (mod 11^{2r + 2})` with exact 11-adic valuation `2r + 2`. -/
theorem a_eleven_pow_wieferich (r : ℕ) (hr : 1 ≤ r) :
    a (11 ^ r) ≠ (-1 : ℤ) ^ r ∧
      padicValInt 11 (a (11 ^ r) - (-1 : ℤ) ^ r) = 2 * r + 2 ∧
      a (11 ^ r) ≡ (-1 : ℤ) ^ r [ZMOD (11 : ℤ) ^ (2 * r + 2)] := by
  sorry

/-- **Sharpened Modulo-`5^{4r}` Supercongruence and Exact 5-Adic Valuation for `a(5^r)`**:
for every `r ≥ 1`, `a(5^r) ≡ 1 - 5^{2r} * (3^{5^r - 1} - 1) / 8 (mod 5^{4r})`, `a(5^r) ≠ 1`,
`v_5(a(5^r) - 1) = 2r + 1`, and `a(5^r) ≡ 1 (mod 5^{2r + 1})`. -/
theorem a_five_pow (r : ℕ) (hr : 1 ≤ r) :
    a (5 ^ r) ≡ 1 - (5 : ℤ) ^ (2 * r) * (((3 : ℤ) ^ (5 ^ r - 1) - 1) / 8)
        [ZMOD (5 : ℤ) ^ (4 * r)] ∧
      a (5 ^ r) ≠ 1 ∧
      padicValInt 5 (a (5 ^ r) - 1) = 2 * r + 1 ∧
      a (5 ^ r) ≡ 1 [ZMOD (5 : ℤ) ^ (2 * r + 1)] := by
  sorry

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
  sorry

/-- Direct corollary recovering all of Peter Bala's prime-power supercongruences (Sep. 6, 2026):
`a(p^r) ≡ 1 (mod p^{2r + 1})` for primes `p ≡ 1 (mod 4)`, `a(p^r) ≡ (-1)^r (mod p^{2r + 1})`
for primes `p > 3` with `p ≡ 3 (mod 4)`, and `a(3^r) ≡ (-1)^r (mod 3^{2r})`. -/
theorem bala_prime_pow_supercongruences (r : ℕ) (hr : 1 ≤ r) :
    (∀ p : ℕ, p.Prime → p % 4 = 1 → a (p ^ r) ≡ 1 [ZMOD (p : ℤ) ^ (2 * r + 1)]) ∧
      (∀ p : ℕ, p.Prime → 3 < p → p % 4 = 3 →
        a (p ^ r) ≡ (-1 : ℤ) ^ r [ZMOD (p : ℤ) ^ (2 * r + 1)]) ∧
      a (3 ^ r) ≡ (-1 : ℤ) ^ r [ZMOD (3 : ℤ) ^ (2 * r)] := by
  sorry

/-- Even-index divisibility `a(2m) ≡ 0 (mod 2m)` (`m ≥ 1`) and odd-prime shift congruence
`a(p + 1) ≡ 1 + (-1)^{(p - 1) / 2} (mod p)` (odd primes `p ≥ 3`; Peter Bala, Sep. 6, 2026). -/
theorem a_even_dvd_and_prime_add_one :
    (∀ m : ℕ, 1 ≤ m → a (2 * m) ≡ 0 [ZMOD ((2 * m : ℕ) : ℤ)]) ∧
      (∀ p : ℕ, p.Prime → 3 ≤ p →
        a (p + 1) ≡ 1 + (-1 : ℤ) ^ ((p - 1) / 2) [ZMOD (p : ℤ)]) := by
  sorry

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
          ((a n ≠ 0 ∧ padicValInt 2 (a n) = e) ↔ n % 24 ∈ oddExactClasses)) := by
  sorry

end OeisA334856

end
