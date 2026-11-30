import OMAStatements.S_oeis_a379819
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Polynomial.Monic

-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Upstream proof commit 8b6ea510eb. This version uses the A379819 namespace
-- and adds a cast to rational coefficients.

-- Adapted from @agchua’s A379818 proof in lefttosolve2/open-math-agents.
-- SPDX-License-Identifier: Apache-2.0
namespace A379819Binary

open OMA.S_oeis_a379819

theorem a_eq (n : ℕ) : a n = if _h0 : n = 0 then 1
    else if _h1 : n % 2 = 1 then a (n / 2)
    else a (n / 2) + a (n / 2 - 2 ^ A007814 (n / 2)) + a (n - 2 ^ A007814 (n / 2)) +
      a (A025480 (n / 2 - 1)) := by
  rw [a]

theorem a_odd (n : ℕ) : a (2 * n + 1) = a n := by
  rw [a_eq (2 * n + 1), dif_neg (show ¬ (2 * n + 1 = 0) by omega),
    dif_pos (show (2 * n + 1) % 2 = 1 by omega), show (2 * n + 1) / 2 = n by omega]

theorem a_even (n : ℕ) (hn : 0 < n) : a (2 * n) = a n + a (n - 2 ^ A007814 n) +
    a (2 * n - 2 ^ A007814 n) + a (A025480 (n - 1)) := by
  rw [a_eq (2 * n), dif_neg (show ¬ (2 * n = 0) by omega),
    dif_neg (show ¬ (2 * n % 2 = 1) by omega), show 2 * n / 2 = n by omega]

theorem v_odd_mul (e k : ℕ) : A007814 (2 ^ e * (2 * k + 1)) = e := by
  have h1 : (2 : ℕ) ^ e ≠ 0 := by positivity
  have h2 : 2 * k + 1 ≠ 0 := by omega
  have h3 : ¬ 2 ∣ 2 * k + 1 := by omega
  rw [A007814, padicValNat.mul (p := 2) h1 h2, padicValNat.prime_pow (p := 2) e,
    padicValNat.eq_zero_of_not_dvd h3, add_zero]

theorem A025480_val (e k : ℕ) : A025480 (2 ^ e * (2 * k + 1) - 1) = k := by
  have hq : 0 < 2 ^ e := Nat.two_pow_pos e
  have hpos : 0 < 2 ^ e * (2 * k + 1) := by positivity
  have hs : 2 ^ e * (2 * k + 1) - 1 + 1 = 2 ^ e * (2 * k + 1) := by omega
  have h5 : 2 ^ e * (2 * k + 1) = k * (2 ^ e * 2) + 2 ^ e := by ring
  have h6 : (k + 1) * (2 ^ e * 2) = k * (2 ^ e * 2) + 2 ^ e * 2 := by ring
  rw [A025480, hs, v_odd_mul, pow_succ]
  apply Nat.div_eq_of_lt_le
  · omega
  · omega

/-- The coefficient binomial(p+2, j+1) - binomial(p, j). -/
def c (p j : ℕ) : ℤ := (((Nat.choose (p + 2) (j + 1) : ℕ) : ℤ) - ((Nat.choose p j : ℕ) : ℤ))

theorem c_base : c 0 0 = 1 := by decide

theorem c_zero (p : ℕ) : c (p + 1) 0 = c p 0 + 1 := by
  rw [c, c, zero_add, Nat.choose_one_right, Nat.choose_one_right, Nat.choose_zero_right,
    Nat.choose_zero_right]
  push_cast
  ring

theorem c_succ (p j : ℕ) : c (p + 1) (j + 1) = c p j + c p (j + 1) := by
  rw [c, c, c, show p + 1 + 2 = p + 2 + 1 by ring, Nat.choose_succ_succ' (p + 2) (j + 1),
    Nat.choose_succ_succ' p j]
  push_cast
  ring

theorem c_top (p : ℕ) : c p (p + 1) = 1 := by
  rw [c, show p + 1 + 1 = p + 2 by ring, Nat.choose_self,
    Nat.choose_eq_zero_of_lt (show p < p + 1 by omega), Nat.cast_one, Nat.cast_zero, sub_zero]

theorem comb_step (p : ℕ) (X : ℕ → ℤ) :
    ∑ j ∈ Finset.range (p + 1 + 1), c (p + 1) j * X j =
      ∑ j ∈ Finset.range (p + 1), c p j * X j + X (p + 1) +
        ∑ j ∈ Finset.range (p + 1), c p j * X (j + 1) + X 0 := by
  rw [Finset.sum_range_succ' (fun j => c (p + 1) j * X j) (p + 1)]
  simp only [c_succ, c_zero, add_mul, Finset.sum_add_distrib]
  have h2 : ∑ j ∈ Finset.range (p + 1), c p (j + 1) * X (j + 1) + c p 0 * X 0 =
      ∑ j ∈ Finset.range (p + 1), c p j * X j + X (p + 1) := by
    rw [← Finset.sum_range_succ' (fun j => c p j * X j) (p + 1), Finset.sum_range_succ, c_top,
      one_mul]
  linear_combination h2

theorem key (m : ℕ) : ∀ k : ℕ, (a (2 ^ m * (2 * k + 1)) : ℤ) =
    ∑ j ∈ Finset.range (m + 1), c m j * (a (2 ^ j * k) : ℤ) := by
  induction m with
  | zero =>
    intro k
    simp [a_odd, c_base]
  | succ p ih =>
    intro k
    have hpos : 0 < 2 ^ p * (2 * k + 1) := by positivity
    have hN : 2 ^ (p + 1) * (2 * k + 1) = 2 * (2 ^ p * (2 * k + 1)) := by ring
    have e2 : 2 ^ p * (2 * k + 1) - 2 ^ p = 2 ^ (p + 1) * k := Nat.sub_eq_of_eq_add (by ring)
    have e3 : 2 * (2 ^ p * (2 * k + 1)) - 2 ^ p = 2 ^ p * (2 * (2 * k) + 1) :=
      Nat.sub_eq_of_eq_add (by ring)
    have h4 : ∑ j ∈ Finset.range (p + 1), c p j * (a (2 ^ j * (2 * k)) : ℤ) =
        ∑ j ∈ Finset.range (p + 1), c p j * (a (2 ^ (j + 1) * k) : ℤ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show 2 ^ j * (2 * k) = 2 ^ (j + 1) * k by ring]
    have h5 : (a (2 ^ 0 * k) : ℤ) = a k := by
      rw [pow_zero, one_mul]
    rw [hN, a_even _ hpos, v_odd_mul, A025480_val, e2, e3, Nat.cast_add, Nat.cast_add,
      Nat.cast_add, ih k, ih (2 * k), comb_step p (fun j => (a (2 ^ j * k) : ℤ)), h4]
    linear_combination -h5

end A379819Binary

open OMA.S_oeis_a379819

theorem A379819Binary.binomialTransform (m n : ℕ) :
    b (2 ^ m * (2 * n + 1)) = ∑ j ∈ Finset.range (m + 1),
      ((Nat.choose (m + 2) (j + 1) : ℚ) - (Nat.choose m j : ℚ)) * b (2 ^ j * n) := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (A379819Binary.key m n)
  simpa [A379819Binary.c, b] using h

theorem A379819Binary.b_zero : b 0 = 1 := by
  change (a 0 : ℚ) = 1
  rw [show a 0 = 1 by rw [A379819Binary.a_eq]; simp]
  norm_num

open Polynomial

namespace A379819

noncomputable def falling : ℕ → ℚ[X]
  | 0 => 1
  | k + 1 => (X - C ((k : ℚ) + 1)) * falling k

theorem falling_shift (k : ℕ) :
    (falling (k + 1)).comp (X + 1) = X * falling k := by
  induction k with
  | zero => simp [falling, sub_eq_add_neg]
  | succ k ih =>
    rw [falling, mul_comp, sub_comp, X_comp, C_comp, ih, falling]
    simp only [Nat.cast_succ, map_add, map_one]
    ring

def scale : ℕ → ℚ
  | 0 => 1
  | k + 1 => (((k : ℚ) + 1) * ((k : ℚ) + 2) + 1) * scale k

theorem scale_ne_zero (k : ℕ) : scale k ≠ 0 := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [scale]
    exact mul_ne_zero (by positivity) ih

noncomputable def basis (k : ℕ) : ℚ[X] :=
  C (scale k)⁻¹ * falling k

theorem basis_zero : basis 0 = 1 := by
  simp [basis, scale, falling]

private theorem step_factor (k : ℕ) :
    ((k : ℚ) + 1) * ((k : ℚ) + 2) + 1 ≠ 0 := by positivity

theorem basis_mul_X (k : ℕ) :
    X * basis k = C ((k : ℚ) + 1) * basis k +
      C (((k : ℚ) + 1) * ((k : ℚ) + 2) + 1) * basis (k + 1) := by
  let d : ℚ := ((k : ℚ) + 1) * ((k : ℚ) + 2) + 1
  change _ = _ + C d * basis (k + 1)
  have hd : d ≠ 0 := step_factor k
  have h : d * (d * scale k)⁻¹ = (scale k)⁻¹ := by
    rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hd, mul_one]
  have hf : C d * C ((d * scale k)⁻¹) = C ((scale k)⁻¹) := by
    rw [← map_mul, h]
  simp only [basis, falling, scale]
  change _ = _ + C d * (C ((d * scale k)⁻¹) *
    ((X - C ((k : ℚ) + 1)) * falling k))
  rw [← mul_assoc (C d), hf]
  ring

/-- The odd-index transition multiplied by `X`, so its definition needs no division. -/
noncomputable def oddNumerator (F : ℚ[X]) : ℚ[X] :=
  (X^2 + X + 1) * F.comp (X + 1) - C (F.eval 1) - X^2 * F

theorem oddNumerator_basis_zero : oddNumerator (basis 0) = X * basis 0 := by
  simp [oddNumerator, basis_zero]

theorem basis_eval_one_succ (k : ℕ) : (basis (k + 1)).eval 1 = 0 := by
  have h (j : ℕ) : (falling (j + 1)).eval 1 = 0 := by
    induction j with
    | zero => simp [falling]
    | succ j ih => rw [falling, eval_mul, ih, mul_zero]
  simp [basis, h]

theorem oddNumerator_basis_succ (k : ℕ) :
    oddNumerator (basis (k + 1)) =
      X * (basis k + C ((k : ℚ) + 2) * basis (k + 1)) := by
  let d : ℚ := ((k : ℚ) + 1) * ((k : ℚ) + 2) + 1
  have hd : d ≠ 0 := step_factor k
  have h₁ : basis k = C d * C ((d * scale k)⁻¹) * falling k := by
    rw [← map_mul, mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hd, mul_one, basis]
  have h₂ : (basis (k + 1)).comp (X + 1) =
      C ((d * scale k)⁻¹) * (X * falling k) := by
    rw [basis, mul_comp, C_comp, falling_shift, scale]
  rw [oddNumerator, h₂, basis_eval_one_succ, map_zero, sub_zero, h₁, basis, falling, scale]
  change _ = X * (C d * C ((d * scale k)⁻¹) * falling k +
    C ((k : ℚ) + 2) * (C ((d * scale k)⁻¹) * ((X - C ((k : ℚ) + 1)) * falling k)))
  dsimp [d]
  simp only [map_add, map_mul, map_one, map_ofNat]
  ring

noncomputable def oddTransform (F : ℚ[X]) : ℚ[X] :=
  (oddNumerator F).divX

theorem oddTransform_spec (F : ℚ[X]) : X * oddTransform F = oddNumerator F := by
  have h : (oddNumerator F).coeff 0 = 0 := by
    have hc : (F.comp (X + 1)).eval 0 = F.eval 1 := by
      rw [eval_comp]
      simp
    rw [← coeff_zero_eq_eval_zero] at hc
    simp [oddNumerator, hc]
  simpa [oddTransform, h] using X_mul_divX_add (oddNumerator F)

theorem oddTransform_basis_zero : oddTransform (basis 0) = basis 0 := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℚ))
  rw [oddTransform_spec, oddNumerator_basis_zero]

theorem oddTransform_basis_succ (k : ℕ) :
    oddTransform (basis (k + 1)) = basis k + C ((k : ℚ) + 2) * basis (k + 1) := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℚ))
  rw [oddTransform_spec, oddNumerator_basis_succ]

theorem oddTransform_add (F G : ℚ[X]) :
    oddTransform (F + G) = oddTransform F + oddTransform G := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℚ))
  rw [mul_add, oddTransform_spec, oddTransform_spec, oddTransform_spec]
  simp only [oddNumerator, add_comp, eval_add, map_add]
  ring

theorem oddTransform_C_mul (a : ℚ) (F : ℚ[X]) :
    oddTransform (C a * F) = C a * oddTransform F := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℚ))
  rw [mul_left_comm X, oddTransform_spec, oddTransform_spec]
  simp only [oddNumerator, mul_comp, C_comp, eval_mul, eval_C, map_mul]
  ring

private theorem oddNumerator_X_pow (m : ℕ) :
    oddNumerator (X ^ m) =
      (X + 1) ^ (m + 2) - 1 - X ^ (m + 2) - X * (X + 1) ^ m := by
  simp only [oddNumerator, pow_comp, X_comp, eval_pow, eval_X, one_pow, C_1, pow_add]
  ring

private theorem oddTransform_coeff (m j : ℕ) :
    (oddTransform (X ^ m)).coeff j =
      (Nat.choose (m + 2) (j + 1) : ℚ) -
        (if j = m + 1 then 1 else 0) - (Nat.choose m j : ℚ) := by
  rw [oddTransform, coeff_divX, oddNumerator_X_pow]
  simp [coeff_sub, coeff_X_add_one_pow, coeff_X_mul, coeff_one, coeff_X_pow]

theorem oddTransform_X_pow (m : ℕ) :
    oddTransform (X ^ m) = ∑ j ∈ Finset.range (m + 1),
      C ((Nat.choose (m + 2) (j + 1) : ℚ) - (Nat.choose m j : ℚ)) * X ^ j := by
  ext j
  rw [oddTransform_coeff, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases hj : j < m + 1
  · have hne : j ≠ m + 1 := by omega
    simp [hj, hne]
  · have hb : Nat.choose m j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    by_cases he : j = m + 1
    · subst j
      simp
    · have ha : Nat.choose (m + 2) (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hj, hb, he, ha]

/-- The linear functional sending `X^j` to the sequence at `2^j * n`. -/
noncomputable def seqEval (b : ℕ → ℚ) (n : ℕ) : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum fun j =>
    { toFun := fun a => a * b (2 ^ j * n)
      map_add' := fun a c => add_mul a c _
      map_smul' := by
        intro a c
        simp [smul_eq_mul, mul_assoc] }

theorem seqEval_C_mul_X_pow (b : ℕ → ℚ) (n m : ℕ) (a : ℚ) :
    seqEval b n (C a * X ^ m) = a * b (2 ^ m * n) := by
  rw [C_mul_X_pow_eq_monomial]
  change (monomial m a).sum (fun j x => x * b (2 ^ j * n)) = _
  rw [sum_monomial_index]
  simp

private theorem seqEval_C_mul (b : ℕ → ℚ) (n : ℕ) (a : ℚ) (F : ℚ[X]) :
    seqEval b n (C a * F) = a * seqEval b n F := by
  rw [← Polynomial.smul_eq_C_mul, map_smul]
  rfl

theorem seqEval_even (b : ℕ → ℚ) (n : ℕ) (F : ℚ[X]) :
    seqEval b (2 * n) F = seqEval b n (X * F) := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simp only [mul_add, map_add, hF, hG]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, seqEval_C_mul_X_pow,
      show X * (C a * X ^ m) = C a * X ^ (m + 1) by rw [pow_succ]; ring,
      seqEval_C_mul_X_pow]
    rw [pow_succ, mul_assoc]

theorem seqEval_odd (b : ℕ → ℚ)
    (hb : ∀ m n, b (2 ^ m * (2 * n + 1)) = ∑ j ∈ Finset.range (m + 1),
      ((Nat.choose (m + 2) (j + 1) : ℚ) - (Nat.choose m j : ℚ)) * b (2 ^ j * n))
    (n : ℕ) (F : ℚ[X]) :
    seqEval b (2 * n + 1) F = seqEval b n (oddTransform F) := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simp only [oddTransform_add, map_add, hF, hG]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, seqEval_C_mul_X_pow, oddTransform_C_mul,
      seqEval_C_mul, oddTransform_X_pow, map_sum, hb]
    simp only [seqEval_C_mul_X_pow]

noncomputable def entry (b : ℕ → ℚ) (n k : ℕ) : ℚ :=
  seqEval b n (basis k)

theorem seqEval_zero (b : ℕ → ℚ) (F : ℚ[X]) :
    seqEval b 0 F = b 0 * F.eval 1 := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simp only [map_add, eval_add, mul_add, hF, hG]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, seqEval_C_mul_X_pow]
    simp only [Nat.mul_zero, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    exact mul_comm _ _

theorem entry_zero (b : ℕ → ℚ) (k : ℕ) :
    entry b 0 k = if k = 0 then b 0 else 0 := by
  rw [entry, seqEval_zero]
  cases k with
  | zero => simp [basis_zero]
  | succ k => simp [basis_eval_one_succ]

theorem entry_even (b : ℕ → ℚ) (n k : ℕ) :
    entry b (2 * n) k = ((k : ℚ) + 1) * entry b n k +
      (((k : ℚ) + 1) * ((k : ℚ) + 2) + 1) * entry b n (k + 1) := by
  unfold entry
  rw [seqEval_even, basis_mul_X, map_add, seqEval_C_mul, seqEval_C_mul]

section Odd

variable {b : ℕ → ℚ}
variable (hb : ∀ m n, b (2 ^ m * (2 * n + 1)) = ∑ j ∈ Finset.range (m + 1),
  ((Nat.choose (m + 2) (j + 1) : ℚ) - (Nat.choose m j : ℚ)) * b (2 ^ j * n))

include hb in
theorem entry_odd_zero (n : ℕ) : entry b (2 * n + 1) 0 = entry b n 0 := by
  unfold entry
  rw [seqEval_odd b hb, oddTransform_basis_zero]

include hb in
theorem entry_odd_succ (n k : ℕ) :
    entry b (2 * n + 1) (k + 1) = entry b n k + ((k : ℚ) + 2) * entry b n (k + 1) := by
  unfold entry
  rw [seqEval_odd b hb, oddTransform_basis_succ, map_add, seqEval_C_mul]

include hb in
theorem entry_stirling (hzero : b 0 = 1) (n k : ℕ) :
    entry b (2 ^ n - 1) k = Nat.stirlingSecond (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, Nat.sub_self, entry_zero, hzero]
    cases k with
    | zero => simp [Nat.stirlingSecond_self]
    | succ k => simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ n ih =>
    have hpow : 0 < 2 ^ n := Nat.two_pow_pos _
    rw [show 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 by rw [pow_succ]; omega]
    cases k with
    | zero => rw [entry_odd_zero hb, ih, Nat.stirlingSecond_one_right,
        Nat.stirlingSecond_one_right]
    | succ k =>
      rw [entry_odd_succ hb, ih, ih, Nat.stirlingSecond_succ_succ (n + 1) (k + 1)]
      push_cast
      ring

end Odd

end A379819

open Polynomial

namespace A379819

theorem falling_monic (k : ℕ) : (falling k).Monic := by
  induction k with
  | zero => simp [falling]
  | succ k ih => exact (monic_X_sub_C _).mul ih

theorem falling_natDegree (k : ℕ) : (falling k).natDegree = k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling, natDegree_mul (monic_X_sub_C _).ne_zero (falling_monic k).ne_zero,
      natDegree_X_sub_C, ih]
    omega

theorem scale_basis (k : ℕ) : C (scale k) * basis k = falling k := by
  rw [basis, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (scale_ne_zero k), C_1, one_mul]

def normalization (k : ℕ) : ℚ := ((k : ℚ) + 1) * scale k

theorem normalization_ne_zero (k : ℕ) : normalization k ≠ 0 :=
  mul_ne_zero (by positivity) (scale_ne_zero k)

/-- Candidate monic residual, with its lower-degree term chosen to cancel the
lower-degree part of the odd transform. -/
noncomputable def residualPolynomial : ℕ → ℚ[X]
  | 0 => 1
  | k + 1 => falling (k + 1) - C (scale (k + 1) / normalization k) * residualPolynomial k

theorem oddTransform_sub (F G : ℚ[X]) :
    oddTransform (F - G) = oddTransform F - oddTransform G := by
  have h := oddTransform_add (F-G) G
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem oddTransform_residual (k : ℕ) :
    oddTransform (residualPolynomial k) = C (normalization k) * basis k := by
  induction k with
  | zero =>
    rw [residualPolynomial, ← basis_zero, oddTransform_basis_zero]
    simp [normalization, scale]
  | succ k ih =>
    have hf : oddTransform (falling (k + 1)) =
        C (scale (k + 1)) * (basis k + C ((k : ℚ) + 2) * basis (k + 1)) := by
      rw [← scale_basis (k + 1), oddTransform_C_mul, oddTransform_basis_succ]
    rw [residualPolynomial, oddTransform_sub, hf, oddTransform_C_mul, ih, ← mul_assoc,
      ← map_mul, div_mul_cancel₀ _ (normalization_ne_zero k)]
    simp only [mul_add, add_sub_cancel_left, ← mul_assoc, ← map_mul, normalization, Nat.cast_succ]
    congr 2
    ring

theorem residual_natDegree_le (k : ℕ) : (residualPolynomial k).natDegree ≤ k := by
  induction k with
  | zero => simp [residualPolynomial]
  | succ k ih =>
    rw [residualPolynomial]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [falling_natDegree]
    · exact (natDegree_C_mul_le _ _).trans (ih.trans (Nat.le_succ k))

theorem residual_coeff_top (k : ℕ) : (residualPolynomial k).coeff k = 1 := by
  cases k with
  | zero => simp [residualPolynomial]
  | succ k =>
    rw [residualPolynomial, coeff_sub, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt ((residual_natDegree_le k).trans_lt (Nat.lt_succ_self k)),
      mul_zero, sub_zero]
    simpa only [falling_natDegree] using (falling_monic (k + 1)).coeff_natDegree

section Calibration

variable {b : ℕ → ℚ}
variable (hb : ∀ m n, b (2 ^ m * (2 * n + 1)) = ∑ j ∈ Finset.range (m + 1),
  ((Nat.choose (m + 2) (j + 1) : ℚ) - (Nat.choose m j : ℚ)) * b (2 ^ j * n))

include hb in
theorem eval_residual (n k : ℕ) :
    seqEval b (2 * n + 1) (residualPolynomial k) = normalization k * entry b n k := by
  rw [seqEval_odd b hb, oddTransform_residual, ← Polynomial.smul_eq_C_mul, map_smul]
  rfl

include hb in
theorem eval_calibration (hzero : b 0 = 1) (i k : ℕ) :
    seqEval b (2 ^ (i + 1) - 1) (residualPolynomial k) =
      normalization k * (Nat.stirlingSecond (i + 1) (k + 1) : ℚ) := by
  have hpow : 0 < 2 ^ i := Nat.two_pow_pos _
  rw [show 2 ^ (i + 1) - 1 = 2 * (2 ^ i - 1) + 1 by rw [pow_succ]; omega,
    eval_residual hb, entry_stirling hb hzero]

include hb in
theorem calibration_separates (hzero : b 0 = 1) (k : ℕ) (F : ℚ[X])
    (hdeg : F.natDegree ≤ k)
    (h : ∀ i ≤ k, seqEval b (2 ^ (i + 1) - 1) F = 0) : F = 0 := by
  induction k generalizing F with
  | zero =>
    have heq : F = C (F.coeff 0) := by
      ext j
      cases j with
      | zero => simp
      | succ j => simp [coeff_eq_zero_of_natDegree_lt (show F.natDegree < j + 1 by omega)]
    have he := h 0 (by rfl)
    rw [heq, ← mul_one (C _), ← pow_zero (X : ℚ[X]), seqEval_C_mul_X_pow] at he
    have h1 := eval_calibration hb hzero 0 0
    simp [residualPolynomial, normalization, scale, Nat.stirlingSecond_self] at h1
    have h2 : seqEval b 1 1 = b 1 := by
      simpa using seqEval_C_mul_X_pow b 1 0 1
    rw [h1] at h2
    have hz : F.coeff 0 = 0 := by simpa [← h2] using he
    exact heq.trans (by rw [hz, map_zero])
  | succ k ih =>
    let G := F - C (F.coeff (k + 1)) * residualPolynomial (k + 1)
    have hd : G.natDegree ≤ k := by
      refine natDegree_le_iff_coeff_eq_zero.mpr ?_
      intro j hj
      by_cases he : j = k + 1
      · subst j
        simp [G, coeff_sub, coeff_C_mul, residual_coeff_top]
      · have hh : k + 1 < j := by omega
        simp [G, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hh),
          coeff_eq_zero_of_natDegree_lt ((residual_natDegree_le _).trans_lt hh)]
    have hg : G = 0 := by
      apply ih G hd
      intro i hi
      rw [show G = _ by rfl, map_sub, h i (by omega), ← Polynomial.smul_eq_C_mul, map_smul,
        eval_calibration hb hzero, Nat.stirlingSecond_eq_zero_of_lt (by omega)]
      simp
    have hF : F = C (F.coeff (k + 1)) * residualPolynomial (k + 1) := sub_eq_zero.mp hg
    have ht := h (k + 1) (by rfl)
    rw [hF, ← Polynomial.smul_eq_C_mul, map_smul, eval_calibration hb hzero,
      Nat.stirlingSecond_self, Nat.cast_one, mul_one] at ht
    have hz : F.coeff (k + 1) = 0 :=
      (mul_eq_zero.mp ht).resolve_right (normalization_ne_zero (k + 1))
    rw [hF, hz, map_zero, zero_mul]

include hb in
theorem residual_unique (hzero : b 0 = 1) (k : ℕ) (F : ℚ[X])
    (hdeg : F.natDegree ≤ k) (htop : F.coeff k = 1)
    (hfit : ∀ i < k, seqEval b (2 ^ (i + 1) - 1) F = 0) :
    F = residualPolynomial k := by
  suffices h : F - residualPolynomial k = 0 by exact sub_eq_zero.mp h
  cases k with
  | zero =>
    ext j
    cases j with
    | zero => simp [coeff_sub, htop, residual_coeff_top]
    | succ j =>
      simp [coeff_sub, coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (Nat.zero_lt_succ j)),
        coeff_eq_zero_of_natDegree_lt ((residual_natDegree_le 0).trans_lt (Nat.zero_lt_succ j))]
  | succ k =>
    apply calibration_separates hb hzero k
    · refine natDegree_le_iff_coeff_eq_zero.mpr ?_
      intro j hj
      by_cases he : j = k + 1
      · subst j
        simp [coeff_sub, htop, residual_coeff_top]
      · have hh : k + 1 < j := by omega
        simp [coeff_sub, coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hh),
          coeff_eq_zero_of_natDegree_lt ((residual_natDegree_le _).trans_lt hh)]
    · intro i hi
      rw [map_sub, hfit i (by omega), eval_calibration hb hzero,
        Nat.stirlingSecond_eq_zero_of_lt (by omega)]
      simp

include hb in
theorem existsUnique_residual (hzero : b 0 = 1) (k : ℕ) :
    ∃! F : ℚ[X], F.natDegree ≤ k ∧ F.coeff k = 1 ∧
      ∀ i < k, seqEval b (2 ^ (i + 1) - 1) F = 0 := by
  refine ⟨residualPolynomial k, ⟨residual_natDegree_le k, residual_coeff_top k, ?_⟩, ?_⟩
  · intro i hi
    rw [eval_calibration hb hzero, Nat.stirlingSecond_eq_zero_of_lt (by omega)]
    simp
  · intro F hF
    exact residual_unique hb hzero k F hF.1 hF.2.1 hF.2.2

include hb in
theorem residual_normalization (hzero : b 0 = 1) (k : ℕ) :
    seqEval b (2 * (2 ^ k - 1) + 1) (residualPolynomial k) = normalization k := by
  rw [eval_residual hb, entry_stirling hb hzero, Nat.stirlingSecond_self, Nat.cast_one, mul_one]

include hb in
theorem normalized_residual_eq_entry (hzero : b 0 = 1) (n k : ℕ) :
    seqEval b (2 * n + 1) (residualPolynomial k) /
      seqEval b (2 * (2 ^ k - 1) + 1) (residualPolynomial k) = entry b n k := by
  rw [residual_normalization hb hzero, eval_residual hb, mul_comm (normalization k),
    mul_div_cancel_right₀ _ (normalization_ne_zero k)]

end Calibration

end A379819

open Polynomial

namespace A379819

/-- The coefficients are indexed from zero, corresponding to the source's
indices `j = 1, …, k` with the exponent `j - 1`. -/
def Fits (b : ℕ → ℚ) (k : ℕ) (r : Fin k → ℚ) : Prop :=
  ∀ i : Fin k, b (2 ^ k * (2 ^ (i.val + 1) - 1)) =
    ∑ j : Fin k, r j * b (2 ^ j.val * (2 ^ (i.val + 1) - 1))

def residualValue (b : ℕ → ℚ) (k : ℕ) (r : Fin k → ℚ) (n : ℕ) : ℚ :=
  b (2 ^ k * (2 * n + 1)) - ∑ j : Fin k, r j * b (2 ^ j.val * (2 * n + 1))

noncomputable def fromCoefficients (k : ℕ) (r : Fin k → ℚ) : ℚ[X] :=
  X ^ k - ∑ j : Fin k, C (r j) * X ^ j.val

theorem eval_fromCoefficients (b : ℕ → ℚ) (x k : ℕ) (r : Fin k → ℚ) :
    seqEval b x (fromCoefficients k r) =
      b (2 ^ k * x) - ∑ j : Fin k, r j * b (2 ^ j.val * x) := by
  rw [fromCoefficients, map_sub, map_sum]
  have hp : seqEval b x (X ^ k) = b (2 ^ k * x) := by
    simpa using seqEval_C_mul_X_pow b x k 1
  simp only [hp, seqEval_C_mul_X_pow]

theorem coeff_fromCoefficients (k : ℕ) (r : Fin k → ℚ) (j : ℕ) :
    (fromCoefficients k r).coeff j = if h : j < k then -r ⟨j, h⟩ else if j = k then 1 else 0 := by
  classical
  simp only [fromCoefficients, coeff_sub, coeff_X_pow, finsetSum_coeff,
    coeff_C_mul, mul_ite, mul_one, mul_zero]
  by_cases hj : j < k
  · let i : Fin k := ⟨j, hj⟩
    have hs : (∑ x : Fin k, if j = x.val then r x else 0) = r i := by
      rw [Finset.sum_eq_single i]
      · simp [i]
      · intro x _ hx
        have hne : j ≠ x.val := fun he => hx (Fin.ext he.symm)
        simp [hne]
      · simp
    rw [hs, dif_pos hj, if_neg (by omega : j ≠ k), zero_sub]
  · have he (x : Fin k) : j ≠ x.val := by have := x.isLt; omega
    simp [hj, he]

theorem fromCoefficients_natDegree_le (k : ℕ) (r : Fin k → ℚ) :
    (fromCoefficients k r).natDegree ≤ k := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  simp [coeff_fromCoefficients, show ¬j < k by omega, show j ≠ k by omega]

theorem fromCoefficients_fit {b : ℕ → ℚ} {k : ℕ} {r : Fin k → ℚ}
    (hr : Fits b k r) : ∀ i < k, seqEval b (2 ^ (i + 1) - 1) (fromCoefficients k r) = 0 := by
  intro i hi
  rw [eval_fromCoefficients]
  exact sub_eq_zero.mpr (hr ⟨i, hi⟩)

section Calibration

variable {b : ℕ → ℚ}
variable (hb : ∀ m n, b (2 ^ m * (2 * n + 1)) = ∑ j ∈ Finset.range (m + 1),
  ((Nat.choose (m + 2) (j + 1) : ℚ) - (Nat.choose m j : ℚ)) * b (2 ^ j * n))

include hb in
theorem fitted_polynomial (hzero : b 0 = 1) {k : ℕ} {r : Fin k → ℚ}
    (hr : Fits b k r) : fromCoefficients k r = residualPolynomial k :=
  residual_unique hb hzero k _ (fromCoefficients_natDegree_le k r)
    (by simp [coeff_fromCoefficients]) (fromCoefficients_fit hr)

include hb in
theorem existsUnique_coefficients (hzero : b 0 = 1) (k : ℕ) :
    ∃! r : Fin k → ℚ, Fits b k r := by
  let r : Fin k → ℚ := fun j => -(residualPolynomial k).coeff j.val
  have he : fromCoefficients k r = residualPolynomial k := by
    ext j
    rw [coeff_fromCoefficients]
    by_cases hj : j < k
    · simp [hj, r]
    · by_cases hjk : j = k
      · subst j
        simp [residual_coeff_top]
      · simp [hj, hjk, coeff_eq_zero_of_natDegree_lt
          ((residual_natDegree_le k).trans_lt (show k < j by omega))]
  refine ⟨r, ?_, ?_⟩
  · intro i
    have h := eval_calibration hb hzero i.val k
    rw [← he, eval_fromCoefficients, Nat.stirlingSecond_eq_zero_of_lt (by
      have := i.isLt
      omega), Nat.cast_zero, mul_zero] at h
    exact sub_eq_zero.mp h
  · intro other hother
    funext i
    have h := congrArg (fun p : ℚ[X] => p.coeff i.val) (fitted_polynomial hb hzero hother)
    simpa [coeff_fromCoefficients, i.isLt, r, neg_eq_iff_eq_neg] using h

include hb in
theorem residualValue_eq (hzero : b 0 = 1) {k : ℕ} {r : Fin k → ℚ} (hr : Fits b k r)
    (n : ℕ) : residualValue b k r n = normalization k * entry b n k := by
  rw [← eval_residual hb, ← fitted_polynomial hb hzero hr, eval_fromCoefficients]
  rfl

end Calibration

end A379819

namespace A379819

open OMA.S_oeis_a379819

private theorem weight_even (n : ℕ) : weight (2 * n) = weight n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [weight, if_neg (by omega), show 2 * n / 2 = n by omega,
      show 2 * n % 2 = 0 by omega, Nat.add_zero]

private theorem weight_odd (n : ℕ) : weight (2 * n + 1) = weight n + 1 := by
  rw [weight, if_neg (by omega), show (2 * n + 1) / 2 = n by omega,
    show (2 * n + 1) % 2 = 1 by omega]

private theorem edge_even (n : ℕ) (hn : 0 < n) : edge (2 * n) = (weight n + 1) * edge n := by
  rw [edge, if_neg (by omega), if_neg (by omega), show 2 * n / 2 = n by omega]

private theorem edge_odd (n : ℕ) : edge (2 * n + 1) = edge n := by
  rw [edge, if_neg (by omega), if_pos (by omega), show (2 * n + 1) / 2 = n by omega]

private theorem c_zero (n : ℕ) : c n 0 = edge n := by
  by_cases hn : n = 0
  · subst n
    rw [c, edge]
    simp
  · rw [c, if_neg hn, if_pos rfl]

private theorem c_odd (n j : ℕ) (hj : 0 < j) :
    c (2 * n + 1) j = c n j + ((weight n : ℚ) - j + 2) * c n (j - 1) := by
  rw [c, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (2 * n + 1) / 2 = n by omega]

private theorem c_even (n j : ℕ) (hn : 0 < n) (hj : 0 < j) :
    c (2 * n) j = ((weight n : ℚ) - j + 1) *
      (c n j + ((weight n : ℚ) - j + 2) * c n (j - 1)) +
      if j ≤ weight n then c n (j - 1) else 0 := by
  rw [c, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show 2 * n / 2 = n by omega]

private theorem entry_above_weight (n k : ℕ) (hk : weight n < k) : entry b n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [entry_zero, if_neg (by omega)]
    · let h := n / 2
      have hh : h < n := by dsimp [h]; omega
      by_cases he : n % 2 = 0
      · have hr : n = 2 * h := by dsimp [h]; omega
        rw [hr, weight_even] at hk
        rw [hr, entry_even, ih h hh k hk, ih h hh (k + 1) (by omega)]
        ring
      · have hr : n = 2 * h + 1 := by dsimp [h]; omega
        rw [hr, weight_odd] at hk
        cases k with
        | zero => omega
        | succ k =>
          rw [hr, entry_odd_succ A379819Binary.binomialTransform, ih h hh k (by omega),
            ih h hh (k + 1) (by omega)]
          ring

private theorem entry_edge (n : ℕ) : entry b n (weight n) = edge n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      have hw : weight 0 = 0 := by rw [weight]; simp
      have he : edge 0 = 1 := by rw [edge]; simp
      rw [hw, entry_zero, if_pos rfl, A379819Binary.b_zero, he]
      norm_num
    · let h := n / 2
      have hh : h < n := by dsimp [h]; omega
      by_cases he : n % 2 = 0
      · have hr : n = 2 * h := by dsimp [h]; omega
        rw [hr, weight_even, entry_even, entry_above_weight h (weight h + 1) (by omega), ih h hh,
          edge_even h (by omega)]
        push_cast
        ring
      · have hr : n = 2 * h + 1 := by dsimp [h]; omega
        rw [hr, weight_odd, entry_odd_succ A379819Binary.binomialTransform,
          entry_above_weight h (weight h + 1) (by omega), ih h hh, edge_odd]
        ring

/-- The complementary index converts the source recurrence into the two
polynomial transitions, including zeros beyond the end of a row. -/
theorem source_row (n j : ℕ) :
    c n j = if j ≤ weight n then entry b n (weight n - j) else 0 := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases hj : j = 0
    · subst j
      rw [c_zero, if_pos (Nat.zero_le _), Nat.sub_zero, entry_edge]
    by_cases hn : n = 0
    · subst n
      have hw : weight 0 = 0 := by rw [weight]; simp
      rw [hw, if_neg (by omega), c, if_pos rfl, if_neg hj]
    let h := n / 2
    have hh : h < n := by dsimp [h]; omega
    have ci (i : ℕ) := ih h hh i
    by_cases he : n % 2 = 0
    · have hr : n = 2 * h := by dsimp [h]; omega
      rw [hr, weight_even, c_even h j (by omega) (by omega), ci j, ci (j - 1)]
      by_cases hw : j ≤ weight h
      · rw [if_pos hw, if_pos (by omega : j - 1 ≤ weight h), if_pos hw,
          show weight h - (j - 1) = weight h - j + 1 by omega, entry_even,
          Nat.cast_sub hw]
        simp only [if_pos hw]
        ring
      · rw [if_neg hw, if_neg hw, if_neg hw]
        by_cases hs : j - 1 ≤ weight h
        · have hjw : j = weight h + 1 := by omega
          simp [hjw]
        · simp [hs]
    · have hr : n = 2 * h + 1 := by dsimp [h]; omega
      rw [hr, weight_odd, c_odd h j (by omega), ci j, ci (j - 1)]
      by_cases hw : j ≤ weight h
      · rw [if_pos hw, if_pos (by omega : j - 1 ≤ weight h), if_pos (by omega : j ≤ weight h + 1),
          show weight h - (j - 1) = weight h - j + 1 by omega,
          show weight h + 1 - j = weight h - j + 1 by omega,
          entry_odd_succ A379819Binary.binomialTransform, Nat.cast_sub hw]
      · rw [if_neg hw]
        by_cases hs : j ≤ weight h + 1
        · have hjw : j = weight h + 1 := by omega
          rw [hjw, if_pos (by omega), if_pos (by omega), show weight h + 1 - 1 = weight h by omega,
            Nat.sub_self, Nat.sub_self, entry_odd_zero A379819Binary.binomialTransform]
          push_cast
          ring
        · simp [hs, show ¬j - 1 ≤ weight h by omega]

end A379819

namespace A379819

open OMA.S_oeis_a379819

private theorem scale_cast (k : ℕ) : ((OMA.S_oeis_a379819.scale k : ℕ) : ℚ) = A379819.scale k := by
  induction k with
  | zero => simp [OMA.S_oeis_a379819.scale, A379819.scale]
  | succ k ih =>
    rw [OMA.S_oeis_a379819.scale, Finset.prod_range_succ]
    change ((OMA.S_oeis_a379819.scale k * ((k + 1) * (k + 2) + 1) : ℕ) : ℚ) = _
    push_cast
    rw [ih, A379819.scale, mul_comm]

private theorem source_residual {k : ℕ} {r : Fin k → ℚ}
    (hr : OMA.S_oeis_a379819.Fits k r) (n : ℕ) :
    residual k r n = normalization k * entry b n k :=
  residualValue_eq A379819Binary.binomialTransform A379819Binary.b_zero hr n

private theorem source_normalization {k : ℕ} {r : Fin k → ℚ}
    (hr : OMA.S_oeis_a379819.Fits k r) :
    residual k r (2 ^ k - 1) = normalization k := by
  rw [source_residual hr, entry_stirling A379819Binary.binomialTransform A379819Binary.b_zero,
    Nat.stirlingSecond_self, Nat.cast_one, mul_one]

private theorem source_triangle {k : ℕ} {r : Fin k → ℚ}
    (hr : OMA.S_oeis_a379819.Fits k r) (n : ℕ) :
    residual k r n / residual k r (2 ^ k - 1) = entry b n k := by
  rw [source_normalization hr, source_residual hr, mul_comm (normalization k),
    mul_div_cancel_right₀ _ (normalization_ne_zero k)]

end A379819

theorem OMA.solution : type_of% @OMA.S_oeis_a379819.main := by
  open OMA.S_oeis_a379819 in
  refine ⟨fun k => A379819.existsUnique_coefficients A379819Binary.binomialTransform
    A379819Binary.b_zero k, ?_, ?_, ?_⟩
  · intro k r hr
    rw [A379819.source_normalization hr, A379819.normalization, A379819.scale_cast]
  · intro n k r _ hr
    rw [A379819.source_triangle hr, A379819.entry_stirling A379819Binary.binomialTransform
      A379819Binary.b_zero]
  · intro n k r hk hr
    rw [A379819.source_triangle hr, A379819.source_row, if_pos (by omega), show
      weight n - (weight n - k) = k by omega]
