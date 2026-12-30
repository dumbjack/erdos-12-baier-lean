/-
Copyright 2026 Hong Haomiao (dumbjack).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Filter Set

namespace Erdos12

/--
A set `A` is "good" if it is infinite and there are no distinct `a,b,c` in `A`
such that `a ∣ (b+c)` and `b > a`, `c > a`.
-/
abbrev IsGood (A : Set ℕ) : Prop := A.Infinite ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ∣ b + c → a < b →
  a < c → b = c

section Helpers

open Complex Real

/-- Exponential sum associated to a finite set `S` of natural numbers. -/
private noncomputable def expSum (S : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))

/-- Centered exponential sum with integer shift `M`. -/
private noncomputable def centeredSum (S : Finset ℕ) (M : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ))

/-- Derivative of the centered exponential sum. -/
private noncomputable def centeredSumDeriv (S : Finset ℕ) (M : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ))

private lemma norm_centeredSum_eq (S : Finset ℕ) (M : ℕ) (t : ℝ) :
    ‖centeredSum S M t‖ = ‖expSum S t‖ := by
  have hfactor : centeredSum S M t =
      Complex.exp (-(2 * Real.pi * Complex.I * (M : ℂ) * (t : ℂ))) * expSum S t := by
    rw [centeredSum, expSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfactor, norm_mul]
  have h1 : ‖Complex.exp (-(2 * Real.pi * Complex.I * (M : ℂ) * (t : ℂ)))‖ = 1 := by
    have heq : -(2 * Real.pi * Complex.I * (M : ℂ) * (t : ℂ)) =
        ((-(2 * Real.pi * (M : ℝ) * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [h1, one_mul]

private lemma exp_two_pi_I_int (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
  have heq : 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [heq, Complex.exp_int_mul_two_pi_mul_I]

private lemma centeredSum_periodic (S : Finset ℕ) (M : ℕ) :
    Function.Periodic (centeredSum S M) 1 := by
  intro t
  simp only [centeredSum]
  apply Finset.sum_congr rfl
  intro n _
  have hsplit : 2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * ((t + 1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ) +
      2 * Real.pi * Complex.I * (((n : ℤ) - (M : ℤ) : ℤ) : ℂ) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, exp_two_pi_I_int, mul_one]

private lemma centeredSumDeriv_periodic (S : Finset ℕ) (M : ℕ) :
    Function.Periodic (centeredSumDeriv S M) 1 := by
  intro t
  simp only [centeredSumDeriv]
  apply Finset.sum_congr rfl
  intro n _
  have hsplit : 2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * ((t + 1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ) +
      2 * Real.pi * Complex.I * (((n : ℤ) - (M : ℤ) : ℤ) : ℂ) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, exp_two_pi_I_int, mul_one]

private lemma hasDerivAt_centeredSum (S : Finset ℕ) (M : ℕ) (t : ℝ) :
    HasDerivAt (centeredSum S M) (centeredSumDeriv S M t) t := by
  unfold centeredSum centeredSumDeriv
  exact HasDerivAt.fun_sum (u := S)
    (A := fun n (x : ℝ) =>
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (x : ℂ)))
    (A' := fun n => (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ)))
    (x := t)
    (fun n _ => by
      set c : ℂ := 2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ)
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      simpa [mul_comm] using h1.cexp)

private lemma continuous_centeredSum (S : Finset ℕ) (M : ℕ) :
    Continuous (centeredSum S M) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_centeredSum S M t).continuousAt

private lemma continuous_centeredSumDeriv (S : Finset ℕ) (M : ℕ) :
    Continuous (centeredSumDeriv S M) := by
  unfold centeredSumDeriv
  fun_prop

private lemma hasDerivAt_norm_sq_centeredSum (S : Finset ℕ) (M : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => ‖centeredSum S M x‖ ^ 2)
      (2 * ((centeredSum S M t).re * (centeredSumDeriv S M t).re +
        (centeredSum S M t).im * (centeredSumDeriv S M t).im)) t := by
  have hf := hasDerivAt_centeredSum S M t
  have hre : HasDerivAt (fun x => (centeredSum S M x).re) (centeredSumDeriv S M t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun x => (centeredSum S M x).im) (centeredSumDeriv S M t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsq : (fun x : ℝ => ‖centeredSum S M x‖ ^ 2) =
      fun x => (centeredSum S M x).re ^ 2 + (centeredSum S M x).im ^ 2 := by
    ext x
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hsq]
  have hd := (hre.pow 2).add (him.pow 2)
  convert hd using 1
  ring

private lemma abs_deriv_norm_sq_le (z w : ℂ) :
    |2 * (z.re * w.re + z.im * w.im)| ≤ 2 * ‖z‖ * ‖w‖ := by
  rw [abs_le]
  have hcs : (z.re * w.re + z.im * w.im) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
  have hnn : 0 ≤ ‖z‖ * ‖w‖ := mul_nonneg (norm_nonneg z) (norm_nonneg w)
  have h1 : |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
    nlinarith [sq_abs (z.re * w.re + z.im * w.im), abs_nonneg (z.re * w.re + z.im * w.im)]
  rw [abs_le] at h1
  constructor <;> linarith

/-- Gallagher's 1D Sobolev bound on `[x - δ/2, x + δ/2]` using pointwise AM-GM. -/
private lemma gallagher_point_bound (S : Finset ℕ) (M : ℕ) {δ lam : ℝ}
    (hδ : 0 < δ) (hlam : 0 < lam) (x : ℝ) :
    ‖centeredSum S M x‖ ^ 2 ≤
      ∫ t in (x - δ / 2)..(x + δ / 2),
        ((1 / δ + lam) * ‖centeredSum S M t‖ ^ 2 + (1 / lam) * ‖centeredSumDeriv S M t‖ ^ 2) := by
  set g : ℝ → ℝ := fun t => ‖centeredSum S M t‖ ^ 2
  set g' : ℝ → ℝ := fun t =>
    2 * ((centeredSum S M t).re * (centeredSumDeriv S M t).re +
      (centeredSum S M t).im * (centeredSumDeriv S M t).im)
  set h : ℝ → ℝ := fun t =>
    lam * ‖centeredSum S M t‖ ^ 2 + (1 / lam) * ‖centeredSumDeriv S M t‖ ^ 2
  have hg_cont : Continuous g := (continuous_centeredSum S M).norm.pow 2
  have hh_cont : Continuous h :=
    (hg_cont.const_mul lam).add (((continuous_centeredSumDeriv S M).norm.pow 2).const_mul (1 / lam))
  have hg'_cont : Continuous g' := by
    have h1 := continuous_centeredSum S M
    have h2 := continuous_centeredSumDeriv S M
    fun_prop
  have hh_nonneg : ∀ u, 0 ≤ h u := fun u => by
    dsimp [h]
    positivity
  have habs_le : ∀ u, |g' u| ≤ h u := fun u => by
    have h1 := abs_deriv_norm_sq_le (centeredSum S M u) (centeredSumDeriv S M u)
    have hamgm : 2 * ‖centeredSum S M u‖ * ‖centeredSumDeriv S M u‖ ≤ h u := by
      dsimp [h]
      have hsq : 0 ≤ (Real.sqrt lam * ‖centeredSum S M u‖ -
          ‖centeredSumDeriv S M u‖ / Real.sqrt lam) ^ 2 := sq_nonneg _
      have hsl : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
      have hsl_ne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
      have h1' : (Real.sqrt lam * ‖centeredSum S M u‖ -
          ‖centeredSumDeriv S M u‖ / Real.sqrt lam) ^ 2 =
          lam * ‖centeredSum S M u‖ ^ 2 + (1 / lam) * ‖centeredSumDeriv S M u‖ ^ 2 -
          2 * ‖centeredSum S M u‖ * ‖centeredSumDeriv S M u‖ := by
        field_simp [hsl_ne]
        rw [hsl]
        ring
      linarith
    exact h1.trans hamgm
  have hpoint : ∀ t ∈ Set.Icc (x - δ / 2) (x + δ / 2),
      g x ≤ g t + ∫ u in (x - δ / 2)..(x + δ / 2), h u := by
    intro t ht
    have hftc : ∫ u in t..x, g' u = g x - g t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => hasDerivAt_norm_sq_centeredSum S M u)
        (hg'_cont.intervalIntegrable _ _)
    have hdiff : g x - g t ≤ ∫ u in (x - δ / 2)..(x + δ / 2), h u := by
      rw [← hftc]
      rcases le_total t x with htx | hxt
      · calc ∫ u in t..x, g' u
            ≤ ∫ u in t..x, h u :=
              intervalIntegral.integral_mono_on htx (hg'_cont.intervalIntegrable _ _)
                (hh_cont.intervalIntegrable _ _) (fun u _ => (le_abs_self _).trans (habs_le u))
          _ ≤ ∫ u in (x - δ / 2)..(x + δ / 2), h u := by
              have h1 : ∫ u in (x - δ / 2)..t, h u ≥ 0 :=
                intervalIntegral.integral_nonneg ht.1 (fun u _ => hh_nonneg u)
              have h2 : ∫ u in x..(x + δ / 2), h u ≥ 0 :=
                intervalIntegral.integral_nonneg (by linarith) (fun u _ => hh_nonneg u)
              have hadd1 := intervalIntegral.integral_add_adjacent_intervals
                (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) (x - δ / 2) t)
                (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) t x)
              have hadd2 := intervalIntegral.integral_add_adjacent_intervals
                (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) (x - δ / 2) x)
                (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) x (x + δ / 2))
              linarith
      · rw [intervalIntegral.integral_symm]
        calc -(∫ u in x..t, g' u)
            = ∫ u in x..t, (-g' u) := (intervalIntegral.integral_neg).symm
          _ ≤ ∫ u in x..t, h u :=
              intervalIntegral.integral_mono_on hxt (hg'_cont.neg.intervalIntegrable _ _)
                (hh_cont.intervalIntegrable _ _) (fun u _ => (neg_le_abs _).trans (habs_le u))
          _ ≤ ∫ u in (x - δ / 2)..(x + δ / 2), h u := by
              have h1 : ∫ u in (x - δ / 2)..x, h u ≥ 0 :=
                intervalIntegral.integral_nonneg (by linarith) (fun u _ => hh_nonneg u)
              have h2 : ∫ u in t..(x + δ / 2), h u ≥ 0 :=
                intervalIntegral.integral_nonneg ht.2 (fun u _ => hh_nonneg u)
              have hadd1 := intervalIntegral.integral_add_adjacent_intervals
                (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) (x - δ / 2) x)
                (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) x t)
              have hadd2 := intervalIntegral.integral_add_adjacent_intervals
                (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) (x - δ / 2) t)
                (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) t (x + δ / 2))
              linarith
    linarith
  set I_h : ℝ := ∫ u in (x - δ / 2)..(x + δ / 2), h u
  have hab : x - δ / 2 ≤ x + δ / 2 := by linarith
  have hint_const : ∫ _t in (x - δ / 2)..(x + δ / 2), g x = δ * g x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hint_rhs : ∫ t in (x - δ / 2)..(x + δ / 2), (g t + I_h) =
      (∫ t in (x - δ / 2)..(x + δ / 2), g t) + δ * I_h := by
    rw [intervalIntegral.integral_add (hg_cont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hmono : δ * g x ≤ (∫ t in (x - δ / 2)..(x + δ / 2), g t) + δ * I_h := by
    rw [← hint_const, ← hint_rhs]
    exact intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable _ _)
      ((hg_cont.add continuous_const).intervalIntegrable _ _) hpoint
  have hdiv : g x ≤ (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), g t) + I_h := by
    have h1 := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hδ.le)
    have hδ_ne : δ ≠ 0 := hδ.ne'
    have h2 : δ⁻¹ * (δ * g x) = g x := by field_simp [hδ_ne]
    have h3 : δ⁻¹ * ((∫ t in (x - δ / 2)..(x + δ / 2), g t) + δ * I_h) =
        (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), g t) + I_h := by
      field_simp [hδ_ne]
    linarith
  have hcombine : (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), g t) + I_h =
      ∫ t in (x - δ / 2)..(x + δ / 2),
        ((1 / δ + lam) * ‖centeredSum S M t‖ ^ 2 + (1 / lam) * ‖centeredSumDeriv S M t‖ ^ 2) := by
    dsimp [I_h]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((hg_cont.const_mul (1 / δ)).intervalIntegrable _ _) (hh_cont.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [g, h]
    ring
  linarith

/-- Integral of `exp (2πi k t)` over `[0, 1]` vanishes for nonzero integer `k`. -/
private lemma integral_exp_two_pi_I_int (k : ℤ) (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) = 0 := by
  set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
  have hc : c ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hk'
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
        (Complex.exp (c * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
        (Complex.exp (c * (t : ℂ)) * c) t := h1.cexp
    simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
  have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show c = 2 * Real.pi * Complex.I * (k : ℂ) from rfl, exp_two_pi_I_int k, sub_self]

/-- Parseval identity on `[0, 1]` for a trigonometric polynomial with integer frequencies. -/
private lemma parseval_unit_interval (S : Finset ℕ) (M : ℕ) (a : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..1,
      ‖∑ n ∈ S, a n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 =
      ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have hexpand : ∀ t : ℝ,
      (‖∑ n ∈ S, a n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 : ℝ) =
      (∑ n ∈ S, ∑ m ∈ S, a n * starRingEnd ℂ (a m) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ))).re := by
    intro t
    set u : ℕ → ℂ := fun n =>
      a n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ))
    have h1 : (‖∑ n ∈ S, u n‖ ^ 2 : ℝ) = ((∑ n ∈ S, u n) * starRingEnd ℂ (∑ m ∈ S, u m)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [h1, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro n _
    apply Finset.sum_congr rfl; intro m _
    simp only [u, map_mul]
    have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (((m : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring
    rw [hconj]
    calc a n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
          (starRingEnd ℂ (a m) * Complex.exp (-(2 * Real.pi * Complex.I * (((m : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ))))
        = a n * starRingEnd ℂ (a m) *
          (Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
           Complex.exp (-(2 * Real.pi * Complex.I * (((m : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ)))) := by ring
      _ = a n * starRingEnd ℂ (a m) *
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast; ring
  simp_rw [hexpand]
  have hre_int :
      (∫ t in (0 : ℝ)..1, (∑ n ∈ S, ∑ m ∈ S, a n * starRingEnd ℂ (a m) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ))).re) =
      (∫ t in (0 : ℝ)..1, (∑ n ∈ S, ∑ m ∈ S, a n * starRingEnd ℂ (a m) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)))).re := by
    have hcont : Continuous (fun t : ℝ => ∑ n ∈ S, ∑ m ∈ S, a n * starRingEnd ℂ (a m) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
      fun_prop
    exact Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1)
  have hint_sum : ∀ (s : Finset ℕ) (F : ℕ → ℝ → ℂ),
      (∀ i ∈ s, Continuous (F i)) →
      ∫ t in (0 : ℝ)..1, ∑ i ∈ s, F i t = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, F i t := by
    intro s F hFc
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hcont_s : Continuous (fun t => ∑ j ∈ s, F j t) := by
        have hF' : ∀ j ∈ s, Continuous (F j) := fun j hj => hFc j (Finset.mem_insert_of_mem hj)
        fun_prop
      rw [intervalIntegral.integral_add
        ((hFc i (Finset.mem_insert_self i s)).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (hcont_s.intervalIntegrable (μ := MeasureTheory.volume) 0 1),
        ih (fun j hj => hFc j (Finset.mem_insert_of_mem hj))]
  rw [hre_int]
  have houter := hint_sum S
    (fun (n : ℕ) (t : ℝ) => ∑ m ∈ S, a n * starRingEnd ℂ (a m) *
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)))
    (fun n _ => by fun_prop)
  rw [houter, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hinner := hint_sum S
    (fun (m : ℕ) (t : ℝ) => a n * starRingEnd ℂ (a m) *
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)))
    (fun m _ => by fun_prop)
  rw [hinner, Complex.re_sum, Finset.sum_eq_single n]
  · simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      intervalIntegral.integral_const, sub_zero, one_smul]
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  · intro m _ hmn
    rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int ((n : ℤ) - (m : ℤ))
      (sub_ne_zero.mpr (by exact_mod_cast hmn.symm)), mul_zero, Complex.zero_re]
  · intro h; exact absurd hn h

/-- Summing integrals of a nonnegative continuous function over ordered non-overlapping subintervals. -/
private lemma sum_integral_disjoint_list {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_nn : ∀ t, 0 ≤ F t) (δ : ℝ) :
    ∀ (L : List ℝ) (A B : ℝ), A ≤ B →
      (∀ x ∈ L, A ≤ x - δ / 2 ∧ x + δ / 2 ≤ B) →
      L.Pairwise (fun x y => x + δ / 2 ≤ y - δ / 2) →
      (L.map (fun x => ∫ t in (x - δ / 2)..(x + δ / 2), F t)).sum ≤ ∫ t in A..B, F t := by
  intro L
  induction L with
  | nil =>
    intro A B hAB _ _
    simp only [List.map_nil, List.sum_nil]
    exact intervalIntegral.integral_nonneg hAB (fun t _ => hF_nn t)
  | cons x xs ih =>
    intro A B _ hmem hpair
    rw [List.pairwise_cons] at hpair
    have hx := hmem x (List.mem_cons_self ..)
    have hxs_mem : ∀ y ∈ xs, x + δ / 2 ≤ y - δ / 2 ∧ y + δ / 2 ≤ B := fun y hy =>
      ⟨hpair.1 y hy, (hmem y (List.mem_cons_of_mem x hy)).2⟩
    have htail := ih (x + δ / 2) B hx.2 hxs_mem hpair.2
    have hleft_nn : 0 ≤ ∫ t in A..(x - δ / 2), F t :=
      intervalIntegral.integral_nonneg hx.1 (fun t _ => hF_nn t)
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) A (x - δ / 2))
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (x - δ / 2) (x + δ / 2))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) A (x + δ / 2))
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (x + δ / 2) B)
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- Summing `‖expSum S x‖ ^ 2` over a finite set of `δ`-separated points in `[0, 1)`. -/
private lemma large_sieve_inequality (S : Finset ℕ) (N : ℕ) (hN : 1 ≤ N)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) (pts : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hpts_range : ∀ x ∈ pts, 0 ≤ x ∧ x < 1)
    (hpts_sep : ∀ x ∈ pts, ∀ y ∈ pts, x ≠ y → ∀ m : ℤ, δ ≤ |x - y - (m : ℝ)|) :
    ∑ x ∈ pts, ‖expSum S x‖ ^ 2 ≤ (1 / δ + 4 * Real.pi * (N : ℝ)) * (S.card : ℝ) := by
  set M : ℕ := N / 2
  set lam : ℝ := 2 * Real.pi * (N : ℝ)
  have hlam : 0 < lam := by
    have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    positivity
  set F : ℝ → ℝ := fun t =>
    (1 / δ + lam) * ‖centeredSum S M t‖ ^ 2 + (1 / lam) * ‖centeredSumDeriv S M t‖ ^ 2
  have hF_cont : Continuous F :=
    (((continuous_centeredSum S M).norm.pow 2).const_mul (1 / δ + lam)).add
      (((continuous_centeredSumDeriv S M).norm.pow 2).const_mul (1 / lam))
  have hF_nn : ∀ t, 0 ≤ F t := fun t => by dsimp [F]; positivity
  have hF_per : Function.Periodic F 1 := fun t => by
    dsimp [F]
    rw [centeredSum_periodic S M t, centeredSumDeriv_periodic S M t]
  -- Bound the sum by ∫_0^1 F t dt
  have hsum_le_int : ∑ x ∈ pts, ‖expSum S x‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, F t := by
    have hstep1 : ∑ x ∈ pts, ‖expSum S x‖ ^ 2 ≤
        ∑ x ∈ pts, ∫ t in (x - δ / 2)..(x + δ / 2), F t := by
      apply Finset.sum_le_sum
      intro x _
      rw [← norm_centeredSum_eq S M x]
      exact gallagher_point_bound S M hδ hlam x
    -- Sort pts into a strictly increasing list L
    set L : List ℝ := pts.sort (· ≤ ·)
    have hL_nodup : L.Nodup := pts.sort_nodup (· ≤ ·)
    have hL_sorted : L.Pairwise (· ≤ ·) := pts.pairwise_sort (· ≤ ·)
    have hL_mem : ∀ x, x ∈ L ↔ x ∈ pts := fun x => pts.mem_sort (· ≤ ·)
    have hsum_eq : ∑ x ∈ pts, ∫ t in (x - δ / 2)..(x + δ / 2), F t =
        (L.map (fun x => ∫ t in (x - δ / 2)..(x + δ / 2), F t)).sum := by
      have h1 : (L.toFinset) = pts := by
        ext x; simp [hL_mem]
      rw [← h1, List.sum_toFinset _ hL_nodup]
    rw [hsum_eq] at hstep1
    cases hL : L with
    | nil =>
      rw [hL] at hstep1
      simp only [List.map_nil, List.sum_nil] at hstep1
      exact hstep1.trans (intervalIntegral.integral_nonneg zero_le_one (fun t _ => hF_nn t))
    | cons x₀ xs =>
      have hx₀_mem : x₀ ∈ pts := (hL_mem x₀).mp (by rw [hL]; exact List.mem_cons_self ..)
      have hL_sep : L.Pairwise (fun x y => x + δ / 2 ≤ y - δ / 2) := by
        have hlt : L.Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem] at hL_sorted ⊢
          intro i j hi hj hij
          have hle := hL_sorted i j hi hj hij
          have hne : L[i] ≠ L[j] := fun heq => by
            have := (List.Nodup.getElem_inj_iff hL_nodup).mp heq
            omega
          exact lt_of_le_of_ne hle hne
        exact hlt.imp_of_mem fun {x y} hx hy hxy => by
          have hsep := hpts_sep x ((hL_mem x).mp hx) y ((hL_mem y).mp hy) (ne_of_lt hxy) 0
          simp only [Int.cast_zero, sub_zero] at hsep
          rw [abs_of_neg (sub_neg.mpr hxy)] at hsep
          linarith
      have hbounds : ∀ y ∈ L, x₀ - δ / 2 ≤ y - δ / 2 ∧ y + δ / 2 ≤ x₀ - δ / 2 + 1 := by
        intro y hy
        have hy_pts : y ∈ pts := (hL_mem y).mp hy
        by_cases hyx : y = x₀
        · subst hyx
          constructor <;> linarith
        · have hy_in_xs : y ∈ xs := by
            rw [hL] at hy
            exact (List.mem_cons.mp hy).resolve_left hyx
          have hx₀_le_y : x₀ ≤ y := by
            rw [hL, List.pairwise_cons] at hL_sorted
            exact hL_sorted.1 y hy_in_xs
          have hsep1 := hpts_sep y hy_pts x₀ hx₀_mem hyx 1
          simp only [Int.cast_one] at hsep1
          have hrange_x₀ := hpts_range x₀ hx₀_mem
          have hrange_y := hpts_range y hy_pts
          have hneg : y - x₀ - 1 < 0 := by linarith
          rw [abs_of_neg hneg] at hsep1
          constructor <;> linarith
      have hdisj := sum_integral_disjoint_list hF_cont hF_nn δ L (x₀ - δ / 2) (x₀ - δ / 2 + 1)
        (by linarith) hbounds hL_sep
      have hper_eq : ∫ t in (x₀ - δ / 2)..(x₀ - δ / 2 + 1), F t = ∫ t in (0 : ℝ)..1, F t := by
        have h1 := hF_per.intervalIntegral_add_eq (x₀ - δ / 2) 0
        simpa using h1
      linarith
  -- Compute ∫_0^1 F t dt via Parseval
  have hint_f : ∫ t in (0 : ℝ)..1, ‖centeredSum S M t‖ ^ 2 = (S.card : ℝ) := by
    have h := parseval_unit_interval S M (fun _ => 1)
    simpa [centeredSum] using h
  have hint_f' : ∫ t in (0 : ℝ)..1, ‖centeredSumDeriv S M t‖ ^ 2 ≤
      (2 * Real.pi * (N : ℝ)) ^ 2 * (S.card : ℝ) := by
    have h := parseval_unit_interval S M
      (fun n => 2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ))
    have heq : ∫ t in (0 : ℝ)..1, ‖centeredSumDeriv S M t‖ ^ 2 =
        ∑ n ∈ S, ‖(2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ))‖ ^ 2 := by
      simpa [centeredSumDeriv] using h
    rw [heq]
    calc ∑ n ∈ S, ‖(2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ))‖ ^ 2
        ≤ ∑ _n ∈ S, (2 * Real.pi * (N : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum
          intro n hn
          have hn_bounds := hS n hn
          have hnorm : ‖(2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ))‖ =
              2 * Real.pi * |(n : ℝ) - (M : ℝ)| := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
          rw [hnorm]
          have hM_le : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N 2
          have habs : |(n : ℝ) - (M : ℝ)| ≤ (N : ℝ) := by
            rw [abs_le]
            have h1 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have h2 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_bounds.2
            have h3 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
            constructor <;> linarith
          have hmul : 2 * Real.pi * |(n : ℝ) - (M : ℝ)| ≤ 2 * Real.pi * (N : ℝ) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
          have hnn1 : 0 ≤ 2 * Real.pi * |(n : ℝ) - (M : ℝ)| := by positivity
          nlinarith
      _ = (2 * Real.pi * (N : ℝ)) ^ 2 * (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hint_F : ∫ t in (0 : ℝ)..1, F t ≤ (1 / δ + 4 * Real.pi * (N : ℝ)) * (S.card : ℝ) := by
    dsimp [F]
    have hc1 : Continuous (fun t : ℝ => (1 / δ + lam) * ‖centeredSum S M t‖ ^ 2) :=
      ((continuous_centeredSum S M).norm.pow 2).const_mul _
    have hc2 : Continuous (fun t : ℝ => (1 / lam) * ‖centeredSumDeriv S M t‖ ^ 2) :=
      ((continuous_centeredSumDeriv S M).norm.pow 2).const_mul _
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint_f]
    have h1 : (1 / lam) * ∫ t in (0 : ℝ)..1, ‖centeredSumDeriv S M t‖ ^ 2 ≤
        (1 / lam) * ((2 * Real.pi * (N : ℝ)) ^ 2 * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hint_f' (by positivity)
    have h2 : (1 / lam) * ((2 * Real.pi * (N : ℝ)) ^ 2 * (S.card : ℝ)) =
        (2 * Real.pi * (N : ℝ)) * (S.card : ℝ) := by
      have hlam_ne : lam ≠ 0 := hlam.ne'
      dsimp [lam] at hlam_ne ⊢
      field_simp [hlam_ne]
    dsimp [lam] at h1 ⊢
    linarith
  exact hsum_le_int.trans hint_F

/-- Orthogonality of `q`-th roots of unity: `∑_{r=0}^{q-1} exp(2πi k r / q)` equals `q` if `q ∣ k` and `0` otherwise. -/
private lemma sum_roots_of_unity (q : ℕ) (hq : 0 < q) (k : ℤ) :
    ∑ r ∈ Finset.range q,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((r : ℝ) / (q : ℝ) : ℂ)) =
      if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ))
  have hterm : ∀ r : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((r : ℝ) / (q : ℝ) : ℂ)) = ζ ^ r := by
    intro r
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨m, hm⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have heq : 2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ) =
          2 * Real.pi * Complex.I * (m : ℂ) := by
        rw [hm]; push_cast; field_simp [hq_ne]
      rw [heq, exp_two_pi_I_int m]
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      rw [Complex.exp_eq_one_iff] at hζ1
      obtain ⟨m, hm⟩ := hζ1
      have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hkm : (k : ℂ) = (q : ℂ) * (m : ℂ) := by
        have h1 : (2 * Real.pi * Complex.I : ℂ) * ((k : ℂ) / (q : ℂ)) =
            (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) := by
          calc (2 * Real.pi * Complex.I : ℂ) * ((k : ℂ) / (q : ℂ))
              = 2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ) := by ring
            _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
            _ = (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) := by ring
        have h2 : (k : ℂ) / (q : ℂ) = (m : ℂ) := mul_left_cancel₀ hpiI h1
        rw [mul_comm]
        exact (div_eq_iff hq_ne).mp h2
      have hkm_int : k = (q : ℤ) * m := by exact_mod_cast hkm
      exact hdvd ⟨m, hkm_int⟩
    have hζq : ζ ^ q = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have heq : (q : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ)) =
          2 * Real.pi * Complex.I * (k : ℂ) := by field_simp [hq_ne]
      rw [heq, exp_two_pi_I_int k]
    rw [geom_sum_eq hζ_ne, hζq, sub_self, zero_div]

/-- Modular residue-avoidance for `IsGood` + pairwise coprime: elements of `S ⊆ A ∩ (a, ∞)` occupy at most `a/2` residues mod `a`. -/
private lemma good_coprime_residues_le_half {A : Set ℕ} (hA : IsGood A)
    (hA' : A.Pairwise Nat.Coprime) {a : ℕ} (ha : a ∈ A) (ha2 : 2 ≤ a)
    (S : Finset ℕ) (hS_sub : ∀ n ∈ S, n ∈ A ∧ a < n) :
    2 * ((Finset.range a).filter (fun h => ∃ n ∈ S, n % a = h)).card ≤ a := by
  set T : Finset ℕ := (Finset.range a).filter (fun h => ∃ n ∈ S, n % a = h)
  -- 0 ∉ T
  have h0_not_mem : 0 ∉ T := by
    intro h0
    obtain ⟨_, n, hnS, hmod⟩ := Finset.mem_filter.mp h0
    obtain ⟨hnA, han⟩ := hS_sub n hnS
    have hcop : Nat.Coprime a n := hA' ha hnA (ne_of_lt han)
    have hdvd : a ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have h1 : a ∣ Nat.gcd a n := Nat.dvd_gcd dvd_rfl hdvd
    rw [hcop.gcd_eq_one] at h1
    have := Nat.le_of_dvd one_pos h1
    omega
  -- If h ∈ T, then (a - h) ∉ T (unless 2 * h = a, which we handle separately)
  have hdisj_pair : ∀ h ∈ T, a - h ∈ T → 2 * h = a := by
    intro h hh hcomp
    obtain ⟨h_lt, b, hbS, hb_mod⟩ := Finset.mem_filter.mp hh
    have h_lt' : h < a := Finset.mem_range.mp h_lt
    obtain ⟨_, c, hcS, hc_mod⟩ := Finset.mem_filter.mp hcomp
    obtain ⟨hbA, hab⟩ := hS_sub b hbS
    obtain ⟨hcA, hac⟩ := hS_sub c hcS
    have h_pos : 0 < h := by
      by_contra h0
      have : h = 0 := by omega
      subst this; exact h0_not_mem hh
    have hdvd : a ∣ b + c := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hb_mod, hc_mod]
      have : h + (a - h) = a := by omega
      rw [this, Nat.mod_self]
    have hbc : b = c := hA.2 a ha b hbA c hcA hdvd hab hac
    subst hbc
    rw [hb_mod] at hc_mod
    omega
  -- Map T \ {a/2} disjointly into (Finset.range a) \ T via h ↦ a - h, and 0 ∉ T!
  -- Actually even cleaner: T ⊆ Ico 1 a, and the map f(h) = a - h maps T into Ico 1 a.
  -- T ∩ (T.image (a - ·)) has size ≤ 1 (at most {a/2} when Even a).
  set T' : Finset ℕ := T.image (fun h => a - h)
  have hT_sub : T ⊆ Finset.Ico 1 a := by
    intro h hh
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hh).1
    have hne0 : h ≠ 0 := fun h0 => h0_not_mem (h0 ▸ hh)
    exact Finset.mem_Ico.mpr ⟨by omega, hlt⟩
  have hT'_sub : T' ⊆ Finset.Ico 1 a := by
    intro y hy
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
    have hh_ico := Finset.mem_Ico.mp (hT_sub hh)
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hT'_card : T'.card = T.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    dsimp only at hxy
    have hx' := Finset.mem_Ico.mp (hT_sub hx)
    have hy' := Finset.mem_Ico.mp (hT_sub hy)
    omega
  have hinter_card : (T ∩ T').card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    obtain ⟨hxT, hxT'⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyT, hyT'⟩ := Finset.mem_inter.mp hy
    obtain ⟨u, huT, hux⟩ := Finset.mem_image.mp hxT'
    obtain ⟨v, hvT, hvy⟩ := Finset.mem_image.mp hyT'
    have hx_ico := Finset.mem_Ico.mp (hT_sub hxT)
    have hu_ico := Finset.mem_Ico.mp (hT_sub huT)
    have hy_ico := Finset.mem_Ico.mp (hT_sub hyT)
    have hv_ico := Finset.mem_Ico.mp (hT_sub hvT)
    have hxu : a - x = u := by omega
    have hyv : a - y = v := by omega
    have h2x := hdisj_pair x hxT (hxu ▸ huT)
    have h2y := hdisj_pair y hyT (hyv ▸ hvT)
    omega
  have hunion_sub : T ∪ T' ⊆ Finset.Ico 1 a := Finset.union_subset hT_sub hT'_sub
  have hunion_card : (T ∪ T').card ≤ a - 1 := by
    calc (T ∪ T').card ≤ (Finset.Ico 1 a).card := Finset.card_le_card hunion_sub
      _ = a - 1 := Nat.card_Ico 1 a
  have hinc := Finset.card_union_add_card_inter T T'
  omega


/-! ### Part 2: Composite Pairwise-Coprime Montgomery Large Sieve -/

/-- Weighted exponential sum `∑ n ∈ S, c n * e(n t)`. -/
private noncomputable def weightedExpSum (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))

/-- Discrete Parseval identity modulo `q` for weighted exponential sums. -/
private lemma discrete_parseval_mod_weighted (S : Finset ℕ) (c : ℕ → ℂ) (q : ℕ) (hq : 0 < q) :
    ∑ r ∈ Finset.range q, ‖weightedExpSum S c ((r : ℝ) / (q : ℝ))‖ ^ 2 =
      (q : ℝ) * ∑ h ∈ Finset.range q,
        ‖∑ n ∈ S.filter (fun n => n % q = h), c n‖ ^ 2 := by
  have hexpand : ∀ r : ℕ,
      (‖weightedExpSum S c ((r : ℝ) / (q : ℝ))‖ ^ 2 : ℝ) =
      (∑ n ∈ S, ∑ m ∈ S,
        c n * starRingEnd ℂ (c m) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) *
          ((r : ℝ) / (q : ℝ) : ℂ))).re := by
    intro r
    have h1 : (‖weightedExpSum S c ((r : ℝ) / (q : ℝ))‖ ^ 2 : ℝ) =
        (weightedExpSum S c ((r : ℝ) / (q : ℝ)) *
          starRingEnd ℂ (weightedExpSum S c ((r : ℝ) / (q : ℝ)))).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [h1, weightedExpSum, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro n _
    apply Finset.sum_congr rfl; intro m _
    rw [map_mul]
    have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((r : ℝ) / (q : ℝ) : ℝ) : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (((r : ℝ) / (q : ℝ) : ℝ) : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, map_natCast, Complex.conj_I, map_ofNat]
      ring
    rw [hconj]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((r : ℝ) / (q : ℝ) : ℝ) : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (((r : ℝ) / (q : ℝ) : ℝ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) *
          ((r : ℝ) / (q : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
    calc c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((r : ℝ) / (q : ℝ) : ℝ) : ℂ)) *
          (starRingEnd ℂ (c m) * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (((r : ℝ) / (q : ℝ) : ℝ) : ℂ))))
        = c n * starRingEnd ℂ (c m) *
          (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((r : ℝ) / (q : ℝ) : ℝ) : ℂ)) *
           Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (((r : ℝ) / (q : ℝ) : ℝ) : ℂ)))) := by ring
      _ = c n * starRingEnd ℂ (c m) *
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) *
            ((r : ℝ) / (q : ℝ) : ℂ)) := by rw [hexp]
  simp_rw [hexpand]
  rw [← Complex.re_sum]
  have hswap :
      ∑ r ∈ Finset.range q, ∑ n ∈ S, ∑ m ∈ S,
        c n * starRingEnd ℂ (c m) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) *
          ((r : ℝ) / (q : ℝ) : ℂ)) =
      ∑ n ∈ S, ∑ m ∈ S, c n * starRingEnd ℂ (c m) *
        ∑ r ∈ Finset.range q,
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) *
            ((r : ℝ) / (q : ℝ) : ℂ)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro n _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    rw [Finset.mul_sum]
  rw [hswap]
  simp_rw [sum_roots_of_unity q hq]
  have hdvd_iff : ∀ n m : ℕ, ((q : ℤ) ∣ (n : ℤ) - (m : ℤ)) ↔ n % q = m % q := by
    intro n m
    rw [show (n : ℤ) - (m : ℤ) = -((m : ℤ) - (n : ℤ)) by ring, dvd_neg,
      ← Int.modEq_iff_dvd, Int.natCast_modEq_iff, Nat.ModEq, eq_comm]
  simp_rw [hdvd_iff]
  have hpart : S = (Finset.range q).biUnion (fun h => S.filter (fun n => n % q = h)) := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hn; exact ⟨n % q, Nat.mod_lt n hq, hn, rfl⟩
    · rintro ⟨_, _, hn, _⟩; exact hn
  have hdisj : Set.PairwiseDisjoint (Finset.range q : Set ℕ) (fun h => S.filter (fun n => n % q = h)) := by
    intro h₁ _ h₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    exact hne ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2)
  have hsum_eq :
      ∑ n ∈ S, ∑ m ∈ S, c n * starRingEnd ℂ (c m) * (if n % q = m % q then (q : ℂ) else 0) =
      (q : ℂ) * ∑ h ∈ Finset.range q,
        (∑ n ∈ S.filter (fun n => n % q = h), c n) *
        starRingEnd ℂ (∑ m ∈ S.filter (fun m => m % q = h), c m) := by
    conv_lhs =>
      arg 1
      rw [hpart]
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn_mod : n % q = h := (Finset.mem_filter.mp hn).2
    rw [Finset.mul_sum, Finset.mul_sum]
    have hinner :
        ∑ m ∈ S, c n * starRingEnd ℂ (c m) * (if n % q = m % q then (q : ℂ) else 0) =
        ∑ m ∈ S.filter (fun m => m % q = h), (q : ℂ) * (c n * starRingEnd ℂ (c m)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      rw [hn_mod]
      by_cases hm : m % q = h
      · simp [hm]; ring
      · simp [hm, Ne.symm hm]
    exact hinner
  rw [hsum_eq]
  have hre_mul :
      ((q : ℂ) * ∑ h ∈ Finset.range q,
        (∑ n ∈ S.filter (fun n => n % q = h), c n) *
        starRingEnd ℂ (∑ m ∈ S.filter (fun m => m % q = h), c m)).re =
      (q : ℝ) * ∑ h ∈ Finset.range q, ‖∑ n ∈ S.filter (fun n => n % q = h), c n‖ ^ 2 := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) from by norm_cast, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  exact hre_mul

/-- If `S` uses at most `q / 2` residue classes mod `q`, weighted nonzero harmonics have energy `≥ ‖∑ c‖^2`. -/
private lemma nonzero_harmonics_ge_sq_weighted (S : Finset ℕ) (c : ℕ → ℂ) (q : ℕ) (hq : 2 ≤ q)
    (hres : 2 * ((Finset.range q).filter (fun h => ∃ n ∈ S, n % q = h)).card ≤ q) :
    ‖∑ n ∈ S, c n‖ ^ 2 ≤
      ∑ r ∈ Finset.Ico 1 q, ‖weightedExpSum S c ((r : ℝ) / (q : ℝ))‖ ^ 2 := by
  have hq_pos : 0 < q := by omega
  set T : Finset ℕ := (Finset.range q).filter (fun h => ∃ n ∈ S, n % q = h)
  have hsum_split : ∑ n ∈ S, c n = ∑ h ∈ T, ∑ n ∈ S.filter (fun n => n % q = h), c n := by
    have hpart : S = T.biUnion (fun h => S.filter (fun n => n % q = h)) := by
      ext n
      simp only [T, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hn; exact ⟨n % q, ⟨Nat.mod_lt n hq_pos, n, hn, rfl⟩, hn, rfl⟩
      · rintro ⟨_, _, hn, _⟩; exact hn
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion]
    intro h₁ _ h₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    exact hne ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2)
  have htri : ‖∑ n ∈ S, c n‖ ≤ ∑ h ∈ T, ‖∑ n ∈ S.filter (fun n => n % q = h), c n‖ := by
    rw [hsum_split]
    exact norm_sum_le _ _
  have hcs : ‖∑ n ∈ S, c n‖ ^ 2 ≤
      (T.card : ℝ) * ∑ h ∈ T, ‖∑ n ∈ S.filter (fun n => n % q = h), c n‖ ^ 2 := by
    calc ‖∑ n ∈ S, c n‖ ^ 2
        ≤ (∑ h ∈ T, ‖∑ n ∈ S.filter (fun n => n % q = h), c n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (T.card : ℝ) * ∑ h ∈ T, ‖∑ n ∈ S.filter (fun n => n % q = h), c n‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
  have hT_sub : ∑ h ∈ T, ‖∑ n ∈ S.filter (fun n => n % q = h), c n‖ ^ 2 ≤
      ∑ h ∈ Finset.range q, ‖∑ n ∈ S.filter (fun n => n % q = h), c n‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have h2T : 2 * (T.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hres
  have h2sq : 2 * ‖∑ n ∈ S, c n‖ ^ 2 ≤
      (q : ℝ) * ∑ h ∈ Finset.range q, ‖∑ n ∈ S.filter (fun n => n % q = h), c n‖ ^ 2 := by
    have hnn : 0 ≤ ∑ h ∈ Finset.range q, ‖∑ n ∈ S.filter (fun n => n % q = h), c n‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith
  have hparseval := discrete_parseval_mod_weighted S c q hq_pos
  have hsplit : ∑ r ∈ Finset.range q, ‖weightedExpSum S c ((r : ℝ) / (q : ℝ))‖ ^ 2 =
      ‖weightedExpSum S c ((0 : ℝ) / (q : ℝ))‖ ^ 2 +
      ∑ r ∈ Finset.Ico 1 q, ‖weightedExpSum S c ((r : ℝ) / (q : ℝ))‖ ^ 2 := by
    have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp
  have hzero : weightedExpSum S c ((0 : ℝ) / (q : ℝ)) = ∑ n ∈ S, c n := by
    simp [weightedExpSum]
  rw [hzero] at hsplit
  linarith

/-- Residues modulo `∏ a ∈ T, a` that are not divisible by any `a ∈ T`. -/
private def primResidues (T : Finset ℕ) : Finset ℕ :=
  (Finset.range (∏ a ∈ T, a)).filter (fun r => ∀ a ∈ T, ¬ (a ∣ r))

/-- Inductive harmonic energy lower bound over `primResidues T` for pairwise coprime moduli `T`. -/
private lemma primResidues_harmonics_ge_sq (S : Finset ℕ) :
    ∀ T : Finset ℕ,
      (∀ a ∈ T, 2 ≤ a) →
      (T : Set ℕ).Pairwise Nat.Coprime →
      (∀ a ∈ T, 2 * ((Finset.range a).filter (fun h => ∃ n ∈ S, n % a = h)).card ≤ a) →
      (S.card : ℝ) ^ 2 ≤
        ∑ r ∈ primResidues T, ‖expSum S ((r : ℝ) / ((∏ a ∈ T, a : ℕ) : ℝ))‖ ^ 2 := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ _ _
    have hprim : primResidues ∅ = {0} := by
      ext r; simp [primResidues]
    rw [hprim, Finset.prod_empty, Finset.sum_singleton]
    simp [expSum]
  | insert a T ha ih =>
    intro hT2 hT_cop hT_res
    set q' : ℕ := ∏ b ∈ T, b
    have ha2 : 2 ≤ a := hT2 a (Finset.mem_insert_self a T)
    have hT2' : ∀ b ∈ T, 2 ≤ b := fun b hb => hT2 b (Finset.mem_insert_of_mem hb)
    have hT_cop' : (T : Set ℕ).Pairwise Nat.Coprime :=
      hT_cop.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hT_res' : ∀ b ∈ T, 2 * ((Finset.range b).filter (fun h => ∃ n ∈ S, n % b = h)).card ≤ b :=
      fun b hb => hT_res b (Finset.mem_insert_of_mem hb)
    have ha_res : 2 * ((Finset.range a).filter (fun h => ∃ n ∈ S, n % a = h)).card ≤ a :=
      hT_res a (Finset.mem_insert_self a T)
    have hih := ih hT2' hT_cop' hT_res'
    have hq'_pos : 0 < q' := Finset.prod_pos (fun b hb => by have := hT2' b hb; omega)
    have hprod_eq : ∏ b ∈ insert a T, b = a * q' := Finset.prod_insert ha
    have ha_cop_b : ∀ b ∈ T, Nat.Coprime a b := fun b hb =>
      hT_cop (Finset.mem_insert_self a T) (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    have ha_cop_q' : Nat.Coprime a q' := Nat.Coprime.prod_right ha_cop_b
    -- Map (r1, r2) ∈ primResidues T × Ico 1 a to (r1 * a + r2 * q') % (a * q')
    set φ : ℕ × ℕ → ℕ := fun p => (p.1 * a + p.2 * q') % (a * q')
    set dom : Finset (ℕ × ℕ) := primResidues T ×ˢ Finset.Ico 1 a
    have hφ_mem : ∀ p ∈ dom, φ p ∈ primResidues (insert a T) := by
      intro ⟨r1, r2⟩ hp
      obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hp
      obtain ⟨hr1_lt, hr1_ndvd⟩ := Finset.mem_filter.mp hr1
      obtain ⟨hr2_lo, hr2_hi⟩ := Finset.mem_Ico.mp hr2
      rw [primResidues, Finset.mem_filter, Finset.mem_range, hprod_eq]
      refine ⟨Nat.mod_lt _ (Nat.mul_pos (by omega) hq'_pos), ?_⟩
      intro b hb hdvd
      have hdvd_sum : b ∣ (r1 * a + r2 * q') := by
        have hmod : b ∣ a * q' := by
          rcases Finset.mem_insert.mp hb with hba | hbT
          · rw [hba]; exact dvd_mul_right a q'
          · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hbT) a
        have hdiv := Nat.div_add_mod (r1 * a + r2 * q') (a * q')
        rw [← hdiv]
        exact dvd_add (dvd_mul_of_dvd_left hmod _) hdvd
      rcases Finset.mem_insert.mp hb with hba | hbT
      · rw [hba] at hdvd_sum
        have h1 : a ∣ r2 * q' := (Nat.dvd_add_right (dvd_mul_left a r1)).mp hdvd_sum
        have h2 : a ∣ r2 := ha_cop_q'.dvd_of_dvd_mul_right h1
        have := Nat.le_of_dvd (by omega) h2
        omega
      · have hb_dvd_q' : b ∣ q' := Finset.dvd_prod_of_mem _ hbT
        have h1 : b ∣ r1 * a := (Nat.dvd_add_left (dvd_mul_of_dvd_right hb_dvd_q' r2)).mp hdvd_sum
        have hbcop : Nat.Coprime b a := (ha_cop_b b hbT).symm
        have h2 : b ∣ r1 := hbcop.dvd_of_dvd_mul_right h1
        exact hr1_ndvd b hbT h2
    have hφ_inj : Set.InjOn φ (dom : Set (ℕ × ℕ)) := by
      intro ⟨r1, r2⟩ hp ⟨s1, s2⟩ hq hEq
      obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hp
      obtain ⟨hs1, hs2⟩ := Finset.mem_product.mp hq
      have hr1_lt : r1 < q' := Finset.mem_range.mp (Finset.mem_filter.mp hr1).1
      have hs1_lt : s1 < q' := Finset.mem_range.mp (Finset.mem_filter.mp hs1).1
      have hr2_lt : r2 < a := (Finset.mem_Ico.mp hr2).2
      have hs2_lt : s2 < a := (Finset.mem_Ico.mp hs2).2
      have hmod_aq : (r1 * a + r2 * q') ≡ (s1 * a + s2 * q') [MOD a * q'] := hEq
      have hmod_a : (r1 * a + r2 * q') ≡ (s1 * a + s2 * q') [MOD a] :=
        hmod_aq.of_dvd (dvd_mul_right a q')
      have hmod_q' : (r1 * a + r2 * q') ≡ (s1 * a + s2 * q') [MOD q'] :=
        hmod_aq.of_dvd (dvd_mul_left q' a)
      have hr2_mod : r2 * q' ≡ s2 * q' [MOD a] := by
        simpa [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left] using hmod_a
      have hr2_eq : r2 = s2 := by
        have h1 : r2 ≡ s2 [MOD a] := Nat.ModEq.cancel_right_of_coprime ha_cop_q' hr2_mod
        rw [Nat.ModEq, Nat.mod_eq_of_lt hr2_lt, Nat.mod_eq_of_lt hs2_lt] at h1
        exact h1
      have hr1_mod : r1 * a ≡ s1 * a [MOD q'] := by
        simpa [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left] using hmod_q'
      have hr1_eq : r1 = s1 := by
        have h1 : r1 ≡ s1 [MOD q'] := Nat.ModEq.cancel_right_of_coprime ha_cop_q'.symm hr1_mod
        rw [Nat.ModEq, Nat.mod_eq_of_lt hr1_lt, Nat.mod_eq_of_lt hs1_lt] at h1
        exact h1
      exact Prod.ext hr1_eq hr2_eq
    have hexp_eq : ∀ r1 r2 : ℕ,
        expSum S ((φ (r1, r2) : ℝ) / ((a * q' : ℕ) : ℝ)) =
        weightedExpSum S (fun n => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((r1 : ℝ) / (q' : ℝ) : ℝ) : ℂ)))
          ((r2 : ℝ) / (a : ℝ)) := by
      intro r1 r2
      simp only [expSum, weightedExpSum]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Complex.exp_add]
      have hdiv := Nat.div_add_mod (r1 * a + r2 * q') (a * q')
      set k : ℕ := (r1 * a + r2 * q') / (a * q')
      have hφ_cast : (φ (r1, r2) : ℝ) = (r1 : ℝ) * (a : ℝ) + (r2 : ℝ) * (q' : ℝ) - (k : ℝ) * ((a : ℝ) * (q' : ℝ)) := by
        have hcast : ((a * q') * k + φ (r1, r2) : ℝ) = ((r1 * a + r2 * q' : ℕ) : ℝ) := by
          exact_mod_cast hdiv
        push_cast at hcast
        linarith
      have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      have hq'_ne : (q' : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq'_pos)
      have hfrac : (φ (r1, r2) : ℝ) / ((a * q' : ℕ) : ℝ) =
          (r1 : ℝ) / (q' : ℝ) + (r2 : ℝ) / (a : ℝ) - (k : ℝ) := by
        rw [hφ_cast]
        push_cast
        field_simp [ha_ne, hq'_ne]
      have hdiff :
          2 * Real.pi * Complex.I * (n : ℂ) * (((φ (r1, r2) : ℝ) / ((a * q' : ℕ) : ℝ) : ℝ) : ℂ) =
          (2 * Real.pi * Complex.I * (n : ℂ) * (((r1 : ℝ) / (q' : ℝ) : ℝ) : ℂ) +
           2 * Real.pi * Complex.I * (n : ℂ) * (((r2 : ℝ) / (a : ℝ) : ℝ) : ℂ)) +
          2 * Real.pi * Complex.I * (((-(n * k : ℤ)) : ℤ) : ℂ) := by
        rw [show (((φ (r1, r2) : ℝ) / ((a * q' : ℕ) : ℝ) : ℝ) : ℂ) =
            (((r1 : ℝ) / (q' : ℝ) : ℝ) : ℂ) + (((r2 : ℝ) / (a : ℝ) : ℝ) : ℂ) - (k : ℂ) by
          exact_mod_cast hfrac]
        push_cast; ring
      rw [hdiff, Complex.exp_add, exp_two_pi_I_int, mul_one]
    have hsub : dom.image φ ⊆ primResidues (insert a T) := by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      exact hφ_mem p hp
    have hstep1 :
        ∑ r1 ∈ primResidues T, ‖expSum S ((r1 : ℝ) / (q' : ℝ))‖ ^ 2 ≤
        ∑ r1 ∈ primResidues T,
          ∑ r2 ∈ Finset.Ico 1 a,
            ‖weightedExpSum S (fun n => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((r1 : ℝ) / (q' : ℝ) : ℝ) : ℂ)))
              ((r2 : ℝ) / (a : ℝ))‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro r1 _
      exact nonzero_harmonics_ge_sq_weighted S
        (fun n => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((r1 : ℝ) / (q' : ℝ) : ℝ) : ℂ)))
        a ha2 ha_res
    have hstep2 :
        ∑ r1 ∈ primResidues T,
          ∑ r2 ∈ Finset.Ico 1 a,
            ‖weightedExpSum S (fun n => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((r1 : ℝ) / (q' : ℝ) : ℝ) : ℂ)))
              ((r2 : ℝ) / (a : ℝ))‖ ^ 2 =
        ∑ p ∈ dom, ‖expSum S ((φ p : ℝ) / ((a * q' : ℕ) : ℝ))‖ ^ 2 := by
      change _ = ∑ p ∈ primResidues T ×ˢ Finset.Ico 1 a, ‖expSum S ((φ p : ℝ) / ((a * q' : ℕ) : ℝ))‖ ^ 2
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro r1 _
      apply Finset.sum_congr rfl; intro r2 _
      rw [hexp_eq]
    have hstep3 :
        ∑ p ∈ dom, ‖expSum S ((φ p : ℝ) / ((a * q' : ℕ) : ℝ))‖ ^ 2 =
        ∑ r ∈ dom.image φ, ‖expSum S ((r : ℝ) / ((a * q' : ℕ) : ℝ))‖ ^ 2 :=
      (Finset.sum_image (f := fun r : ℕ => ‖expSum S ((r : ℝ) / ((a * q' : ℕ) : ℝ))‖ ^ 2) hφ_inj).symm
    have hstep4 :
        ∑ r ∈ dom.image φ, ‖expSum S ((r : ℝ) / ((a * q' : ℕ) : ℝ))‖ ^ 2 ≤
        ∑ r ∈ primResidues (insert a T), ‖expSum S ((r : ℝ) / ((a * q' : ℕ) : ℝ))‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    rw [hprod_eq]
    linarith

/-- Farey separation and disjointness for composite pairwise-coprime moduli `T ∈ ℱ`. -/
private lemma composite_farey_sep (S 𝒬 : Finset ℕ) (ℱ : Finset (Finset ℕ)) (Q : ℕ) (hQ : 2 ≤ Q)
    (h𝒬2 : ∀ a ∈ 𝒬, 2 ≤ a)
    (h𝒬_cop : (𝒬 : Set ℕ).Pairwise Nat.Coprime)
    (hℱ_sub : ∀ T ∈ ℱ, T ⊆ 𝒬 ∧ T.Nonempty ∧ (∏ a ∈ T, a) ≤ Q) :
    let pts : Finset ℝ :=
      ℱ.biUnion (fun T => (primResidues T).image (fun r : ℕ => (r : ℝ) / ((∏ a ∈ T, a : ℕ) : ℝ)))
    (∀ x ∈ pts, 0 ≤ x ∧ x < 1) ∧
    (∀ x ∈ pts, ∀ y ∈ pts, x ≠ y → ∀ m : ℤ, (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |x - y - (m : ℝ)|) ∧
    (∑ T ∈ ℱ, ∑ r ∈ primResidues T, ‖expSum S ((r : ℝ) / ((∏ a ∈ T, a : ℕ) : ℝ))‖ ^ 2 =
      ∑ x ∈ pts, ‖expSum S x‖ ^ 2) := by
  intro pts
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hq_pos : ∀ T ∈ ℱ, 0 < ∏ a ∈ T, a := fun T hT =>
    Finset.prod_pos (fun a ha => by have := h𝒬2 a ((hℱ_sub T hT).1 ha); omega)
  have hr_pos : ∀ T ∈ ℱ, ∀ r ∈ primResidues T, 1 ≤ r ∧ r < ∏ a ∈ T, a := by
    intro T hT r hr
    obtain ⟨hr_lt, hr_ndvd⟩ := Finset.mem_filter.mp hr
    have hr_lt' : r < ∏ a ∈ T, a := Finset.mem_range.mp hr_lt
    obtain ⟨a, ha⟩ := (hℱ_sub T hT).2.1
    have hr_ne0 : r ≠ 0 := fun h0 => hr_ndvd a ha (h0 ▸ dvd_zero a)
    exact ⟨by omega, hr_lt'⟩
  have hfrac_inj : ∀ T₁ ∈ ℱ, ∀ r₁ ∈ primResidues T₁, ∀ T₂ ∈ ℱ, ∀ r₂ ∈ primResidues T₂,
      (r₁ : ℝ) / ((∏ a ∈ T₁, a : ℕ) : ℝ) = (r₂ : ℝ) / ((∏ a ∈ T₂, a : ℕ) : ℝ) →
      T₁ = T₂ ∧ r₁ = r₂ := by
    intro T₁ hT₁ r₁ hr₁ T₂ hT₂ r₂ hr₂ heq
    set q₁ := ∏ a ∈ T₁, a
    set q₂ := ∏ a ∈ T₂, a
    have hq₁_ne : (q₁ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hq_pos T₁ hT₁))
    have hq₂_ne : (q₂ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hq_pos T₂ hT₂))
    have hcross_r : (r₁ : ℝ) * (q₂ : ℝ) = (r₂ : ℝ) * (q₁ : ℝ) := by
      have := (div_eq_div_iff hq₁_ne hq₂_ne).mp heq
      linarith
    have hcross : r₁ * q₂ = r₂ * q₁ := by exact_mod_cast hcross_r
    have hsub12 : T₁ ⊆ T₂ := by
      intro a ha
      by_contra ha2
      have ha_dvd_q1 : a ∣ q₁ := Finset.dvd_prod_of_mem _ ha
      have ha_cop_q2 : Nat.Coprime a q₂ := Nat.Coprime.prod_right fun b hb =>
        h𝒬_cop ((hℱ_sub T₁ hT₁).1 ha) ((hℱ_sub T₂ hT₂).1 hb) (fun h => ha2 (h ▸ hb))
      have ha_dvd : a ∣ r₁ * q₂ := hcross ▸ dvd_mul_of_dvd_right ha_dvd_q1 r₂
      have ha_dvd_r1 : a ∣ r₁ := ha_cop_q2.dvd_of_dvd_mul_right ha_dvd
      exact (Finset.mem_filter.mp hr₁).2 a ha ha_dvd_r1
    have hsub21 : T₂ ⊆ T₁ := by
      intro a ha
      by_contra ha1
      have ha_dvd_q2 : a ∣ q₂ := Finset.dvd_prod_of_mem _ ha
      have ha_cop_q1 : Nat.Coprime a q₁ := Nat.Coprime.prod_right fun b hb =>
        h𝒬_cop ((hℱ_sub T₂ hT₂).1 ha) ((hℱ_sub T₁ hT₁).1 hb) (fun h => ha1 (h ▸ hb))
      have ha_dvd : a ∣ r₂ * q₁ := hcross.symm ▸ dvd_mul_of_dvd_right ha_dvd_q2 r₁
      have ha_dvd_r2 : a ∣ r₂ := ha_cop_q1.dvd_of_dvd_mul_right ha_dvd
      exact (Finset.mem_filter.mp hr₂).2 a ha ha_dvd_r2
    have hT_eq : T₁ = T₂ := Finset.Subset.antisymm hsub12 hsub21
    subst hT_eq
    have hr_eq : r₁ = r₂ := Nat.eq_of_mul_eq_mul_right (hq_pos T₁ hT₁) hcross
    exact ⟨rfl, hr_eq⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxT
    have hq_p : (0 : ℝ) < ((∏ a ∈ T, a : ℕ) : ℝ) := by exact_mod_cast hq_pos T hT
    have ⟨_, hr_lt⟩ := hr_pos T hT r hr
    constructor
    · positivity
    · rw [div_lt_one hq_p]; exact_mod_cast hr_lt
  · intro x hx y hy hxy m
    obtain ⟨T₁, hT₁, hx1⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨T₂, hT₂, hy2⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hy2
    set q₁ := ∏ a ∈ T₁, a
    set q₂ := ∏ a ∈ T₂, a
    have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq_pos T₁ hT₁
    have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq_pos T₂ hT₂
    have hq₁_le : (q₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (hℱ_sub T₁ hT₁).2.2
    have hq₂_le : (q₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (hℱ_sub T₂ hT₂).2.2
    set num : ℤ := (r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ) - m * ((q₁ : ℤ) * (q₂ : ℤ))
    have hnum_ne : num ≠ 0 := by
      intro h0
      have hdiv_eq : (r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ) - (m : ℝ) = 0 := by
        have h0r : (num : ℝ) = 0 := by exact_mod_cast h0
        have hcomb : (r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ) - (m : ℝ) =
            (num : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
          simp only [num]; push_cast; field_simp [ne_of_gt hq₁_pos, ne_of_gt hq₂_pos]
        rw [hcomb, h0r, zero_div]
      have hx_lt : (r₁ : ℝ) / (q₁ : ℝ) < 1 := by
        rw [div_lt_one hq₁_pos]; exact_mod_cast (hr_pos T₁ hT₁ r₁ hr₁).2
      have hy_lt : (r₂ : ℝ) / (q₂ : ℝ) < 1 := by
        rw [div_lt_one hq₂_pos]; exact_mod_cast (hr_pos T₂ hT₂ r₂ hr₂).2
      have hx_nn : (0 : ℝ) ≤ (r₁ : ℝ) / (q₁ : ℝ) := by positivity
      have hy_nn : (0 : ℝ) ≤ (r₂ : ℝ) / (q₂ : ℝ) := by positivity
      have hm_lt1 : (m : ℝ) < 1 := by linarith
      have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith
      have hm0 : m = 0 := by
        have h1 : m < 1 := by exact_mod_cast hm_lt1
        have h2 : -1 < m := by exact_mod_cast hm_gt
        omega
      subst hm0
      simp only [Int.cast_zero, sub_zero] at hdiv_eq
      exact hxy (sub_eq_zero.mp hdiv_eq)
    have hnum_abs : (1 : ℝ) ≤ |(num : ℝ)| := by
      have : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum_ne
      exact_mod_cast this
    have hcomb : (r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ) - (m : ℝ) =
        (num : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      simp only [num]; push_cast; field_simp [ne_of_gt hq₁_pos, ne_of_gt hq₂_pos]
    rw [hcomb, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
    have hden : (q₁ : ℝ) * (q₂ : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
    calc (1 : ℝ) / (Q : ℝ) ^ 2
        ≤ (1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hq₁_pos hq₂_pos) hden
      _ ≤ |(num : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) :=
          div_le_div_of_nonneg_right hnum_abs (le_of_lt (mul_pos hq₁_pos hq₂_pos))
  · rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.sum_image]
      intro r₁ hr₁ r₂ hr₂ heq
      exact (hfrac_inj T hT r₁ hr₁ T hT r₂ hr₂ heq).2
    · intro T₁ hT₁ T₂ hT₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨r₂, hr₂, heq⟩ := Finset.mem_image.mp hx₂
      exact hne (hfrac_inj T₁ hT₁ r₁ hr₁ T₂ hT₂ r₂ hr₂ heq.symm).1

/-- Composite pairwise-coprime large sieve bound for `IsGood` + pairwise coprime sets. -/
private lemma composite_coprime_sieve_bound (A : Set ℕ) (hA : IsGood A)
    (hA' : A.Pairwise Nat.Coprime) (S 𝒬 : Finset ℕ) (ℱ : Finset (Finset ℕ)) (N Q : ℕ)
    (hN : 1 ≤ N) (hQ : 2 ≤ Q)
    (hS_bounds : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N)
    (hS_A : ∀ n ∈ S, n ∈ A ∧ Q < n)
    (h𝒬_A : ∀ a ∈ 𝒬, a ∈ A ∧ 2 ≤ a ∧ a ≤ Q)
    (hℱ_sub : ∀ T ∈ ℱ, T ⊆ 𝒬 ∧ T.Nonempty ∧ (∏ a ∈ T, a) ≤ Q) :
    (ℱ.card : ℝ) * (S.card : ℝ) ^ 2 ≤ ((Q : ℝ) ^ 2 + 4 * Real.pi * (N : ℝ)) * (S.card : ℝ) := by
  have h𝒬2 : ∀ a ∈ 𝒬, 2 ≤ a := fun a ha => (h𝒬_A a ha).2.1
  have h𝒬_cop : (𝒬 : Set ℕ).Pairwise Nat.Coprime :=
    hA'.mono (fun a ha => (h𝒬_A a ha).1)
  have hsep := composite_farey_sep S 𝒬 ℱ Q hQ h𝒬2 h𝒬_cop hℱ_sub
  set pts : Finset ℝ :=
    ℱ.biUnion (fun T => (primResidues T).image (fun r : ℕ => (r : ℝ) / ((∏ a ∈ T, a : ℕ) : ℝ)))
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hδ : (0 : ℝ) < (1 : ℝ) / (Q : ℝ) ^ 2 := by positivity
  have hδ1 : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
    nlinarith
  have hls := large_sieve_inequality S N hN hS_bounds pts hδ hδ1 hsep.1 hsep.2.1
  rw [one_div_one_div] at hls
  have hlow : (ℱ.card : ℝ) * (S.card : ℝ) ^ 2 ≤
      ∑ T ∈ ℱ, ∑ r ∈ primResidues T, ‖expSum S ((r : ℝ) / ((∏ a ∈ T, a : ℕ) : ℝ))‖ ^ 2 := by
    calc (ℱ.card : ℝ) * (S.card : ℝ) ^ 2
        = ∑ _T ∈ ℱ, (S.card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ ℱ, ∑ r ∈ primResidues T, ‖expSum S ((r : ℝ) / ((∏ a ∈ T, a : ℕ) : ℝ))‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro T hT
          have hT_sub : T ⊆ 𝒬 := (hℱ_sub T hT).1
          apply primResidues_harmonics_ge_sq S T
          · intro a ha; exact h𝒬2 a (hT_sub ha)
          · exact h𝒬_cop.mono (by exact_mod_cast hT_sub)
          · intro a ha
            have haQ := h𝒬_A a (hT_sub ha)
            exact good_coprime_residues_le_half hA hA' haQ.1 haQ.2.1 S
              (fun n hn => ⟨(hS_A n hn).1, lt_of_le_of_lt haQ.2.2 (hS_A n hn).2⟩)
  linarith [hsep.2.2]

/-! ### Part 3: Dyadic Combinatorial Lower Bound & Main Theorem -/

/-- Elementary factorial upper bound: `m! ≤ 2 * (m / 2)^m` for all `m ≥ 1`. -/
private lemma factorial_le_two_mul_half_pow :
    ∀ m : ℕ, 1 ≤ m → (m.factorial : ℝ) ≤ 2 * ((m : ℝ) / 2) ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ j =>
      set m := j + 1
      have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hbern : (2 : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ m := by
        have hpos_inv : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
        have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (m : ℝ) by linarith) m
        have hmul : (m : ℝ) * (1 / (m : ℝ)) = 1 := mul_one_div_cancel (ne_of_gt hm_pos)
        linarith
      have hstep : ((m + 1 : ℕ).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpow_ratio : (((m + 1 : ℕ) : ℝ) / 2) ^ (m + 1) =
          (((m + 1 : ℕ) : ℝ) / 2) * ((m : ℝ) / 2) ^ m * (1 + 1 / (m : ℝ)) ^ m := by
        rw [pow_succ, mul_comm _ ((((m + 1 : ℕ) : ℝ) / 2))]
        rw [mul_assoc, ← mul_pow]
        congr 2
        push_cast
        field_simp [ne_of_gt hm_pos]
      rw [hstep]
      have hnn1 : 0 ≤ ((m + 1 : ℕ) : ℝ) := by positivity
      have hnn2 : 0 ≤ ((m : ℝ) / 2) ^ m := by positivity
      calc ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)
          ≤ ((m + 1 : ℕ) : ℝ) * (2 * ((m : ℝ) / 2) ^ m) :=
            mul_le_mul_of_nonneg_left hih hnn1
        _ = 2 * ((((m + 1 : ℕ) : ℝ) / 2) * ((m : ℝ) / 2) ^ m) * 2 := by ring
        _ ≤ 2 * ((((m + 1 : ℕ) : ℝ) / 2) * ((m : ℝ) / 2) ^ m) * (1 + 1 / (m : ℝ)) ^ m := by
            gcongr
        _ = 2 * (((m + 1 : ℕ) : ℝ) / 2) ^ (m + 1) := by
            rw [hpow_ratio]; ring

/-- Dyadic harmonic sum lower bound: `∑_{j ∈ [j0, (j0+1)*2^m - 1)} 1/(j+1) ≥ m/2`. -/
private lemma harmonic_dyadic_block_ge (j0 : ℕ) :
    ∀ m : ℕ, (m : ℝ) / 2 ≤
      ∑ j ∈ Finset.Ico j0 ((j0 + 1) * 2 ^ m - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    set A := (j0 + 1) * 2 ^ k
    have hA_pos : 1 ≤ A := Nat.mul_pos (Nat.succ_pos j0) (Nat.pos_of_ne_zero (by positivity))
    have hA2 : (j0 + 1) * 2 ^ (k + 1) = 2 * A := by ring
    have hle1 : j0 ≤ A - 1 := by
      have : j0 + 1 ≤ A := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have hle2 : A - 1 ≤ 2 * A - 1 := by omega
    rw [hA2]
    have hsplit : Finset.Ico j0 (2 * A - 1) = Finset.Ico j0 (A - 1) ∪ Finset.Ico (A - 1) (2 * A - 1) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico j0 (A - 1)) (Finset.Ico (A - 1) (2 * A - 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_Ico] at hj1 hj2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (1 : ℝ) / 2 ≤ ∑ j ∈ Finset.Ico (A - 1) (2 * A - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      have hterm : ∀ j ∈ Finset.Ico (A - 1) (2 * A - 1),
          (1 : ℝ) / ((2 * A : ℕ) : ℝ) ≤ (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
        intro j hj
        have hj' := Finset.mem_Ico.mp hj
        apply one_div_le_one_div_of_le
        · exact_mod_cast (by omega : 0 < j + 1)
        · exact_mod_cast (by omega : j + 1 ≤ 2 * A)
      calc (1 : ℝ) / 2
          = ((A : ℝ)) * ((1 : ℝ) / ((2 * A : ℕ) : ℝ)) := by
              have hAp : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
              push_cast; field_simp [hAp]
        _ = ∑ _j ∈ Finset.Ico (A - 1) (2 * A - 1), (1 : ℝ) / ((2 * A : ℕ) : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
              congr 1; exact_mod_cast (by omega : A = 2 * A - 1 - (A - 1))
        _ ≤ ∑ j ∈ Finset.Ico (A - 1) (2 * A - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) :=
              Finset.sum_le_sum hterm
    have hcast : ((k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) / 2 + 1 / 2 := by push_cast; ring
    linarith

/-- Lists of `m` pairwise distinct elements drawn from `U`. -/
private def distinctLists (U : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => (distinctLists U m).biUnion (fun l => (U.filter (fun x => x ∉ l)).image (fun x => x :: l))

private lemma mem_distinctLists_props {U : Finset ℕ} :
    ∀ {m : ℕ} {l : List ℕ}, l ∈ distinctLists U m →
      l.length = m ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ U) := by
  intro m
  induction m with
  | zero =>
    intro l hl
    simp only [distinctLists, Finset.mem_singleton] at hl
    subst hl; simp
  | succ k ih =>
    intro l hl
    simp only [distinctLists, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hl
    obtain ⟨l', hl', x, ⟨hxU, hxnot⟩, rfl⟩ := hl
    obtain ⟨hlen, hnd, hmem⟩ := ih hl'
    refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hxnot, hnd⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hxU
    · exact hmem y hy'

private lemma distinctLists_weight_sum_ge (U : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ x ∈ U, 0 ≤ w x ∧ w x ≤ 1) :
    ∀ m : ℕ, (m : ℝ) ≤ ∑ x ∈ U, w x →
      ((∑ x ∈ U, w x) - (m : ℝ)) ^ m ≤
        ∑ l ∈ distinctLists U m, (l.map w).prod := by
  intro m
  induction m with
  | zero =>
    intro _; simp [distinctLists]
  | succ k ih =>
    intro hm
    have hk : (k : ℝ) ≤ ∑ x ∈ U, w x := by push_cast at hm; linarith
    have hih := ih hk
    have hdisj : Set.PairwiseDisjoint (distinctLists U k : Set (List ℕ))
        (fun l => (U.filter (fun x => x ∉ l)).image (fun x => x :: l)) := by
      intro l₁ _ l₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hl₁
      obtain ⟨x₂, _, heq⟩ := Finset.mem_image.mp hl₂
      exact hne (List.cons.inj heq).2.symm
    simp only [distinctLists]
    rw [Finset.sum_biUnion hdisj]
    have hstep : ∀ l ∈ distinctLists U k,
        ((∑ x ∈ U, w x) - ((k + 1 : ℕ) : ℝ)) * (l.map w).prod ≤
          ∑ l' ∈ (U.filter (fun x => x ∉ l)).image (fun x => x :: l), (l'.map w).prod := by
      intro l hl
      obtain ⟨hlen, _, _⟩ := mem_distinctLists_props hl
      have hinj : Set.InjOn (fun x => x :: l) (U.filter (fun x => x ∉ l) : Set ℕ) := by
        intro x _ y _ hxy; exact (List.cons.inj hxy).1
      rw [Finset.sum_image hinj]
      simp_rw [List.map_cons, List.prod_cons, ← Finset.sum_mul]
      have hprod_nn : 0 ≤ (l.map w).prod := by
        apply List.prod_nonneg
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact (hw x ((mem_distinctLists_props hl).2.2 x hx)).1
      apply mul_le_mul_of_nonneg_right _ hprod_nn
      have hrem : ∑ x ∈ U.filter (fun x => x ∈ l), w x ≤ (k : ℝ) := by
        calc ∑ x ∈ U.filter (fun x => x ∈ l), w x
            ≤ ∑ _x ∈ U.filter (fun x => x ∈ l), (1 : ℝ) :=
              Finset.sum_le_sum (fun x hx => (hw x (Finset.mem_filter.mp hx).1).2)
          _ = ((U.filter (fun x => x ∈ l)).card : ℝ) := by simp
          _ ≤ (l.toFinset.card : ℝ) := by
              exact_mod_cast Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2)
          _ ≤ (l.length : ℝ) := by exact_mod_cast List.toFinset_card_le l
          _ = (k : ℝ) := by exact_mod_cast hlen
      have hsplit := Finset.sum_filter_add_sum_filter_not U (fun x => x ∈ l) w
      push_cast; linarith
    have hsum_le :
        ((∑ x ∈ U, w x) - ((k + 1 : ℕ) : ℝ)) * ∑ l ∈ distinctLists U k, (l.map w).prod ≤
        ∑ l ∈ distinctLists U k,
          ∑ l' ∈ (U.filter (fun x => x ∉ l)).image (fun x => x :: l), (l'.map w).prod := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hstep
    have hbase_nn : 0 ≤ (∑ x ∈ U, w x) - ((k + 1 : ℕ) : ℝ) := by linarith
    have hbase_le : (∑ x ∈ U, w x) - ((k + 1 : ℕ) : ℝ) ≤ (∑ x ∈ U, w x) - (k : ℝ) := by
      push_cast; linarith
    have hpow_le : ((∑ x ∈ U, w x) - ((k + 1 : ℕ) : ℝ)) ^ k ≤ ((∑ x ∈ U, w x) - (k : ℝ)) ^ k :=
      pow_le_pow_left₀ hbase_nn hbase_le k
    calc ((∑ x ∈ U, w x) - ((k + 1 : ℕ) : ℝ)) ^ (k + 1)
        = ((∑ x ∈ U, w x) - ((k + 1 : ℕ) : ℝ)) * ((∑ x ∈ U, w x) - ((k + 1 : ℕ) : ℝ)) ^ k := by
          rw [pow_succ']
      _ ≤ ((∑ x ∈ U, w x) - ((k + 1 : ℕ) : ℝ)) * ∑ l ∈ distinctLists U k, (l.map w).prod :=
          mul_le_mul_of_nonneg_left (le_trans hpow_le hih) hbase_nn
      _ ≤ _ := hsum_le

/-- Each `m`-element subset of `U` has at most `m!` ordered representatives in `distinctLists U m`. -/
private lemma distinctLists_fiber_card_le :
    ∀ (m : ℕ) (U s : Finset ℕ), s.card = m →
      ((distinctLists U m).filter (fun l => l.toFinset = s)).card ≤ m.factorial := by
  intro m
  induction m with
  | zero =>
    intro U s _
    calc ((distinctLists U 0).filter (fun l => l.toFinset = s)).card
        ≤ (distinctLists U 0).card := Finset.card_filter_le _ _
      _ = 1 := by simp [distinctLists]
  | succ k ih =>
    intro U s hs
    have hsub : (distinctLists U (k + 1)).filter (fun l => l.toFinset = s) ⊆
        s.biUnion (fun x =>
          ((distinctLists U k).filter (fun l' => l'.toFinset = s.erase x)).image (fun l' => x :: l')) := by
      intro l hl
      obtain ⟨hl_mem, hl_eq⟩ := Finset.mem_filter.mp hl
      simp only [distinctLists, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hl_mem
      obtain ⟨l', hl', x, ⟨_, hxnot⟩, rfl⟩ := hl_mem
      rw [Finset.mem_biUnion]
      have hx_s : x ∈ s := by rw [← hl_eq]; simp
      refine ⟨x, hx_s, ?_⟩
      rw [Finset.mem_image]
      refine ⟨l', Finset.mem_filter.mpr ⟨hl', ?_⟩, rfl⟩
      ext y
      simp only [List.mem_toFinset, Finset.mem_erase]
      constructor
      · intro hy
        refine ⟨fun h => hxnot (h ▸ hy), ?_⟩
        rw [← hl_eq]; simp [hy]
      · rintro ⟨hne, hys⟩
        rw [← hl_eq] at hys
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hys
        rcases hys with rfl | hy'
        · exact absurd rfl hne
        · exact hy'
    calc ((distinctLists U (k + 1)).filter (fun l => l.toFinset = s)).card
        ≤ (s.biUnion (fun x =>
            ((distinctLists U k).filter (fun l' => l'.toFinset = s.erase x)).image (fun l' => x :: l'))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ x ∈ s, (((distinctLists U k).filter (fun l' => l'.toFinset = s.erase x)).image (fun l' => x :: l')).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ x ∈ s, ((distinctLists U k).filter (fun l' => l'.toFinset = s.erase x)).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ ≤ ∑ _x ∈ s, k.factorial := by
          apply Finset.sum_le_sum
          intro x hx
          apply ih U (s.erase x)
          rw [Finset.card_erase_of_mem hx, hs]; omega
      _ = (k + 1).factorial := by
          rw [Finset.sum_const, hs, smul_eq_mul, Nat.factorial_succ]

/-- Passing from ordered `distinctLists U m` to unordered `U.powersetCard m` divides by at most `m!`. -/
private lemma powersetCard_weight_sum_ge (U : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ x ∈ U, 0 ≤ w x ∧ w x ≤ 1) (m : ℕ) (hm : (m : ℝ) ≤ ∑ x ∈ U, w x) :
    ((∑ x ∈ U, w x) - (m : ℝ)) ^ m ≤
      (m.factorial : ℝ) * ∑ s ∈ U.powersetCard m, ∏ x ∈ s, w x := by
  have h1 := distinctLists_weight_sum_ge U w hw m hm
  have h2 : ∑ l ∈ distinctLists U m, (l.map w).prod ≤
      (m.factorial : ℝ) * ∑ s ∈ U.powersetCard m, ∏ x ∈ s, w x := by
    have hmap : ∀ l ∈ distinctLists U m, l.toFinset ∈ U.powersetCard m := by
      intro l hl
      obtain ⟨hlen, hnd, hmem⟩ := mem_distinctLists_props hl
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => hmem x (List.mem_toFinset.mp hx), ?_⟩
      rw [List.toFinset_card_of_nodup hnd, hlen]
    have hprod_nodup : ∀ l : List ℕ, l.Nodup → (l.map w).prod = ∏ x ∈ l.toFinset, w x := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t iht =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.prod_cons, List.toFinset_cons,
          Finset.prod_insert (by simp [hnd.1]), iht hnd.2]
    have hprod_eq : ∀ l ∈ distinctLists U m, (l.map w).prod = ∏ x ∈ l.toFinset, w x :=
      fun l hl => hprod_nodup l (mem_distinctLists_props hl).2.1
    calc ∑ l ∈ distinctLists U m, (l.map w).prod
        = ∑ l ∈ distinctLists U m, ∏ x ∈ l.toFinset, w x :=
          Finset.sum_congr rfl hprod_eq
      _ = ∑ s ∈ U.powersetCard m,
            ∑ l ∈ (distinctLists U m).filter (fun l => l.toFinset = s), ∏ x ∈ l.toFinset, w x := by
          rw [Finset.sum_fiberwise_of_maps_to hmap]
      _ = ∑ s ∈ U.powersetCard m,
            (((distinctLists U m).filter (fun l => l.toFinset = s)).card : ℝ) * ∏ x ∈ s, w x := by
          apply Finset.sum_congr rfl
          intro s _
          have hconst : ∀ l ∈ (distinctLists U m).filter (fun l => l.toFinset = s),
              ∏ x ∈ l.toFinset, w x = ∏ x ∈ s, w x := fun l hl => by
            rw [(Finset.mem_filter.mp hl).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ U.powersetCard m, (m.factorial : ℝ) * ∏ x ∈ s, w x := by
          apply Finset.sum_le_sum
          intro s hs
          have hs_sub := (Finset.mem_powersetCard.mp hs).1
          have hs_card := (Finset.mem_powersetCard.mp hs).2
          have hprod_nn : 0 ≤ ∏ x ∈ s, w x :=
            Finset.prod_nonneg (fun x hx => (hw x (hs_sub hx)).1)
          apply mul_le_mul_of_nonneg_right _ hprod_nn
          exact_mod_cast distinctLists_fiber_card_le m U s hs_card
      _ = (m.factorial : ℝ) * ∑ s ∈ U.powersetCard m, ∏ x ∈ s, w x := by
          rw [Finset.mul_sum]
  linarith

/-- Elementary bound `n ^ 4 < 25 ^ n` for all `n ≥ 10`. -/
private lemma pow_four_lt_twentyfive_pow : ∀ n : ℕ, 10 ≤ n → n ^ 4 < 25 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 10 ≤ k
    · have hih := ih hk
      have h1 : (k + 1) ^ 4 ≤ 16 * k ^ 4 := by
        have hle : k + 1 ≤ 2 * k := by omega
        calc (k + 1) ^ 4 ≤ (2 * k) ^ 4 := Nat.pow_le_pow_left hle 4
          _ = 16 * k ^ 4 := by ring
      calc (k + 1) ^ 4 ≤ 16 * k ^ 4 := h1
        _ < 25 * 25 ^ k := by omega
        _ = 25 ^ (k + 1) := by ring
    · have : k = 9 := by omega
      subst this; norm_num

/-- Elementary bound `n ^ 2 < 2 ^ n` for all `n ≥ 5`. -/
private lemma sq_lt_two_pow : ∀ n : ℕ, 5 ≤ n → n ^ 2 < 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 5 ≤ k
    · have hih := ih hk
      have h1 : (k + 1) ^ 2 < 2 * k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 < 2 * k ^ 2 := h1
        _ < 2 * 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by ring
    · have : k = 4 := by omega
      subst this; norm_num

/-- `1 - 2 ^ (-2/3 : ℝ) ≥ 1/3`. -/
private lemma one_sub_two_rpow_neg_two_thirds_ge :
    (1 : ℝ) / 3 ≤ 1 - (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
  suffices h : (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 2 / 3 by linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
  have hcube : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) ≤ (2 / 3 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  nlinarith [sq_nonneg ((2 : ℝ) ^ (-(2 / 3 : ℝ))), sq_nonneg ((2 : ℝ) ^ (-(2 / 3 : ℝ)) - 2 / 3)]

/-- `(2 : ℝ) ^ (-(2/3 : ℝ)) ≥ 1/2`. -/
private lemma half_le_two_rpow_neg_two_thirds :
    (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
  have h1 : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_neg_one] at h1
  linarith

end Helpers

set_option maxHeartbeats 800000 in
/--
Let $A$ be a set of natural numbers with the property that there are no distinct $a,b,c \in A$ such
that $a \mid (b+c)$ and $b,c > a$. If all elements in $A$ are pairwise coprime then
$$\lvert A\cap\{1,\ldots,N\}\rvert \ll N^{2/3}/\log N$$
for infinitely many $N$.
-/
theorem erdos_12.variants.baier (A : Set ℕ) (hA : IsGood A) (hA' : A.Pairwise Nat.Coprime) :
    ∃ C > (0 : ℝ),
      {N : ℕ | (A ∩ Icc 1 N).ncard ≤ C * (N : ℝ) ^ (2 / 3 : ℝ) / (N : ℝ).log}.Infinite := by
  classical
  refine ⟨600, by norm_num, ?_⟩
  by_contra hfin
  rw [Set.not_infinite] at hfin
  -- Obtain threshold B ≥ 100 such that for all N ≥ B, (A ∩ Icc 1 N).ncard > 600 * N^(2/3) / log N
  have hbdd : ∃ B : ℕ, 100 ≤ B ∧ ∀ N : ℕ, B ≤ N →
      600 * (N : ℝ) ^ (2 / 3 : ℝ) / (N : ℝ).log < ((A ∩ Icc 1 N).ncard : ℝ) := by
    obtain ⟨M0, hM0⟩ := hfin.bddAbove
    refine ⟨max (M0 + 1) 100, le_max_right _ _, fun N hN => ?_⟩
    by_contra hle
    push Not at hle
    have hmem : N ∈ {N : ℕ | ((A ∩ Icc 1 N).ncard : ℝ) ≤ 600 * (N : ℝ) ^ (2 / 3 : ℝ) / (N : ℝ).log} := hle
    have := hM0 hmem
    omega
  obtain ⟨B, hB100, hB⟩ := hbdd
  -- Fix j0 = B, m = 2 ^ j0 + 100, K = (j0 + 1) * 2 ^ m, Z = 2 ^ K, Q = 2 ^ (2 * m * K), N = Q ^ 2
  obtain ⟨j0, hj0_eq⟩ : ∃ j0 : ℕ, j0 = B := ⟨B, rfl⟩
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, m = 2 ^ j0 + 100 := ⟨2 ^ j0 + 100, rfl⟩
  obtain ⟨K, hK_eq⟩ : ∃ K : ℕ, K = (j0 + 1) * 2 ^ m := ⟨(j0 + 1) * 2 ^ m, rfl⟩
  obtain ⟨Z, hZ_eq⟩ : ∃ Z : ℕ, Z = 2 ^ K := ⟨2 ^ K, rfl⟩
  obtain ⟨Q, hQ_eq⟩ : ∃ Q : ℕ, Q = 2 ^ (2 * m * K) := ⟨2 ^ (2 * m * K), rfl⟩
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = Q ^ 2 := ⟨Q ^ 2, rfl⟩
  have hj0_ge_100 : 100 ≤ j0 := by omega
  have hm100 : 100 ≤ m := by rw [hm_eq]; exact Nat.le_add_left 100 (2 ^ j0)
  have hj0_le_pow : j0 ≤ 2 ^ j0 := Nat.le_of_lt Nat.lt_two_pow_self
  have h2j0_ge_B : B ≤ 2 ^ j0 := by omega
  have h2j0_le_m : 2 ^ j0 ≤ m := by rw [hm_eq]; exact Nat.le_add_right (2 ^ j0) 100
  have hj01_le_m : j0 + 1 ≤ m := by omega
  have hK_ge_j0 : j0 + 1 ≤ K := by rw [hK_eq]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hK_ge_100 : 100 ≤ K := by omega
  have hZ_ge_2 : 2 ≤ Z := by
    rw [hZ_eq]
    have : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have hQ_ge_2 : 2 ≤ Q := by
    rw [hQ_eq]
    have : 2 ^ 1 ≤ 2 ^ (2 * m * K) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    simpa using this
  have hQ_pos_r : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
  have hlogQ_eq : Real.log (Q : ℝ) = ((2 * m * K : ℕ) : ℝ) * Real.log 2 := by
    rw [hQ_eq]; simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogQ_pos : (0 : ℝ) < Real.log (Q : ℝ) := by
    rw [hlogQ_eq]
    have : (0 : ℝ) < ((2 * m * K : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < 2 * m * K)
    positivity
  have hlogQ_le : Real.log (Q : ℝ) ≤ ((2 * m * K : ℕ) : ℝ) := by
    rw [hlogQ_eq]
    have hnn : (0 : ℝ) ≤ ((2 * m * K : ℕ) : ℝ) := by positivity
    nlinarith
  -- Helper: finite counting function A_cnt n = (A ∩ Icc 1 n).ncard
  have hncard_eq : ∀ n : ℕ, (A ∩ Icc 1 n).ncard = ((Finset.Icc 1 n).filter (· ∈ A)).card := by
    intro n
    have hset : A ∩ Icc 1 n = (((Finset.Icc 1 n).filter (· ∈ A) : Finset ℕ) : Set ℕ) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]; tauto
    rw [hset, Set.ncard_coe_finset]
  -- Define U = A ∩ Ioc (2^j0) Z, 𝒬 = A ∩ Icc 2 Q, S = A ∩ Ioc Q N
  set U : Finset ℕ := (Finset.Ioc (2 ^ j0) Z).filter (· ∈ A)
  set 𝒬 : Finset ℕ := (Finset.Icc 2 Q).filter (· ∈ A)
  set S : Finset ℕ := (Finset.Ioc Q N).filter (· ∈ A)
  -- Step 1: Lower bound on S0 = ∑ a ∈ U, (a : ℝ) ^ (-(2/3 : ℝ))
  set w : ℕ → ℝ := fun a => (a : ℝ) ^ (-(2 / 3 : ℝ))
  have hw_bounds : ∀ a ∈ U, 0 ≤ w a ∧ w a ≤ 1 := by
    intro a ha
    have ha1 : 1 ≤ a := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1
      have : 1 ≤ 2 ^ j0 := Nat.one_le_two_pow
      omega
    refine ⟨by positivity, ?_⟩
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ha1) (by norm_num)
  have hS0_ge : (100 : ℝ) * (m : ℝ) - (2 ^ j0 : ℝ) ≤ ∑ a ∈ U, w a := by
    -- Partition U into dyadic blocks Ioc (2^j) (2^(j+1)) for j ∈ Ico j0 K
    have hU_part : U = (Finset.Ico j0 K).biUnion (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A)) := by
      ext a
      simp only [U, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, haA⟩
        have hpos : 0 < a := lt_of_le_of_lt (Nat.zero_le _) hlo
        set j := Nat.log 2 (a - 1)
        have h2j_le : 2 ^ j ≤ a - 1 := Nat.pow_log_le_self 2 (by omega)
        have ha1_lt : a - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) (a - 1)
        have hj_ge : j0 ≤ j := by
          by_contra hlt
          have h1 : j + 1 ≤ j0 := by omega
          have h2 : 2 ^ (j + 1) ≤ 2 ^ j0 := Nat.pow_le_pow_right (by omega) h1
          omega
        have hj_lt : j < K := by
          by_contra hge
          have h1 : K ≤ j := by omega
          have h2 : 2 ^ K ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) h1
          omega
        exact ⟨j, ⟨hj_ge, hj_lt⟩, ⟨by omega, by omega⟩, haA⟩
      · rintro ⟨j, ⟨hj_ge, hj_lt⟩, ⟨hlo, hhi⟩, haA⟩
        have h1 : 2 ^ j0 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj_ge
        have h2 : 2 ^ (j + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
        exact ⟨⟨by omega, by omega⟩, haA⟩
    have hU_disj : Set.PairwiseDisjoint (Finset.Ico j0 K : Set ℕ)
        (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A)) := by
      intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha₁).1
      have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha₂).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    -- Define c j = ((Finset.Icc 1 (2^j)).filter (· ∈ A)).card
    set c : ℕ → ℝ := fun j => (((Finset.Icc 1 (2 ^ j)).filter (· ∈ A)).card : ℝ)
    have hblock_card : ∀ j : ℕ,
        (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A)).card : ℝ) = c (j + 1) - c j := by
      intro j
      have hsplit : (Finset.Icc 1 (2 ^ (j + 1))).filter (· ∈ A) =
          (Finset.Icc 1 (2 ^ j)).filter (· ∈ A) ∪ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A) := by
        ext a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have h2 : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        constructor
        · rintro ⟨⟨ha1, ha2⟩, haA⟩
          by_cases hle : a ≤ 2 ^ j
          · exact Or.inl ⟨⟨ha1, hle⟩, haA⟩
          · exact Or.inr ⟨⟨by omega, ha2⟩, haA⟩
        · rintro (⟨⟨ha1, ha2⟩, haA⟩ | ⟨⟨ha1, ha2⟩, haA⟩)
          · exact ⟨⟨ha1, by omega⟩, haA⟩
          · exact ⟨⟨by omega, ha2⟩, haA⟩
      have hdj : Disjoint ((Finset.Icc 1 (2 ^ j)).filter (· ∈ A))
          ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A)) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha1).1).2
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha2).1).1
        omega
      have hcard := Finset.card_union_of_disjoint hdj
      rw [← hsplit] at hcard
      have hcard_r : c (j + 1) = c j + (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter (· ∈ A)).card : ℝ) := by
        dsimp only [c]; exact_mod_cast hcard
      linarith
    have hsum_dyadic : ∑ j ∈ Finset.Ico j0 K, w (2 ^ (j + 1)) * (c (j + 1) - c j) ≤ ∑ a ∈ U, w a := by
      rw [hU_part, Finset.sum_biUnion hU_disj]
      apply Finset.sum_le_sum
      intro j _
      rw [← hblock_card j, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro a ha
      have ha_le : a ≤ 2 ^ (j + 1) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).2
      have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast ha_pos) (by exact_mod_cast ha_le) (by norm_num)
    -- Summation by parts on j ∈ Ico j0 K
    have hpart_sum :
        ∑ j ∈ Finset.Ico j0 K, w (2 ^ (j + 1)) * (c (j + 1) - c j) =
        ∑ j ∈ Finset.Ico j0 (K - 1), c (j + 1) * (w (2 ^ (j + 1)) - w (2 ^ (j + 2))) +
        c K * w (2 ^ K) - c j0 * w (2 ^ (j0 + 1)) := by
      have hK_gt : j0 < K := by omega
      have h1 : ∑ j ∈ Finset.Ico j0 K, w (2 ^ (j + 1)) * (c (j + 1) - c j) =
          ∑ j ∈ Finset.Ico j0 K, w (2 ^ (j + 1)) * c (j + 1) -
          ∑ j ∈ Finset.Ico j0 K, w (2 ^ (j + 1)) * c j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      have h2 : ∑ j ∈ Finset.Ico j0 K, w (2 ^ (j + 1)) * c (j + 1) =
          ∑ j ∈ Finset.Ico j0 (K - 1), w (2 ^ (j + 1)) * c (j + 1) + w (2 ^ K) * c K := by
        have hIco : Finset.Ico j0 K = insert (K - 1) (Finset.Ico j0 (K - 1)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        have hK1 : K - 1 + 1 = K := by omega
        rw [hK1, add_comm]
      have h3 : ∑ j ∈ Finset.Ico j0 K, w (2 ^ (j + 1)) * c j =
          w (2 ^ (j0 + 1)) * c j0 + ∑ j ∈ Finset.Ico j0 (K - 1), w (2 ^ (j + 2)) * c (j + 1) := by
        have hIco : Finset.Ico j0 K = insert j0 (Finset.Ico (j0 + 1) K) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        congr 1
        refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj
          have h1 : j - 1 + 1 = j := by omega
          have h2 : j - 1 + 2 = j + 1 := by omega
          rw [h1, h2]
      rw [h1, h2, h3]
      have hsub : ∑ j ∈ Finset.Ico j0 (K - 1), w (2 ^ (j + 1)) * c (j + 1) -
          ∑ j ∈ Finset.Ico j0 (K - 1), w (2 ^ (j + 2)) * c (j + 1) =
          ∑ j ∈ Finset.Ico j0 (K - 1), c (j + 1) * (w (2 ^ (j + 1)) - w (2 ^ (j + 2))) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      linarith
    have hcK_nn : 0 ≤ c K * w (2 ^ K) := by positivity
    have hcj0_le : c j0 * w (2 ^ (j0 + 1)) ≤ (2 ^ j0 : ℝ) := by
      have hc_le : c j0 ≤ (2 ^ j0 : ℝ) := by
        have hcard : ((Finset.Icc 1 (2 ^ j0)).filter (· ∈ A)).card ≤ (Finset.Icc 1 (2 ^ j0)).card :=
          Finset.card_filter_le _ _
        rw [Nat.card_Icc] at hcard
        dsimp only [c]
        exact_mod_cast le_trans hcard (by omega : 2 ^ j0 + 1 - 1 ≤ 2 ^ j0)
      have hw_le : w (2 ^ (j0 + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (j0 + 1))) (by norm_num)
      have hc_nn : 0 ≤ c j0 := by positivity
      nlinarith
    have hmain_sum : (100 : ℝ) * (m : ℝ) ≤
        ∑ j ∈ Finset.Ico j0 (K - 1), c (j + 1) * (w (2 ^ (j + 1)) - w (2 ^ (j + 2))) := by
      have hterm : ∀ j ∈ Finset.Ico j0 (K - 1),
          (200 : ℝ) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤
            c (j + 1) * (w (2 ^ (j + 1)) - w (2 ^ (j + 2))) := by
        intro j hj
        have hj_ge : j0 ≤ j := (Finset.mem_Ico.mp hj).1
        have h2j1_ge_B : B ≤ 2 ^ (j + 1) :=
          le_trans h2j0_ge_B (Nat.pow_le_pow_right (by omega) (by omega))
        have hc_gt : 600 * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (2 / 3 : ℝ) / Real.log ((2 ^ (j + 1) : ℕ) : ℝ) < c (j + 1) := by
          have := hB (2 ^ (j + 1)) h2j1_ge_B
          rw [hncard_eq] at this
          exact this
        have hw_diff : w (2 ^ (j + 1)) - w (2 ^ (j + 2)) =
            w (2 ^ (j + 1)) * (1 - (2 : ℝ) ^ (-(2 / 3 : ℝ))) := by
          simp only [w, Nat.cast_pow, Nat.cast_ofNat]
          have h2j2 : ((2 : ℝ) ^ (j + 2)) = ((2 : ℝ) ^ (j + 1)) * 2 := by ring
          rw [h2j2, Real.mul_rpow (by positivity) (by positivity)]
          ring
        have hw_mul : ((2 ^ (j + 1) : ℕ) : ℝ) ^ (2 / 3 : ℝ) * w (2 ^ (j + 1)) = 1 := by
          simp only [w]
          rw [← Real.rpow_add (by positivity)]
          norm_num
        have hlog_eq : Real.log ((2 ^ (j + 1) : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
          simp [Real.log_pow]
        have hlog_pos : 0 < Real.log ((2 ^ (j + 1) : ℕ) : ℝ) := by
          rw [hlog_eq]; positivity
        have hdiff_ge : (1 : ℝ) / 3 * w (2 ^ (j + 1)) ≤ w (2 ^ (j + 1)) - w (2 ^ (j + 2)) := by
          rw [hw_diff]
          have hnn : 0 ≤ w (2 ^ (j + 1)) := by positivity
          have hge := one_sub_two_rpow_neg_two_thirds_ge
          nlinarith
        have hstep1 : 200 / Real.log ((2 ^ (j + 1) : ℕ) : ℝ) ≤
            c (j + 1) * (w (2 ^ (j + 1)) - w (2 ^ (j + 2))) := by
          have hc_nn : 0 ≤ c (j + 1) := by positivity
          have hprod : (600 * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (2 / 3 : ℝ) / Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) *
              ((1 : ℝ) / 3 * w (2 ^ (j + 1))) = 200 / Real.log ((2 ^ (j + 1) : ℕ) : ℝ) := by
            calc (600 * ((2 ^ (j + 1) : ℕ) : ℝ) ^ (2 / 3 : ℝ) / Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) *
                  ((1 : ℝ) / 3 * w (2 ^ (j + 1)))
                = (200 / Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) *
                  (((2 ^ (j + 1) : ℕ) : ℝ) ^ (2 / 3 : ℝ) * w (2 ^ (j + 1))) := by ring
              _ = 200 / Real.log ((2 ^ (j + 1) : ℕ) : ℝ) := by rw [hw_mul, mul_one]
          rw [← hprod]
          exact mul_le_mul (le_of_lt hc_gt) hdiff_ge (by positivity) hc_nn
        have hlog_le : Real.log ((2 ^ (j + 1) : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
          rw [hlog_eq]
          have hnn : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
          nlinarith
        have hstep2 : (200 : ℝ) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ 200 / Real.log ((2 ^ (j + 1) : ℕ) : ℝ) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (by norm_num) hlog_pos hlog_le
        linarith
      calc (100 : ℝ) * (m : ℝ)
          = 200 * ((m : ℝ) / 2) := by ring
        _ ≤ 200 * ∑ j ∈ Finset.Ico j0 (K - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
            have := harmonic_dyadic_block_ge j0 m
            rw [hK_eq]
            linarith
        _ = ∑ j ∈ Finset.Ico j0 (K - 1), (200 : ℝ) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ ∑ j ∈ Finset.Ico j0 (K - 1), c (j + 1) * (w (2 ^ (j + 1)) - w (2 ^ (j + 2))) :=
            Finset.sum_le_sum hterm
    linarith
  -- Step 2: Lower bound on ∑ s ∈ U.powersetCard m, ∏ x ∈ s, w x
  have hS0_sub : (50 : ℝ) * (m : ℝ) ≤ (∑ a ∈ U, w a) - (m : ℝ) := by
    have h2j0 : (2 ^ j0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2j0_le_m
    linarith
  have hpowset_sum : (100 : ℝ) ^ m / 2 ≤ ∑ s ∈ U.powersetCard m, ∏ x ∈ s, w x := by
    have hps := powersetCard_weight_sum_ge U w hw_bounds m (by linarith)
    have hfac := factorial_le_two_mul_half_pow m (by omega)
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have h1 : ((50 : ℝ) * (m : ℝ)) ^ m ≤ ((∑ a ∈ U, w a) - (m : ℝ)) ^ m :=
      pow_le_pow_left₀ (by positivity) hS0_sub m
    have h2 : (100 : ℝ) ^ m / 2 * (m.factorial : ℝ) ≤ ((50 : ℝ) * (m : ℝ)) ^ m := by
      calc (100 : ℝ) ^ m / 2 * (m.factorial : ℝ)
          ≤ (100 : ℝ) ^ m / 2 * (2 * ((m : ℝ) / 2) ^ m) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = (100 : ℝ) ^ m * ((m : ℝ) / 2) ^ m := by ring
        _ = ((50 : ℝ) * (m : ℝ)) ^ m := by rw [← mul_pow]; congr 1; ring
    have h3 : (100 : ℝ) ^ m / 2 * (m.factorial : ℝ) ≤
        (m.factorial : ℝ) * ∑ s ∈ U.powersetCard m, ∏ x ∈ s, w x := le_trans h2 (le_trans h1 hps)
    nlinarith
  -- Step 3: Construct ℱ = {insert b s | s ∈ U.powersetCard m, b ∈ A ∩ Ioc Z (Q / ∏ x ∈ s, x)}
  set ℱ : Finset (Finset ℕ) :=
    (U.powersetCard m).biUnion (fun s =>
      ((Finset.Ioc Z (Q / (∏ x ∈ s, x))).filter (· ∈ A)).image (fun b => insert b s))
  -- Every T ∈ ℱ has T ⊆ 𝒬, T.Nonempty, and ∏ a ∈ T, a ≤ Q
  have hU_sub_Q : U ⊆ 𝒬 := by
    intro a ha
    obtain ⟨haIoc, haA⟩ := Finset.mem_filter.mp ha
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp haIoc
    have h1 : 2 ≤ 2 ^ j0 := by
      have : 2 ^ 1 ≤ 2 ^ j0 := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have h2 : Z ≤ Q := by rw [hZ_eq, hQ_eq]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, haA⟩
  have hℱ_props : ∀ T ∈ ℱ, T ⊆ 𝒬 ∧ T.Nonempty ∧ (∏ a ∈ T, a) ≤ Q := by
    intro T hT
    obtain ⟨s, hs, hTs⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hTs
    obtain ⟨hs_sub, _⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨hb_Ioc, hbA⟩ := Finset.mem_filter.mp hb
    obtain ⟨hb_gt, hb_le⟩ := Finset.mem_Ioc.mp hb_Ioc
    have hb_not_s : b ∉ s := fun hbs => by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hs_sub hbs)).1).2
      omega
    have hprod_pos : 0 < ∏ x ∈ s, x := Finset.prod_pos (fun x hx => by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hs_sub hx)).1).1
      omega)
    have hb_le_Q : b ≤ Q := le_trans hb_le (Nat.div_le_self Q _)
    refine ⟨?_, Finset.insert_nonempty b s, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | has
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hb_le_Q⟩, hbA⟩
      · exact hU_sub_Q (hs_sub has)
    · rw [Finset.prod_insert hb_not_s]
      calc b * ∏ x ∈ s, x ≤ (Q / ∏ x ∈ s, x) * ∏ x ∈ s, x := Nat.mul_le_mul_right _ hb_le
        _ ≤ Q := Nat.div_mul_le_self Q _
  -- Lower bound on ℱ.card
  have hℱ_card_ge : (50 : ℝ) * (100 : ℝ) ^ m * ((Q : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ)) ≤ (ℱ.card : ℝ) := by
    -- The biUnion is disjoint because b > Z ≥ x for all x ∈ s, so b = max(insert b s) and s = (insert b s).erase b
    have hℱ_disj : Set.PairwiseDisjoint (U.powersetCard m : Set (Finset ℕ))
        (fun s => ((Finset.Ioc Z (Q / (∏ x ∈ s, x))).filter (· ∈ A)).image (fun b => insert b s)) := by
      intro s₁ hs₁ s₂ hs₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro T hT₁ hT₂
      obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hT₁
      obtain ⟨b₂, hb₂, heq⟩ := Finset.mem_image.mp hT₂
      have hs₁_sub := (Finset.mem_powersetCard.mp hs₁).1
      have hs₂_sub := (Finset.mem_powersetCard.mp hs₂).1
      have hb₁_gt : Z < b₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb₁).1).1
      have hb₂_gt : Z < b₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb₂).1).1
      have hb₁_eq_b₂ : b₁ = b₂ := by
        have hmem : b₁ ∈ insert b₂ s₂ := heq ▸ Finset.mem_insert_self b₁ s₁
        rcases Finset.mem_insert.mp hmem with rfl | h2
        · rfl
        · have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hs₂_sub h2)).1).2; omega
      subst hb₁_eq_b₂
      have hb_not1 : b₁ ∉ s₁ := fun h => by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hs₁_sub h)).1).2; omega
      have hb_not2 : b₁ ∉ s₂ := fun h => by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hs₂_sub h)).1).2; omega
      have hs_eq : s₂ = s₁ := by
        have := congrArg (fun T => T.erase b₁) heq
        simpa [Finset.erase_insert hb_not1, Finset.erase_insert hb_not2] using this
      exact hne hs_eq.symm
    have hcard_eq : ℱ.card = ∑ s ∈ U.powersetCard m,
        ((Finset.Ioc Z (Q / (∏ x ∈ s, x))).filter (· ∈ A)).card := by
      rw [Finset.card_biUnion hℱ_disj]
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.card_image_of_injOn]
      intro b₁ hb₁ b₂ hb₂ heq
      dsimp only at heq
      have hs_sub := (Finset.mem_powersetCard.mp hs).1
      have hb₁_gt : Z < b₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb₁).1).1
      have hmem : b₁ ∈ insert b₂ s := heq ▸ Finset.mem_insert_self b₁ s
      rcases Finset.mem_insert.mp hmem with rfl | h2
      · rfl
      · have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hs_sub h2)).1).2; omega
    have hterm_ge : ∀ s ∈ U.powersetCard m,
        100 * ((Q : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ)) * (∏ x ∈ s, w x) ≤
          (((Finset.Ioc Z (Q / (∏ x ∈ s, x))).filter (· ∈ A)).card : ℝ) := by
      intro s hs
      obtain ⟨hs_sub, hs_card⟩ := Finset.mem_powersetCard.mp hs
      obtain ⟨P, hP_eq⟩ : ∃ P : ℕ, P = ∏ x ∈ s, x := ⟨∏ x ∈ s, x, rfl⟩
      obtain ⟨R, hR_eq⟩ : ∃ R : ℕ, R = Q / P := ⟨Q / P, rfl⟩
      rw [← hP_eq, ← hR_eq]
      have hP_pos : 0 < P := by
        rw [hP_eq]
        exact Finset.prod_pos (fun x hx => by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hs_sub hx)).1).1; omega)
      have hP_le : P ≤ 2 ^ (m * K) := by
        calc P = ∏ x ∈ s, x := hP_eq
          _ ≤ ∏ _x ∈ s, Z := Finset.prod_le_prod
              (fun x hx => (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hs_sub hx)).1).2)
          _ = Z ^ m := by rw [Finset.prod_const, hs_card]
          _ = 2 ^ (m * K) := by rw [hZ_eq, ← pow_mul, mul_comm]
      have hQ_mul : Q = 2 ^ (m * K) * 2 ^ (m * K) := by
        rw [hQ_eq, ← pow_add]; congr 1; ring
      have hR_ge : 2 ^ (m * K) ≤ R := by
        rw [hR_eq, Nat.le_div_iff_mul_le hP_pos]
        calc 2 ^ (m * K) * P ≤ 2 ^ (m * K) * 2 ^ (m * K) := Nat.mul_le_mul_left _ hP_le
          _ = Q := hQ_mul.symm
      have hZ_lt_R : Z < R := by
        have h1 : 2 ^ K < 2 ^ (m * K) := Nat.pow_lt_pow_right (by omega) (by nlinarith)
        rw [hZ_eq]; exact lt_of_lt_of_le h1 hR_ge
      have hR_ge_B : B ≤ R := by
        have h1 : 2 ^ j0 ≤ 2 ^ (m * K) := Nat.pow_le_pow_right (by omega) (by nlinarith)
        exact le_trans h2j0_ge_B (le_trans h1 hR_ge)
      have hR_le_Q : R ≤ Q := by rw [hR_eq]; exact Nat.div_le_self Q P
      have hR_pos_r : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
      have hP_pos_r : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
      have hR_ge_half : (Q : ℝ) / (2 * (P : ℝ)) ≤ (R : ℝ) := by
        have h1 : Q < (R + 1) * P := by
          rw [hR_eq]
          have := Nat.lt_div_mul_add (a := Q) hP_pos
          linarith
        have h1r : (Q : ℝ) ≤ ((R : ℝ) + 1) * (P : ℝ) := by exact_mod_cast le_of_lt h1
        have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      -- Relate Ioc Z R count to Icc 1 R minus Icc 1 Z
      have hdiff_card : (((Finset.Icc 1 R).filter (· ∈ A)).card : ℝ) - (Z : ℝ) ≤
          (((Finset.Ioc Z R).filter (· ∈ A)).card : ℝ) := by
        have hsplit : (Finset.Icc 1 R).filter (· ∈ A) =
            (Finset.Icc 1 Z).filter (· ∈ A) ∪ (Finset.Ioc Z R).filter (· ∈ A) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨ha1, ha2⟩, haA⟩
            by_cases hle : a ≤ Z
            · exact Or.inl ⟨⟨ha1, hle⟩, haA⟩
            · exact Or.inr ⟨⟨by omega, ha2⟩, haA⟩
          · rintro (⟨⟨ha1, ha2⟩, haA⟩ | ⟨⟨ha1, ha2⟩, haA⟩)
            · exact ⟨⟨ha1, by omega⟩, haA⟩
            · exact ⟨⟨by omega, ha2⟩, haA⟩
        have hdj : Disjoint ((Finset.Icc 1 Z).filter (· ∈ A)) ((Finset.Ioc Z R).filter (· ∈ A)) := by
          rw [Finset.disjoint_left]; intro a ha1 ha2
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha1).1).2
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha2).1).1
          omega
        have hcard := Finset.card_union_of_disjoint hdj
        rw [← hsplit] at hcard
        have hZ_bound : ((Finset.Icc 1 Z).filter (· ∈ A)).card ≤ Z := by
          calc ((Finset.Icc 1 Z).filter (· ∈ A)).card ≤ (Finset.Icc 1 Z).card := Finset.card_filter_le _ _
            _ = Z := by rw [Nat.card_Icc]; omega
        have hcard_r : (((Finset.Icc 1 R).filter (· ∈ A)).card : ℝ) =
            (((Finset.Icc 1 Z).filter (· ∈ A)).card : ℝ) + (((Finset.Ioc Z R).filter (· ∈ A)).card : ℝ) := by
          exact_mod_cast hcard
        have hZb_r : (((Finset.Icc 1 Z).filter (· ∈ A)).card : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ_bound
        linarith
      -- Lower bound from hB R
      have hBR : 600 * (R : ℝ) ^ (2 / 3 : ℝ) / Real.log (R : ℝ) < (((Finset.Icc 1 R).filter (· ∈ A)).card : ℝ) := by
        have := hB R hR_ge_B; rw [hncard_eq] at this; exact this
      have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
      have hlogR_le : Real.log (R : ℝ) ≤ Real.log (Q : ℝ) :=
        Real.log_le_log hR_pos_r (by exact_mod_cast hR_le_Q)
      have hBR_Q : 600 * (R : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ) ≤ (((Finset.Icc 1 R).filter (· ∈ A)).card : ℝ) := by
        have h1 : 600 * (R : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ) ≤
            600 * (R : ℝ) ^ (2 / 3 : ℝ) / Real.log (R : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogR_pos hlogR_le
        linarith
      -- Show Z ≤ 200 * R^(2/3) / log Q (actually Z * log Q ≤ R^(2/3))
      have hZ_small : (Z : ℝ) ≤ 200 * (R : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ) := by
        rw [le_div_iff₀ hlogQ_pos]
        have hZ_logQ_le : (Z : ℝ) * Real.log (Q : ℝ) ≤ (2 ^ (3 * K) : ℝ) := by
          have h2mK : (2 * m * K : ℕ) ≤ 2 ^ (2 * K) := by
            have hm_le_K : m ≤ K := by
              rw [hK_eq]
              exact le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_mul_of_pos_left _ (Nat.succ_pos j0))
            have h1 : 2 * m * K ≤ (2 * K) ^ 2 := by nlinarith only [hm_le_K]
            have h2 : (2 * K) ^ 2 < 2 ^ (2 * K) := sq_lt_two_pow (2 * K) (by omega)
            omega
          calc (Z : ℝ) * Real.log (Q : ℝ)
              ≤ (Z : ℝ) * ((2 * m * K : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hlogQ_le (by positivity)
            _ = (2 ^ K : ℝ) * ((2 * m * K : ℕ) : ℝ) := by rw [hZ_eq]; push_cast; rfl
            _ ≤ (2 ^ K : ℝ) * (2 ^ (2 * K) : ℝ) := by
                apply mul_le_mul_of_nonneg_left (by exact_mod_cast h2mK) (by positivity)
            _ = (2 ^ (3 * K) : ℝ) := by rw [← pow_add]; congr 1; omega
        have hR23_ge : (2 ^ (3 * K) : ℝ) ≤ (R : ℝ) ^ (2 / 3 : ℝ) := by
          have h1 : (2 ^ (5 * K) : ℝ) ≤ (R : ℝ) := by
            have : 2 ^ (5 * K) ≤ 2 ^ (m * K) := Nat.pow_le_pow_right (by omega) (by nlinarith)
            exact_mod_cast le_trans this hR_ge
          calc (2 ^ (3 * K) : ℝ)
              = ((2 : ℝ) ^ (9 * K / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
                rw [← Real.rpow_mul (by positivity)]
                norm_num
                rw [← Real.rpow_natCast]; congr 1; push_cast; ring
            _ ≤ ((2 : ℝ) ^ (5 * K : ℕ)) ^ (2 / 3 : ℝ) := by
                apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
                rw [← Real.rpow_natCast]
                apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                push_cast; linarith
            _ ≤ (R : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        have hR23_nn : (0 : ℝ) ≤ (R : ℝ) ^ (2 / 3 : ℝ) := by positivity
        linarith only [hZ_logQ_le, hR23_ge, hR23_nn]
      -- Relate R^(2/3) to Q^(2/3) * ∏ x ∈ s, w x
      have hprod_w : (∏ x ∈ s, w x) = (P : ℝ) ^ (-(2 / 3 : ℝ)) := by
        rw [hP_eq]
        have hprod_rpow : ∀ t : Finset ℕ, (∏ x ∈ t, (x : ℝ) ^ (-(2 / 3 : ℝ))) = ((∏ x ∈ t, x : ℕ) : ℝ) ^ (-(2 / 3 : ℝ)) := by
          intro t
          induction t using Finset.induction_on with
          | empty => simp
          | insert a t hat iht =>
            rw [Finset.prod_insert hat, Finset.prod_insert hat, Nat.cast_mul,
              Real.mul_rpow (by positivity) (by positivity), iht]
        exact hprod_rpow s
      have hR23_QP : (1 : ℝ) / 2 * (Q : ℝ) ^ (2 / 3 : ℝ) * (∏ x ∈ s, w x) ≤ (R : ℝ) ^ (2 / 3 : ℝ) := by
        rw [hprod_w]
        have h1 : ((Q : ℝ) / (2 * (P : ℝ))) ^ (2 / 3 : ℝ) ≤ (R : ℝ) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hR_ge_half (by norm_num)
        have h2 : ((Q : ℝ) / (2 * (P : ℝ))) ^ (2 / 3 : ℝ) =
            (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (Q : ℝ) ^ (2 / 3 : ℝ) * (P : ℝ) ^ (-(2 / 3 : ℝ)) := by
          rw [Real.div_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          ring
        rw [h2] at h1
        have hhalf := half_le_two_rpow_neg_two_thirds
        have hnn : 0 ≤ (Q : ℝ) ^ (2 / 3 : ℝ) * (P : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
        nlinarith only [h1, hhalf, hnn]
      -- Combine: 100 * (Q^(2/3) / log Q) * ∏ w ≤ 400 * R^(2/3) / log Q ≤ card
      have h400 : 100 * ((Q : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ)) * (∏ x ∈ s, w x) ≤
          400 * (R : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ) := by
        rw [show 100 * ((Q : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ)) * (∏ x ∈ s, w x) =
            (200 * ((1 : ℝ) / 2 * (Q : ℝ) ^ (2 / 3 : ℝ) * (∏ x ∈ s, w x))) / Real.log (Q : ℝ) by ring]
        apply div_le_div_of_nonneg_right _ (le_of_lt hlogQ_pos)
        have hRnn : 0 ≤ (R : ℝ) ^ (2 / 3 : ℝ) := by positivity
        linarith only [hR23_QP, hRnn]
      have hsub_400 : 400 * (R : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ) =
          600 * (R : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ) -
          200 * (R : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ) := by ring
      linarith only [h400, hsub_400, hBR_Q, hZ_small, hdiff_card]
    calc (50 : ℝ) * (100 : ℝ) ^ m * ((Q : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ))
        = 100 * ((Q : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ)) * ((100 : ℝ) ^ m / 2) := by ring
      _ ≤ 100 * ((Q : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ)) * ∑ s ∈ U.powersetCard m, ∏ x ∈ s, w x :=
          mul_le_mul_of_nonneg_left hpowset_sum (by positivity)
      _ = ∑ s ∈ U.powersetCard m, 100 * ((Q : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ)) * (∏ x ∈ s, w x) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ s ∈ U.powersetCard m, (((Finset.Ioc Z (Q / (∏ x ∈ s, x))).filter (· ∈ A)).card : ℝ) :=
          Finset.sum_le_sum hterm_ge
      _ = (ℱ.card : ℝ) := by exact_mod_cast hcard_eq.symm
  -- Step 4: Lower bound on S.card = |A ∩ (Q, Q^2]|
  have hS_card_ge : (200 : ℝ) * (Q : ℝ) ^ (4 / 3 : ℝ) / Real.log (Q : ℝ) ≤ (S.card : ℝ) := by
    have hN_ge_B : B ≤ N := by
      have h1 : Q ≤ N := by rw [hN_eq]; exact Nat.le_self_pow (by omega) Q
      have h2 : 2 ^ j0 ≤ Q := by rw [hQ_eq]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
      exact le_trans h2j0_ge_B (le_trans h2 h1)
    have hBN : 600 * (N : ℝ) ^ (2 / 3 : ℝ) / Real.log (N : ℝ) < (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) := by
      have := hB N hN_ge_B; rw [hncard_eq] at this; exact this
    have hN_rpow : (N : ℝ) ^ (2 / 3 : ℝ) = (Q : ℝ) ^ (4 / 3 : ℝ) := by
      rw [hN_eq]; push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hlogN : Real.log (N : ℝ) = 2 * Real.log (Q : ℝ) := by
      rw [hN_eq]; simp only [Nat.cast_pow, Real.log_pow]; norm_num
    have hBN_Q : 300 * (Q : ℝ) ^ (4 / 3 : ℝ) / Real.log (Q : ℝ) < (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) := by
      rw [hN_rpow, hlogN] at hBN
      have : 600 * (Q : ℝ) ^ (4 / 3 : ℝ) / (2 * Real.log (Q : ℝ)) = 300 * (Q : ℝ) ^ (4 / 3 : ℝ) / Real.log (Q : ℝ) := by
        field_simp [ne_of_gt hlogQ_pos]; ring
      linarith
    have hsplit : (Finset.Icc 1 N).filter (· ∈ A) = (Finset.Icc 1 Q).filter (· ∈ A) ∪ S := by
      ext a; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      have hQN : Q ≤ N := by rw [hN_eq]; exact Nat.le_self_pow (by omega) Q
      constructor
      · rintro ⟨⟨ha1, ha2⟩, haA⟩
        by_cases hle : a ≤ Q
        · exact Or.inl ⟨⟨ha1, hle⟩, haA⟩
        · exact Or.inr ⟨⟨by omega, ha2⟩, haA⟩
      · rintro (⟨⟨ha1, ha2⟩, haA⟩ | ⟨⟨ha1, ha2⟩, haA⟩)
        · exact ⟨⟨ha1, by omega⟩, haA⟩
        · exact ⟨⟨by omega, ha2⟩, haA⟩
    have hdj : Disjoint ((Finset.Icc 1 Q).filter (· ∈ A)) S := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha2).1).1
      omega
    have hcard := Finset.card_union_of_disjoint hdj
    rw [← hsplit] at hcard
    have hQ_bound : ((Finset.Icc 1 Q).filter (· ∈ A)).card ≤ Q := by
      calc ((Finset.Icc 1 Q).filter (· ∈ A)).card ≤ (Finset.Icc 1 Q).card := Finset.card_filter_le _ _
        _ = Q := by rw [Nat.card_Icc]; omega
    have hQ_small : (Q : ℝ) ≤ 100 * (Q : ℝ) ^ (4 / 3 : ℝ) / Real.log (Q : ℝ) := by
      rw [le_div_iff₀ hlogQ_pos]
      have hQ13 : Real.log (Q : ℝ) ≤ 100 * (Q : ℝ) ^ (1 / 3 : ℝ) := by
        have h2mK_lt : (2 * m * K : ℕ) ≤ 2 ^ (m * K / 2) := by
          have hmK : 10000 ≤ m * K := by nlinarith only [hm100, hK_ge_100]
          have hdiv : m * K ≤ 2 * (m * K / 2) + 1 := by omega
          have h1 : 2 * m * K ≤ (m * K / 2) ^ 2 := by nlinarith only [hmK, hdiv]
          have h2 : (m * K / 2) ^ 2 < 2 ^ (m * K / 2) := sq_lt_two_pow (m * K / 2) (by omega)
          omega
        have hQ13_ge : (2 ^ (m * K / 2) : ℝ) ≤ (Q : ℝ) ^ (1 / 3 : ℝ) := by
          have h1 : ((2 : ℝ) ^ (3 * (m * K / 2) : ℕ)) ≤ (Q : ℝ) := by
            have h3le : 3 * (m * K / 2) ≤ 2 * m * K := by
              have : 3 * (m * K / 2) ≤ 2 * (m * K) := by omega
              linarith
            rw [hQ_eq]
            exact_mod_cast Nat.pow_le_pow_right (by omega) h3le
          calc (2 ^ (m * K / 2) : ℝ)
              = ((2 : ℝ) ^ ((3 * (m * K / 2) : ℕ) : ℝ)) ^ (1 / 3 : ℝ) := by
                rw [← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
                congr 1; push_cast; ring
            _ = ((2 : ℝ) ^ (3 * (m * K / 2) : ℕ)) ^ (1 / 3 : ℝ) := by rw [Real.rpow_natCast]
            _ ≤ (Q : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        have h2mK_r : ((2 * m * K : ℕ) : ℝ) ≤ (2 ^ (m * K / 2) : ℝ) := by exact_mod_cast h2mK_lt
        linarith
      have hQ43 : (Q : ℝ) * (Q : ℝ) ^ (1 / 3 : ℝ) = (Q : ℝ) ^ (4 / 3 : ℝ) := by
        conv_lhs =>
          arg 1
          rw [← Real.rpow_one (Q : ℝ)]
        rw [← Real.rpow_add hQ_pos_r]; norm_num
      have : (Q : ℝ) * Real.log (Q : ℝ) ≤ (Q : ℝ) * (100 * (Q : ℝ) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hQ13 (le_of_lt hQ_pos_r)
      linarith [show (Q : ℝ) * (100 * (Q : ℝ) ^ (1 / 3 : ℝ)) = 100 * (Q : ℝ) ^ (4 / 3 : ℝ) by linarith [hQ43]]
    have hcard_r : (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) =
        (((Finset.Icc 1 Q).filter (· ∈ A)).card : ℝ) + (S.card : ℝ) := by exact_mod_cast hcard
    have hQb_r : (((Finset.Icc 1 Q).filter (· ∈ A)).card : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_bound
    have hsub_200 : 200 * (Q : ℝ) ^ (4 / 3 : ℝ) / Real.log (Q : ℝ) =
        300 * (Q : ℝ) ^ (4 / 3 : ℝ) / Real.log (Q : ℝ) -
        100 * (Q : ℝ) ^ (4 / 3 : ℝ) / Real.log (Q : ℝ) := by ring
    linarith only [hBN_Q, hQ_small, hcard_r, hQb_r, hsub_200]
  -- Step 5: Apply composite_coprime_sieve_bound and derive contradiction
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    have : (0 : ℝ) < (200 : ℝ) * (Q : ℝ) ^ (4 / 3 : ℝ) / Real.log (Q : ℝ) := by positivity
    linarith
  have hsieve := composite_coprime_sieve_bound A hA hA' S 𝒬 ℱ N Q
    (by rw [hN_eq]; exact Nat.one_le_pow 2 Q (by omega) : 1 ≤ N) hQ_ge_2
    (fun n hn => by
      have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
      exact ⟨by omega, this.2⟩)
    (fun n hn => ⟨(Finset.mem_filter.mp hn).2, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1⟩)
    (fun a ha => ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2⟩)
    hℱ_props
  -- Divide out S.card > 0: ℱ.card * S.card ≤ Q^2 + 4π N = (1 + 4π) Q^2 ≤ 14 Q^2
  have hsieve' : (ℱ.card : ℝ) * (S.card : ℝ) ≤ 14 * (Q : ℝ) ^ 2 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hN_cast : (N : ℝ) = (Q : ℝ) ^ 2 := by rw [hN_eq]; push_cast; rfl
    have h1 : (ℱ.card : ℝ) * (S.card : ℝ) ≤ (Q : ℝ) ^ 2 + 4 * Real.pi * (N : ℝ) := by
      nlinarith only [hsieve, hS_pos]
    rw [hN_cast] at h1
    nlinarith only [h1, hpi, sq_nonneg (Q : ℝ)]
  -- Lower bound on ℱ.card * S.card
  have hQ_rpow_mul : (Q : ℝ) ^ (2 / 3 : ℝ) * (Q : ℝ) ^ (4 / 3 : ℝ) = (Q : ℝ) ^ 2 := by
    rw [← Real.rpow_add hQ_pos_r]
    norm_num
  have hprod_ge : 10000 * (100 : ℝ) ^ m * (Q : ℝ) ^ 2 / (Real.log (Q : ℝ)) ^ 2 ≤
      (ℱ.card : ℝ) * (S.card : ℝ) := by
    have h1 := mul_le_mul hℱ_card_ge hS_card_ge (by positivity) (by positivity)
    have hlhs : (50 : ℝ) * (100 : ℝ) ^ m * ((Q : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ)) *
        (200 * (Q : ℝ) ^ (4 / 3 : ℝ) / Real.log (Q : ℝ)) =
        10000 * (100 : ℝ) ^ m * (Q : ℝ) ^ 2 / (Real.log (Q : ℝ)) ^ 2 := by
      calc (50 : ℝ) * (100 : ℝ) ^ m * ((Q : ℝ) ^ (2 / 3 : ℝ) / Real.log (Q : ℝ)) *
            (200 * (Q : ℝ) ^ (4 / 3 : ℝ) / Real.log (Q : ℝ))
          = 10000 * (100 : ℝ) ^ m * ((Q : ℝ) ^ (2 / 3 : ℝ) * (Q : ℝ) ^ (4 / 3 : ℝ)) /
            (Real.log (Q : ℝ)) ^ 2 := by ring
        _ = 10000 * (100 : ℝ) ^ m * (Q : ℝ) ^ 2 / (Real.log (Q : ℝ)) ^ 2 := by rw [hQ_rpow_mul]
    linarith
  have hQ2_pos : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
  have hlogQ2_pos : (0 : ℝ) < (Real.log (Q : ℝ)) ^ 2 := by positivity
  have hcomb : 10000 * (100 : ℝ) ^ m ≤ 14 * (Real.log (Q : ℝ)) ^ 2 := by
    have h1 : 10000 * (100 : ℝ) ^ m * (Q : ℝ) ^ 2 ≤ 14 * (Q : ℝ) ^ 2 * (Real.log (Q : ℝ)) ^ 2 := by
      have := le_trans hprod_ge hsieve'
      rwa [div_le_iff₀ hlogQ2_pos] at this
    nlinarith only [h1, hQ2_pos]
  -- Upper bound on (log Q)^2 ≤ (2 * m * (j0 + 1))^2 * 4^m ≤ 4 * m^4 * 4^m
  have hlogQ_sq_le : (Real.log (Q : ℝ)) ^ 2 ≤ 4 * (m : ℝ) ^ 4 * (4 : ℝ) ^ m := by
    have hj01_le_m' : ((j0 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj01_le_m
    have h1 : Real.log (Q : ℝ) ≤ 2 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m := by
      calc Real.log (Q : ℝ)
          ≤ ((2 * m * K : ℕ) : ℝ) := hlogQ_le
        _ = 2 * (m : ℝ) * ((j0 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m := by
            rw [hK_eq]; push_cast; ring
        _ ≤ 2 * (m : ℝ) * (m : ℝ) * (2 : ℝ) ^ m := by gcongr
        _ = 2 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m := by ring
    calc (Real.log (Q : ℝ)) ^ 2
        ≤ (2 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m) ^ 2 := pow_le_pow_left₀ (le_of_lt hlogQ_pos) h1 2
      _ = 4 * (m : ℝ) ^ 4 * ((2 : ℝ) ^ m) ^ 2 := by ring
      _ = 4 * (m : ℝ) ^ 4 * (4 : ℝ) ^ m := by
          rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
  -- Derive 25^m ≤ m^4, contradicting pow_four_lt_twentyfive_pow m
  have hcontra : (25 : ℝ) ^ m ≤ (m : ℝ) ^ 4 := by
    have h100 : (100 : ℝ) ^ m = (25 : ℝ) ^ m * (4 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    have h1 : (10000 * (25 : ℝ) ^ m) * (4 : ℝ) ^ m ≤ (56 * (m : ℝ) ^ 4) * (4 : ℝ) ^ m := by
      have h2 : 10000 * ((25 : ℝ) ^ m * (4 : ℝ) ^ m) ≤ 56 * (m : ℝ) ^ 4 * (4 : ℝ) ^ m := by
        linarith only [hcomb, hlogQ_sq_le, h100]
      linarith only [h2]
    have h4m_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    have h2 : 10000 * (25 : ℝ) ^ m ≤ 56 * (m : ℝ) ^ 4 := le_of_mul_le_mul_right h1 h4m_pos
    have hnn : (0 : ℝ) ≤ (25 : ℝ) ^ m := by positivity
    linarith only [h2, hnn]
  have hlt : (m : ℝ) ^ 4 < (25 : ℝ) ^ m := by
    exact_mod_cast pow_four_lt_twentyfive_pow m (by omega)
  linarith

end Erdos12
