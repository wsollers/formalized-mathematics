import Bruckner.ElementaryRealAnalysis.Chapter10.Fourier
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Ring

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! §10.8, Exercises 5 and 7. Only one period of ordinary Riemann
integrability is required. The tagged integrals below also justify the
interval integrals in the two formulas in the proof of Theorem 10.36. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Set Real MeasureTheory Chapter08

variable {f : ℝ → ℝ}

/- Reduce to the half-open period for the bound, but discard its left
endpoint for continuity. All integer translates of that exception are null. -/
private theorem periodicRiemannPullback (hf : RiemannIntegrable f (-π) π)
    (hp : Function.Periodic f (2 * π)) {g : ℝ → ℝ} (hc : Continuous g)
    (hg : MeasurePreserving g volume volume) {a b : ℝ} (hab : a < b) :
    RiemannIntegrable (fun t => f (g t)) a b := by
  have representative (u : ℝ) : ∃ k : ℤ, u - k • (2 * π) ∈ Ico (-π) π := by
    have hT : 0 < 2 * π := mul_pos zero_lt_two pi_pos
    refine ⟨toIcoDiv hT (-π) u, ?_⟩
    simpa only [show -π + 2 * π = π by ring] using sub_toIcoDiv_zsmul_mem_Ico hT (-π) u
  obtain ⟨⟨M, hM⟩, hd⟩ := (theorem_8_17 (neg_lt_self pi_pos)).mp hf
  refine (theorem_8_17 hab).mpr ⟨⟨M, fun t _ => ?_⟩, (p540_l04 _ _).mpr ?_⟩
  · obtain ⟨k, hk⟩ := representative (g t)
    simpa only [hp.sub_zsmul_eq] using hM (g t - k • (2 * π)) ⟨hk.1, hk.2.le⟩
  · have hbase : ∀ᵐ u : ℝ ∂volume, u ∈ Ico (-π) π → ContinuousAt f u := by
      filter_upwards [(p540_l04 _ _).mp hd, volume.ae_ne (-π)] with u hu hne
      intro h
      exact (hu ⟨h.1, h.2.le⟩).continuousAt (Icc_mem_nhds (lt_of_le_of_ne h.1 hne.symm) h.2)
    have hall : ∀ᵐ t : ℝ ∂volume, ∀ k : ℤ,
        g t - k • (2 * π) ∈ Ico (-π) π → ContinuousAt f (g t - k • (2 * π)) := by
      refine ae_all_iff.mpr fun k => ?_
      exact ((measurePreserving_sub_right volume (k • (2 * π))).comp hg).quasiMeasurePreserving.ae
        hbase
    filter_upwards [hall] with t ht
    intro _
    obtain ⟨k, hk⟩ := representative (g t)
    have hgk : Continuous (fun z => g z - k • (2 * π)) := hc.sub continuous_const
    have h : ContinuousAt (fun z => f (g z - k • (2 * π))) t :=
      (ht k hk).comp' (f := fun z => g z - k • (2 * π)) hgk.continuousAt
    simp only [hp.sub_zsmul_eq] at h
    exact h.continuousWithinAt

private theorem dirichletShift (f : ℝ → ℝ) (n : ℕ) (x a b : ℝ) :
    (∫ t in a..b, f (x + t) * DirichletKernel n t) =
      ∫ u in x + a..x + b, f u * DirichletKernel n (u - x) := by
  simpa only [add_sub_cancel_left] using
    intervalIntegral.integral_comp_add_left (a := a) (b := b)
      (fun u => f u * DirichletKernel n (u - x)) x

/-- Note 256: the substitution on the positive half, followed by the
cosine difference identity at each positive frequency. -/
theorem note_256 (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (∫ t in (0 : ℝ)..π, f (x + t) * DirichletKernel n t) =
      ∫ u in x..x + π, f u * (1 / 2 + ∑ k ∈ Finset.range n,
        (cos (((k : ℝ) + 1) * u) * cos (((k : ℝ) + 1) * x) +
         sin (((k : ℝ) + 1) * u) * sin (((k : ℝ) + 1) * x))) := by
  rw [dirichletShift, add_zero]
  simp only [DirichletKernel, p659_l09, mul_sub, cos_sub]

abbrev ShiftAndExpandThePositiveDirichletIntegral := note_256

private theorem integralCosineDifference (hf : RiemannIntegrable f (-π) π) (j : ℕ) (x : ℝ) :
    (∫ u in -π..π, f u * cos (j * (u - x))) =
      π * (CosineCoeff f j * cos (j * x) + SineCoeff f j * sin (j * x)) := by
  obtain ⟨hc, hs⟩ := exercise_10_8_2 hf j
  obtain ⟨ic, vc⟩ := theorem_8_17_value hc
  obtain ⟨isn, vs⟩ := theorem_8_17_value hs
  calc
    _ = ∫ u in -π..π, f u * cos (j * u) * cos (j * x) +
        f u * sin (j * u) * sin (j * x) := by
      apply intervalIntegral.integral_congr
      intro u _
      simp only [mul_sub, cos_sub]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (ic.mul_const (cos (j * x))) (isn.mul_const (sin (j * x))),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, ← vc, ← vs]
      ring

private theorem integralDirichletTranslate (hf : RiemannIntegrable f (-π) π)
    (hp : Function.Periodic f (2 * π)) (n : ℕ) (x : ℝ) :
    (∫ t in -π..π, f (x + t) * DirichletKernel n t) = π * FourierPartial f n x := by
  have hper : Function.Periodic (fun u => f u * DirichletKernel n (u - x)) (2 * π) := by
    intro u
    change f (u + 2 * π) * DirichletKernel n (u + 2 * π - x) =
      f u * DirichletKernel n (u - x)
    rw [hp u, show u + 2 * π - x = u - x + 2 * π by ring]
    unfold DirichletKernel p659_l09
    apply congrArg (fun z : ℝ => f u * (1 / 2 + z))
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add]
    simpa only [Nat.cast_add, Nat.cast_one] using
      cos_add_nat_mul_two_pi (((k : ℝ) + 1) * (u - x)) (k + 1)
  have hperiod := hper.intervalIntegral_add_eq (x + -π) (-π)
  rw [show x + -π + 2 * π = x + π by ring, show -π + 2 * π = π by ring] at hperiod
  rw [dirichletShift, hperiod]
  let F (k : ℕ) (u : ℝ) := f u * cos (((k : ℝ) + 1) * (u - x))
  have hsum := Chapter09.p560_l04 (neg_lt_self pi_pos) (F := F) (n := n) (by
    intro k _
    have hc : Continuous (fun u : ℝ => ((k : ℝ) + 1) * (u - x)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    exact exercise_8_6_2 hf (p533_l42 (neg_lt_self pi_pos) (Real.continuous_cos.comp hc).continuousOn))
  have hsplit : (fun u => f u * DirichletKernel n (u - x)) =
      fun u => 1 / 2 * f u + 1 * Chapter09.FunctionPartialSum F n u := by
    funext u
    simp only [DirichletKernel, p659_l09, Chapter09.FunctionPartialSum, Chapter09.p562_l05,
      F, mul_add, Finset.mul_sum, one_mul]
    ring
  have hzero := (theorem_8_17_value (exercise_10_8_2 hf 0).1).2
  simp only [Nat.cast_zero, zero_mul, cos_zero, mul_one] at hzero
  rw [hsplit, (theorem_8_23 hf ⟨_, hsum⟩ (1 / 2) 1).2, one_mul,
    ← (theorem_8_17_value hsum).2, ← hzero]
  unfold FourierPartial definition_10_35 TrigPartial p652_l07
  rw [mul_add π, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    simpa only [F, Nat.cast_add, Nat.cast_one] using integralCosineDifference hf (k + 1) x

/-- Both ordinary tagged integrals exist, even for discontinuous periodic data. -/
theorem dirichletRiemannIntegrals (hf : RiemannIntegrable f (-π) π)
    (hp : Function.Periodic f (2 * π)) (n : ℕ) (x : ℝ) :
    HasRiemannIntegral (fun t => 1 / 2 * (f (x + t) + f (x - t)) * DirichletKernel n t)
      (-π) π (π * FourierPartial f n x) ∧
    HasRiemannIntegral (fun t => (f (x + t) + f (x - t)) * DirichletKernel n t)
      0 π (π * FourierPartial f n x) := by
  let g (t : ℝ) := f (x + t) * DirichletKernel n t
  let r (t : ℝ) := f (x - t) * DirichletKernel n t
  have hc : Continuous (DirichletKernel n) := by
    unfold DirichletKernel p659_l09
    refine continuous_const.add (continuous_finsetSum (Finset.range n) fun k _ => ?_)
    have h : Continuous (fun t : ℝ => ((k : ℝ) + 1) * t) := continuous_const.mul continuous_id
    exact Real.continuous_cos.comp h
  have hg {a b : ℝ} (hab : a < b) : RiemannIntegrable g a b :=
    exercise_8_6_2 (periodicRiemannPullback hf hp (continuous_const.add continuous_id)
      (measurePreserving_add_left volume x) hab) (p533_l42 hab hc.continuousOn)
  have hr {a b : ℝ} (hab : a < b) : RiemannIntegrable r a b :=
    exercise_8_6_2 (periodicRiemannPullback hf hp (continuous_const.sub continuous_id)
      (Measure.measurePreserving_sub_left volume x) hab) (p533_l42 hab hc.continuousOn)
  have reflect (a b : ℝ) : (∫ t in a..b, r t) = ∫ t in -b..-a, g t := by
    rw [← intervalIntegral.integral_comp_neg g]
    simp only [r, g, sub_eq_add_neg, DirichletKernel, p659_l09, mul_neg, cos_neg]
  have combine {a b : ℝ} (hab : a < b) (d : ℝ) :
      HasRiemannIntegral (fun t => d * (f (x + t) + f (x - t)) * DirichletKernel n t)
        a b (d * (∫ t in a..b, g t) + d * (∫ t in -b..-a, g t)) := by
    have he : (fun t => d * (f (x + t) + f (x - t)) * DirichletKernel n t) =
        (fun t => d * g t + d * r t) := by
      funext t
      dsimp only [g, r]
      ring
    rw [he, ← reflect a b]
    obtain ⟨hi, hv⟩ := theorem_8_23 (hg hab) (hr hab) d d
    exact (riemannIntegral_iff hi).mpr hv.symm
  have hv : (∫ t in -π..π, g t) = π * FourierPartial f n x :=
    integralDirichletTranslate hf hp n x
  constructor
  · have h := combine (neg_lt_self pi_pos) (1 / 2)
    rw [neg_neg, ← add_mul, show (1 : ℝ) / 2 + 1 / 2 = 1 by ring, one_mul, hv] at h
    exact h
  · have h := combine pi_pos 1
    simp only [one_mul, neg_zero] at h
    rw [add_comm (∫ t in (0 : ℝ)..π, g t),
      (theorem_8_22 (hg (neg_lt_zero.mpr pi_pos)) (hg pi_pos)).2, hv] at h
    exact h

private theorem normalizedRiemannValue {g : ℝ → ℝ} {a b s : ℝ}
    (h : HasRiemannIntegral g a b (π * s)) : s = (1 / π) * ∫ t in a..b, g t := by
  rw [← (theorem_8_17_value h).2, ← mul_assoc, one_div, inv_mul_cancel₀ pi_ne_zero, one_mul]

theorem exercise_10_8_5 (hf : RiemannIntegrable f (-π) π)
    (hp : Function.Periodic f (2 * π)) (n : ℕ) (x : ℝ) :
    FourierPartial f n x = (1 / π) *
      (∫ t in -π..π, 1 / 2 * (f (x + t) + f (x - t)) * DirichletKernel n t) ∧
    FourierPartial f n x = (1 / π) *
      (∫ t in (0 : ℝ)..π, (f (x + t) + f (x - t)) * DirichletKernel n t) := by
  obtain ⟨h₁, h₂⟩ := dirichletRiemannIntegrals hf hp n x
  exact ⟨normalizedRiemannValue h₁, normalizedRiemannValue h₂⟩

abbrev FourierPartialSumsAsDirichletIntegrals := @exercise_10_8_5

private theorem meanDirichletIntegral {g : ℝ → ℝ} {a b : ℝ} {s : ℕ → ℝ} (hab : a < b)
    (h : ∀ j, HasRiemannIntegral (fun t => g t * DirichletKernel j t) a b (π * s j))
    (n : ℕ) : HasRiemannIntegral (fun t => g t * FejerKernel n t) a b
      (π * Chapter03.InitialArithmeticMean s n) := by
  let F (j : ℕ) (t : ℝ) := g t * DirichletKernel j t
  have hsum := Chapter09.p560_l04 hab (F := F) (n := n + 1) (fun j _ => ⟨_, h j⟩)
  have hmean : RiemannIntegrable
      (fun t => Chapter09.FunctionPartialSum F (n + 1) t / ((n : ℝ) + 1)) a b := by
    simpa only [div_eq_mul_inv] using exercise_8_6_2 ⟨_, hsum⟩
      (p533_l42 (f := fun _ => ((n : ℝ) + 1)⁻¹) hab continuousOn_const)
  have hkernel : (fun t => g t * FejerKernel n t) =
      fun t => Chapter09.FunctionPartialSum F (n + 1) t / ((n : ℝ) + 1) := by
    funext t
    simp only [FejerKernel, p660_l05, Chapter03.InitialArithmeticMean, Chapter03.p213_l23_mean,
      Chapter03.InclusivePrefix, Chapter03.p211_l28, Chapter09.FunctionPartialSum,
      Chapter09.p562_l05, F, ← mul_div_assoc, Finset.mul_sum]
  rw [hkernel]
  apply (riemannIntegral_iff hmean).mpr
  rw [intervalIntegral.integral_div, ← (theorem_8_17_value hsum).2]
  unfold Chapter03.InitialArithmeticMean Chapter03.p213_l23_mean Chapter03.InclusivePrefix
    Chapter03.p211_l28
  rw [← mul_div_assoc, Finset.mul_sum]
  apply congrArg (fun z : ℝ => z / ((n : ℝ) + 1))
  exact Finset.sum_congr rfl fun j _ => (theorem_8_17_value (h j)).2

theorem fejerRiemannIntegrals (hf : RiemannIntegrable f (-π) π)
    (hp : Function.Periodic f (2 * π)) (n : ℕ) (x : ℝ) :
    HasRiemannIntegral (fun t => 1 / 2 * (f (x + t) + f (x - t)) * FejerKernel n t)
      (-π) π (π * FejerMean f n x) ∧
    HasRiemannIntegral (fun t => (f (x + t) + f (x - t)) * FejerKernel n t)
      0 π (π * FejerMean f n x) :=
  ⟨meanDirichletIntegral (g := fun t => 1 / 2 * (f (x + t) + f (x - t)))
      (s := fun j => FourierPartial f j x) (neg_lt_self pi_pos)
      (fun j => (dirichletRiemannIntegrals hf hp j x).1) n,
    meanDirichletIntegral (g := fun t => f (x + t) + f (x - t))
      (s := fun j => FourierPartial f j x) pi_pos
      (fun j => (dirichletRiemannIntegrals hf hp j x).2) n⟩

theorem exercise_10_8_7 (hf : RiemannIntegrable f (-π) π)
    (hp : Function.Periodic f (2 * π)) (n : ℕ) (x : ℝ) :
    FejerMean f n x = (1 / π) *
      (∫ t in -π..π, 1 / 2 * (f (x + t) + f (x - t)) * FejerKernel n t) ∧
    FejerMean f n x = (1 / π) *
      (∫ t in (0 : ℝ)..π, (f (x + t) + f (x - t)) * FejerKernel n t) := by
  obtain ⟨h₁, h₂⟩ := fejerRiemannIntegrals hf hp n x
  exact ⟨normalizedRiemannValue h₁, normalizedRiemannValue h₂⟩

abbrev CesaroMeansAsFejerKernelIntegrals := @exercise_10_8_7

theorem p656_l27 (hf : Continuous f) (hp : Function.Periodic f (2 * π)) (n : ℕ) (x : ℝ) :
    FejerMean f n x = (1 / π) *
      ∫ t in -π..π, 1 / 2 * (f (x + t) + f (x - t)) * FejerKernel n t :=
  (exercise_10_8_7 (p533_l42 (neg_lt_self pi_pos) hf.continuousOn) hp n x).1

abbrev ContinuousFejerMeanFullPeriodFormula := @p656_l27

theorem p656_l34 (hf : Continuous f) (hp : Function.Periodic f (2 * π)) (n : ℕ) (x : ℝ) :
    FejerMean f n x = (1 / π) *
      ∫ t in (0 : ℝ)..π, (f (x + t) + f (x - t)) * FejerKernel n t :=
  (exercise_10_8_7 (p533_l42 (neg_lt_self pi_pos) hf.continuousOn) hp n x).2

abbrev ContinuousFejerMeanHalfPeriodFormula := @p656_l34

theorem fejerIntegral {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f (2 * π))
    (n : ℕ) (x : ℝ) : FejerMean f n x = (1 / π) *
      ∫ t in (0 : ℝ)..π, (f (x + t) + f (x - t)) * FejerKernel n t :=
  p656_l34 hf hp n x

end Bruckner.ElementaryRealAnalysis.Chapter10
