import Bridger.RealAnalysisConstructive.Chapter08.Corners
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.Compact

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real Set Filter Topology MeasureTheory Finset Chapter03

abbrev HalfData := ContinuousMap (Icc (0:ℝ) π) ℝ
def foldAngle (x : ℝ) : Icc (0:ℝ) π :=
  ⟨arccos (cos x),arccos_nonneg _,arccos_le_pi _⟩
def mirrored (f : HalfData) (x : ℝ) := f (foldAngle x)
lemma mirrorCont (f : HalfData) : Continuous (mirrored f) :=
  f.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
lemma mirrorEven (f : HalfData) : Function.Even (mirrored f) := by
  intro t; simp [mirrored,foldAngle]

def functional (k : ℕ) : HalfData →ₗ[ℝ] ℝ where
  toFun f := A (mirrored f) k
  map_add' f g := by
    change A (fun x => mirrored f x+mirrored g x) k = _
    unfold A moment; simp_rw [add_mul]
    rw [intervalIntegral.integral_add (f := fun x => mirrored f x*C k x) (g := fun x => mirrored g x*C k x) (intC ((mirrorCont f).mul (by unfold C; fun_prop)))
      (intC ((mirrorCont g).mul (by unfold C; fun_prop))),add_div]
  map_smul' r f := by
    change A (fun x => r*mirrored f x) k = r*A (mirrored f) k
    unfold A moment; simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul,mul_div_assoc]

def tested (k : ℕ) : HalfData →L[ℝ] ℝ :=
  (functional k).mkContinuous 2 (by
    intro f
    change ‖(∫ x in -π..π, mirrored f x*C k x)/π‖ ≤ _
    rw [norm_div,Real.norm_eq_abs π,abs_of_pos pi_pos,div_le_iff₀ pi_pos]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f‖) ?_).trans ?_
    · intro x _; rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)).trans
        (f.norm_coe_le_norm (foldAngle x))
    rw [abs_of_pos (by linarith [pi_pos] : 0 < π - -π)]; exact le_of_eq (by ring))

def originTest (n : ℕ) : HalfData →L[ℝ] ℝ :=
  (1/2:ℝ) • tested 0 + ∑ j ∈ range n, tested (j+1)

lemma testValue (n : ℕ) (f : HalfData) :
    originTest n f = definition_8_0_2 (mirrored f) n 0 := by
  simp [originTest,tested,functional,definition_8_0_2,term,S,C,ContinuousLinearMap.sum_apply]
  ring

def halfTone (N : ℕ) : HalfData := ⟨fun t => sin (((N:ℝ)+1/2)*t.val),by fun_prop⟩
lemma halfIntegral (m : ℕ) :
    (∫ x in 0..π, sin (((m:ℝ)+1/2)*x)) = 1/((m:ℝ)+1/2) := by
  rw [intervalIntegral.integral_comp_mul_left sin (by positivity : (m:ℝ)+1/2 ≠ 0),
    integral_sin,show ((m:ℝ)+1/2)*π = m*π+π/2 by ring,cos_add_pi_div_two,sin_nat_mul_pi]
  simp [one_div]
lemma halfCoeff (N k : ℕ) (i : k ≤ N) :
    π*tested k (halfTone N) = 1/(((N+k:ℕ):ℝ)+1/2)+1/(((N-k:ℕ):ℝ)+1/2) := by
  change π*A (mirrored (halfTone N)) k = _
  rw [(lemma_8_3_11_1 ((mirrorCont _).intervalIntegrable ..) (mirrorEven _) k).1]
  have e : (∫ t in 0..π, mirrored (halfTone N) t*C k t) =
      ∫ t in 0..π, 1/2*(sin ((((N+k:ℕ):ℝ)+1/2)*t)+sin ((((N-k:ℕ):ℝ)+1/2)*t)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le pi_pos.le]; intro t j
    change sin (((N:ℝ)+1/2)*arccos (cos t))*cos (k*t) = _
    rw [arccos_cos j.1 j.2,p291_l13,Nat.cast_sub i,Nat.cast_add]
    ring_nf
  rw [e,intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..),
    halfIntegral,halfIntegral]
  field_simp <;> ring

theorem p301_l43_test (n : ℕ) : pref harm n ≤ π*‖originTest n‖ := by
  have z : 0 ≤ π*tested 0 (halfTone n) := by rw [halfCoeff n 0 (by omega)]; positivity
  have w : ‖halfTone n‖ ≤ 1 := (ContinuousMap.norm_le _ one_pos.le).mpr
    (fun _ => abs_sin_le_one _)
  calc
    pref harm n ≤ ∑ j ∈ range n, π*tested (j+1) (halfTone n) := by
      unfold pref; rw [← sum_range_reflect harm]
      refine sum_le_sum fun j i => ?_
      have p := mem_range.mp i
      rw [halfCoeff n _ p,harm,show n-1-j = n-(j+1) by omega]
      exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans
        (le_add_of_nonneg_left (by positivity))
    _ ≤ π*originTest n (halfTone n) := by
      rw [← mul_sum,originTest,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply,smul_eq_mul]; linarith
    _ ≤ π*‖originTest n‖ := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (((originTest n).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) w))) pi_pos.le

theorem p301_l43 : ∃ f : ℝ → ℝ, Continuous f ∧ Function.Periodic f (2*π) ∧
    (∀ M : ℝ, ∃ n, M < |definition_8_0_2 f n 0|) ∧
    ¬∃ L, Tendsto (fun n => definition_8_0_2 f n 0) atTop (𝓝 L) := by
  have t : ¬∀ f : HalfData, ∃ M, ∀ n, ‖originTest n f‖ ≤ M := by
    intro h
    obtain ⟨M,w⟩ := banach_steinhaus (g := originTest) h
    obtain ⟨n,i⟩ := (proposition_3_3_16.eventually (eventually_gt_atTop (π*M))).exists
    exact i.not_ge ((p301_l43_test n).trans (mul_le_mul_of_nonneg_left (w n) pi_pos.le))
  push Not at t
  obtain ⟨f,u⟩ := t
  simp_rw [testValue,Real.norm_eq_abs] at u
  refine ⟨mirrored f,mirrorCont f,fun x => by simp [mirrored,foldAngle],u,?_⟩
  rintro ⟨L,h⟩
  obtain ⟨M,w⟩ := h.abs.isBoundedUnder_le.bddAbove_range
  obtain ⟨n,i⟩ := u M
  exact i.not_ge (w (Set.mem_range_self n))

abbrev GrowingOriginTests := @p301_l43_test
abbrev ContinuousDivergence := @p301_l43

end
end Bridger.RealAnalysisConstructive.Chapter08
