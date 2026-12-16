import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Real
variable {a b w : ℝ}
local notation "P" => ℝ × ℝ × ℝ

def exercise_9_12_map (a b s t : ℝ) : P :=
  ((b + a * cos s) * cos t, (b + a * cos s) * sin t, a * sin s)
noncomputable abbrev RingTorus := @exercise_9_12_map
local notation "T" => exercise_9_12_map

def helper_torus (a b : ℝ) (p : Angle × Angle) : P :=
  ((b + a * p.1.cos) * p.2.cos, (b + a * p.1.cos) * p.2.sin, a * p.1.sin)
noncomputable abbrev AngleTorus := @helper_torus

theorem helper_torus_continuous : Continuous (helper_torus a b) := by
  unfold helper_torus
  have r := continuous_const (y := b) |>.add (continuous_const (y := a) |>.mul
    (Angle.continuous_cos.comp (continuous_fst (X := Angle) (Y := Angle))))
  exact (r.mul (Angle.continuous_cos.comp continuous_snd)).prodMk
    ((r.mul (Angle.continuous_sin.comp continuous_snd)).prodMk
      (continuous_const.mul (Angle.continuous_sin.comp continuous_fst)))
noncomputable abbrev ContinuousAngleTorus := @helper_torus_continuous

theorem exercise_9_12_range (a b : ℝ) :
    range (Function.uncurry (T a b)) = range (helper_torus a b) := by
  ext p
  constructor
  · rintro ⟨⟨s,t⟩,rfl⟩
    exact ⟨(s,t),rfl⟩
  · rintro ⟨⟨s,t⟩,rfl⟩
    exact ⟨(s.toReal,t.toReal), by
      change helper_torus a b (↑s.toReal, ↑t.toReal) = _
      rw [Angle.coe_toReal, Angle.coe_toReal]⟩
noncomputable abbrev TorusRange := @exercise_9_12_range

theorem exercise_9_12 (a b : ℝ) :
    IsCompact (range (Function.uncurry (T a b))) := by
  rw [exercise_9_12_range]
  letI : Fact (0 < 2*π) := ⟨by positivity⟩
  letI : CompactSpace Angle := inferInstanceAs (CompactSpace (AddCircle (2*π)))
  change IsCompact (range (helper_torus a b : AddCircle (2*π) × AddCircle (2*π) → P))
  exact isCompact_range helper_torus_continuous
noncomputable abbrev TorusImage := @exercise_9_12

theorem helper_radius (ha : 0 < a) (hb : a < b) (s : ℝ) : 0 < b + a * cos s := by
  nlinarith [neg_one_le_cos s]
noncomputable abbrev TorusRadius := @helper_radius

theorem exercise_9_12_equation (ha : 0 < a) (hb : a < b) (s t : ℝ) :
    let p := T a b s t
    (√(p.1^2 + p.2.1^2) - b)^2 + p.2.2^2 = a^2 := by
  simp only [exercise_9_12_map, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one,
    Real.sqrt_sq (helper_radius ha hb s).le, add_sub_cancel_left]
noncomputable abbrev TorusEquation := @exercise_9_12_equation

theorem helper_period {s t : ℝ} (hc : cos s = cos t) (hs : sin s = sin t) :
    ∃ k : ℤ, k * (2*π) = s-t := by
  rw [← cos_eq_one_iff, cos_sub, hc, hs, ← sq, ← sq, cos_sq_add_sin_sq]
noncomputable abbrev AnglePeriod := @helper_period

theorem exercise_9_12_injective (ha : 0 < a) (hb : a < b) (hw : Irrational w) :
    Function.Injective (fun t => T a b t (w*t)) := by
  intro s t h
  simp only [exercise_9_12_map, Prod.mk.injEq] at h
  have r : b + a * cos s = b + a * cos t := by
    apply (sq_eq_sq₀ (helper_radius ha hb s).le (helper_radius ha hb t).le).mp
    have e := congrArg₂ (fun u v : ℝ => u^2 + v^2) h.1 h.2.1
    simpa only [mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one] using e
  obtain ⟨k, hk⟩ := helper_period (mul_left_cancel₀ ha.ne' (add_left_cancel r))
    (mul_left_cancel₀ ha.ne' h.2.2)
  rw [r] at h
  obtain ⟨l, hl⟩ := helper_period (mul_left_cancel₀ (helper_radius ha hb t).ne' h.1)
    (mul_left_cancel₀ (helper_radius ha hb t).ne' h.2.1)
  by_cases H : (k : ℝ) = 0
  · rw [H, zero_mul] at hk
    exact sub_eq_zero.mp hk.symm
  exfalso
  apply hw
  refine ⟨(l : ℚ) / k, ?_⟩
  push_cast
  apply (div_eq_iff H).2
  apply mul_right_cancel₀ (show (2:ℝ)*π ≠ 0 by positivity)
  rw [hl, mul_assoc, hk, mul_sub]
noncomputable abbrev IrrationalInjective := @exercise_9_12_injective

theorem exercise_9_12_dense (a b : ℝ) (hw : Irrational w) :
    closure (range (fun t => T a b t (w*t))) = range (Function.uncurry (T a b)) := by
  apply le_antisymm
  · apply closure_minimal _ (exercise_9_12 a b).isClosed
    rintro _ ⟨t,rfl⟩
    exact ⟨(t,w*t),rfl⟩
  rintro _ ⟨⟨s,t⟩,rfl⟩
  have hd : DenseRange (fun k : ℤ => k • (↑(w*(2*π)) : Angle)) := by
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    rwa [mul_div_cancel_right₀ _ (by positivity)]
  let F := fun u : Angle => helper_torus a b (s, ↑(w*s) + u)
  have c : Continuous F := helper_torus_continuous.comp (by fun_prop)
  have H := image_closure_subset_closure_image c (mem_image_of_mem F (hd ((t : Angle) - ↑(w*s))))
  rw [show F ((t : Angle) - ↑(w*s)) = T a b s t by
        unfold F
        rw [add_sub_cancel]
        rfl] at H
  apply closure_mono _ H
  rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
  refine ⟨s + k • (2*π), ?_⟩
  change helper_torus a b (↑(s + k • (2*π)), ↑(w*(s + k • (2*π)))) = _
  unfold F
  rw [mul_add, mul_smul_comm, Angle.coe_add, Angle.coe_add, Angle.coe_zsmul,
    Angle.coe_zsmul, Angle.coe_two_pi, smul_zero, add_zero]
noncomputable abbrev DenseIrrationalWinding := @exercise_9_12_dense

theorem exercise_9_12_speed (a b w t : ℝ) :
    let g := fun r => T a b r (w*r)
    DifferentiableAt ℝ g t ∧
    (deriv g t).1^2 + (deriv g t).2.1^2 + (deriv g t).2.2^2 =
      a^2 + w^2 * (b+a*cos t)^2 := by
  let d := (hasDerivAt_id' t).const_mul w
  let r := ((Real.hasDerivAt_cos t).const_mul a).const_add b
  have H := (r.mul d.cos).prodMk ((r.mul d.sin).prodMk ((Real.hasDerivAt_sin t).const_mul a))
  dsimp only
  refine ⟨H.differentiableAt, ?_⟩
  unfold exercise_9_12_map
  simp only [Pi.mul_apply] at H
  rw [H.deriv]
  try dsimp
  linear_combination a^2 * Real.sin_sq_add_cos_sq t +
    ((a*sin t)^2 + (w*(b+a*cos t))^2) * Real.sin_sq_add_cos_sq (w*t)
noncomputable abbrev TorusWindingSpeed := @exercise_9_12_speed

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
