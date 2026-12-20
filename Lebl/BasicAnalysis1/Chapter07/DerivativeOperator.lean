import Lebl.BasicAnalysis1.Chapter07.Images
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Metric Real
variable {a b : ℝ}

def derivativeContinuous (p : a < b) (d : Jet a b p.le → Jet a b p.le → ℝ) :=
  ∀ u, ∀ ε > 0, ∃ δ > 0, ∀ v, d v u < δ → dist v.val.2 u.val.2 < ε

theorem exercise_7_5_12_a (p : a < b) :
    derivativeContinuous p (fun u v => ‖u.val.1-v.val.1‖+‖u.val.2-v.val.2‖) := by
  refine fun u ε e => ⟨ε,e,fun v i => ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) i
abbrev DerivativeInGraphNorm := @exercise_7_5_12_a -- 295:3-15 The derivative projection is nonexpanding in the sum norm.

def jetOf (p : a < b) (f g : ℝ → ℝ) (c : Continuous f) (d : Continuous g)
    (h : ∀ x, HasDerivAt f (g x) x) : Jet a b p.le := by
  refine ⟨(⟨fun x => f x,c.comp continuous_subtype_val⟩,
    ⟨fun x => g x,d.comp continuous_subtype_val⟩),fun x => ?_⟩
  refine (h x).hasDerivWithinAt.congr (fun z hz => ?_) ?_
  · simp [stretch,projIcc_of_mem _ hz]
  · simp [stretch]

theorem exercise_7_5_12_b (p : a < b) :
    ¬derivativeContinuous p (fun u v => ‖u.val.1-v.val.1‖) := by
  intro h
  let z := jetOf p (fun _ => 0) (fun _ => 0) continuous_const continuous_const
    (fun x => hasDerivAt_const x _)
  obtain ⟨δ,t,k⟩ := h z 1 zero_lt_one
  obtain ⟨n,u⟩ := exists_nat_one_div_lt t
  let r := (n:ℝ)+1
  have l : 0 < r := by unfold r; positivity
  let f := fun x => sin (r*(x-a))/r
  let g := fun x => cos (r*(x-a))
  have d (x) : HasDerivAt f (g x) x := by
    convert! (((hasDerivAt_id' x).sub_const a).const_mul r).sin.div_const r using 1
    unfold g; field_simp
  let v := jetOf p f g (by unfold f; fun_prop) (by unfold g; fun_prop) d
  have i : dist v.val.1 z.val.1 ≤ 1/r := by
    refine (ContinuousMap.dist_le (by positivity)).mpr fun x => ?_
    change dist (sin (r*(x.val-a))/r) (0:ℝ) ≤ 1/r
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos l]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) l.le
  have j := k v (by dsimp only; rw [← dist_eq_norm]; exact i.trans_lt u)
  have m := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist
    (f := v.val.2) (g := z.val.2) ⟨a,le_rfl,p.le⟩) j
  change dist (cos (r*(a-a))) (0:ℝ) < 1 at m
  simp at m
abbrev DerivativeNotUniformNormContinuous := @exercise_7_5_12_b -- 295:16-18 Shift and scale high-frequency sines so their derivatives retain value one at the left endpoint.

end Lebl.BasicAnalysis1.Chapter07
