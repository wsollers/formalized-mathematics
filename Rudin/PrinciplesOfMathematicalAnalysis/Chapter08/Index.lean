import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section

open Complex Real
open scoped Classical
variable {a b : ℝ} {f L K : ℝ → ℂ}

def helper_lift (a b : ℝ) (f L : ℝ → ℂ) :=
  ContinuousOn L (Icc a b) ∧ ∀ t ∈ Icc a b, cexp (L t) = f t
noncomputable abbrev CurveLogarithm := @helper_lift

def helper_index (a b : ℝ) (f : ℝ → ℂ) : ℂ :=
  if h : ∃ L, helper_lift a b f L then
    (h.choose b - h.choose a) / (2 * π * I) else 0
noncomputable abbrev LogIndex := @helper_index

theorem helper_lift_exists (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hn : ∀ t ∈ Icc a b, f t ≠ 0) : ∃ L, helper_lift a b f L := by
  let F : C(ℝ, ℂ) := ⟨fun t => f (projIcc a b hab t),
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun t => (projIcc a b hab t).property)⟩
  have N : ∀ t, F t ≠ 0 := fun t => hn _ (projIcc a b hab t).property
  obtain ⟨G, ⟨_, hG⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := a) (Complex.exp_log (N a)) N
  refine ⟨G, G.continuous.continuousOn, fun t ht => ?_⟩
  change (cexp ∘ G) t = _
  rw [hG]
  change f (projIcc a b hab t) = _
  rw [projIcc_of_mem hab ht]
noncomputable abbrev ContinuousLogOnSegment := @helper_lift_exists

theorem helper_index_eq (hab : a ≤ b) (h : helper_lift a b f L) :
    helper_index a b f = (L b - L a) / (2 * π * I) := by
  have H : ∃ K, helper_lift a b f K := ⟨_, h⟩
  rw [helper_index, dif_pos H]
  let K := H.choose
  have k : helper_lift a b f K := H.choose_spec
  let D : Icc a b → ℂ := fun t => K t - L t
  let A : Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  let B : Icc a b := ⟨b, right_mem_Icc.mpr hab⟩
  have e : ∀ t, cexp (D t) = 1 := by
    intro t
    have nz := Complex.exp_ne_zero (L t)
    rw [h.2 _ t.property] at nz
    simp [D, Complex.exp_sub, k.2 _ t.property, h.2 _ t.property, nz]
  letI := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Icc (a := a) (b := b))
  have eq : D = fun _ => D A := Complex.isCoveringMap_exp.eq_of_comp_eq
    (continuousOn_iff_continuous_restrict.mp (k.1.sub h.1)) continuous_const
    (funext fun t => Subtype.ext ((e t).trans (e A).symm)) A rfl
  have q : K b - L b = K a - L a := congrFun eq B
  exact congrArg (· / (2 * π * I)) (show K b - K a = L b - L a by linear_combination q)
noncomputable abbrev IndexFromAnyLog := @helper_index_eq

theorem exercise_8_23_lift (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hn : ∀ t ∈ Icc a b, f t ≠ 0) {v : ℝ → ℂ} (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (v t) (Ici t) t) :
    helper_index a b f = (∫ t in a..b, v t / f t) / (2 * π * I) := by
  let Q : ℝ → ℂ := fun t => v (projIcc a b hab t) / f (projIcc a b hab t)
  have C : Continuous Q := (hv.div hf hn).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun t => (projIcc a b hab t).property)
  have E : ∀ t ∈ Icc a b, Q t = v t / f t := by
    intro t ht
    simp only [Q, projIcc_of_mem hab ht]
  let P := fun t => ∫ x in a..t, Q x
  have D : ∀ t, HasDerivAt P (Q t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
      C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt
  have cp : Continuous P := continuous_iff_continuousAt.mpr fun t => (D t).continuousAt
  have Z : ∀ t ∈ Icc a b, f t * cexp (-P t) = f a * cexp (-P a) := by
    apply constant_of_has_deriv_right_zero (f := fun t => f t * cexp (-P t))
      (hf.mul cp.neg.cexp.continuousOn)
    intro t ht
    have m : t ∈ Icc a b := Ico_subset_Icc_self ht
    convert (hd t ht).mul (D t).neg.cexp.hasDerivWithinAt using 1 <;> try rfl
    rw [E t m]
    field_simp [hn t m]
    ring
  have Pa : P a = 0 := by simp [P]
  have H : helper_lift a b f (fun t => Complex.log (f a) + P t) := by
    refine ⟨(continuous_const.add cp).continuousOn, fun t ht => ?_⟩
    have z := Z t ht
    rw [Pa, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg, ← div_eq_mul_inv] at z
    rw [Complex.exp_add, Complex.exp_log (hn a (left_mem_Icc.mpr hab)), ← z,
      div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  rw [helper_index_eq hab H, add_sub_add_left_eq_sub, Pa, sub_zero]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  exact E
noncomputable abbrev IntegralIndexFormula := @exercise_8_23_lift

theorem exercise_8_23 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (h : f a = f b)
    (hn : ∀ t ∈ Icc a b, f t ≠ 0) {v : ℝ → ℂ} (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (v t) (Ici t) t) :
    ∃ n : ℤ, (∫ t in a..b, v t / f t) / (2 * π * I) = n := by
  obtain ⟨L, H⟩ := helper_lift_exists hab hf hn
  have q : cexp (L b - L a) = 1 := by
    rw [Complex.exp_sub, H.2 b (right_mem_Icc.mpr hab), H.2 a (left_mem_Icc.mpr hab), ← h,
      div_self (hn a (left_mem_Icc.mpr hab))]
  obtain ⟨n, e⟩ := Complex.exp_eq_one_iff.mp q
  refine ⟨n, ?_⟩
  rw [← exercise_8_23_lift hab hf hn hv hd, helper_index_eq hab H, e,
    mul_div_cancel_right₀ _ (by simp [Real.pi_ne_zero])]
noncomputable abbrev CurveIndex := @exercise_8_23

theorem exercise_8_23_winding (n : ℤ) :
    helper_index 0 (2 * π) (fun t => cexp (n * t * I)) = n := by
  rw [helper_index_eq (by positivity) (L := fun t => n * t * I)
    ⟨by fun_prop, fun _ _ => rfl⟩]
  push_cast
  field_simp [Real.pi_ne_zero]
  ring
noncomputable abbrev IntegerWindings := @exercise_8_23_winding

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
