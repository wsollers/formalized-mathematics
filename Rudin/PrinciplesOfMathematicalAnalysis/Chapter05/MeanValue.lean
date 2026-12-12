import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.Derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

theorem definition_5_7 {X : Type*} [MetricSpace X] (u : X → ℝ) (p : X) :
    (IsLocalMax u p ↔ ∃ δ > 0, ∀ q, dist p q < δ → u q ≤ u p) ∧
    (IsLocalMin u p ↔ ∃ δ > 0, ∀ q, dist p q < δ → u p ≤ u q) := by
  change ((∀ᶠ q in 𝓝 p, u q ≤ u p) ↔ _) ∧ ((∀ᶠ q in 𝓝 p, u p ≤ u q) ↔ _)
  simp only [Metric.eventually_nhds_iff,dist_comm p]
  exact ⟨trivial,trivial⟩
noncomputable abbrev MetricLocalExtrema := @definition_5_7

theorem theorem_5_8 (h : HasDerivAt f m x) (e : IsLocalMax f x ∨ IsLocalMin f x) : m = 0 :=
  e.elim (fun k => k.hasDerivAt_eq_zero h) (fun k => k.hasDerivAt_eq_zero h)
noncomputable abbrev StationaryInteriorExtrema := @theorem_5_8

theorem theorem_5_8_signs (h : IsLocalMax f x) :
    (∀ᶠ t in 𝓝[<] x, 0 ≤ slope f x t) ∧ (∀ᶠ t in 𝓝[>] x, slope f x t ≤ 0) := by
  have H : ∀ᶠ t in 𝓝 x, f t ≤ f x := h
  constructor
  · filter_upwards [self_mem_nhdsWithin,H.filter_mono nhdsWithin_le_nhds] with t ht he
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr he) (sub_nonpos.mpr (le_of_lt ht))
  filter_upwards [self_mem_nhdsWithin,H.filter_mono nhdsWithin_le_nhds] with t ht he
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sub_nonneg.mpr (le_of_lt ht))
noncomputable abbrev SlopeSignsAtLocalMaximum := @theorem_5_8_signs

theorem theorem_5_9 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (df : ∀ t ∈ Ioo a b, HasDerivAt f (F t) t) (hg : ContinuousOn g (Icc a b))
    (dg : ∀ t ∈ Ioo a b, HasDerivAt g (G t) t) :
    ∃ t ∈ Ioo a b, (f b-f a)*G t = (g b-g a)*F t :=
  exists_ratio_hasDerivAt_eq_ratio_slope g G hab hg dg f F hf df
noncomputable abbrev GeneralizedMeanValue := @theorem_5_9

theorem theorem_5_9_aux (f g : ℝ → ℝ) (a b : ℝ) :
    let h := fun t => (f b-f a)*g t - (g b-g a)*f t
    h a = h b := by dsimp; ring
noncomputable abbrev AuxiliaryFunctionEqualEndpointValues := @theorem_5_9_aux

theorem theorem_5_10 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (df : ∀ t ∈ Ioo a b, HasDerivAt f (F t) t) :
    ∃ t ∈ Ioo a b, f b-f a = (b-a)*F t := by
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope f F hab hf df
  exact ⟨t,ht,by rw [h,mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')]⟩
noncomputable abbrev MeanValue := @theorem_5_10

theorem theorem_5_11 (h : ∀ t ∈ Ioo a b, HasDerivAt f (F t) t) :
    ((∀ t ∈ Ioo a b, 0 ≤ F t) → MonotoneOn f (Ioo a b)) ∧
    ((∀ t ∈ Ioo a b, F t = 0) → ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, f x = f y) ∧
    ((∀ t ∈ Ioo a b, F t ≤ 0) → AntitoneOn f (Ioo a b)) := by
  have hd : DifferentiableOn ℝ f (Ioo a b) := fun t ht => (h t ht).differentiableAt.differentiableWithinAt
  have hi := hd.mono interior_subset
  have u : (∀ t ∈ Ioo a b, 0 ≤ F t) → MonotoneOn f (Ioo a b) :=
    fun k => monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hd.continuousOn hi fun t ht =>
      (h t (interior_subset ht)).deriv.symm ▸ k t (interior_subset ht)
  have v : (∀ t ∈ Ioo a b, F t ≤ 0) → AntitoneOn f (Ioo a b) :=
    fun k => antitoneOn_of_deriv_nonpos (convex_Ioo _ _) hd.continuousOn hi fun t ht =>
      (h t (interior_subset ht)).deriv.symm ▸ k t (interior_subset ht)
  refine ⟨u,fun k x hx y hy => ?_,v⟩
  have l := u (fun t ht => (k t ht).ge)
  have r := v (fun t ht => (k t ht).le)
  rcases le_total x y with e|e
  · exact le_antisymm (l hx hy e) (r hx hy e)
  exact le_antisymm (r hy hx e) (l hy hx e)
noncomputable abbrev DerivativeSigns := @theorem_5_11

theorem theorem_5_12 (hab : a ≤ b) (h : ∀ t ∈ Icc a b, HasDerivWithinAt f (F t) (Icc a b) t)
    (hm : m ∈ Ioo (F a) (F b) ∪ Ioo (F b) (F a)) : m ∈ F '' Ioo a b := by
  rcases hm with k|k
  · exact exists_hasDerivWithinAt_eq_of_gt_of_lt hab h k.1 k.2
  exact exists_hasDerivWithinAt_eq_of_lt_of_gt hab h k.2 k.1
noncomputable abbrev DarbouxProperty := @theorem_5_12


end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
