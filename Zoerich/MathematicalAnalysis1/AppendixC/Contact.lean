import Zoerich.MathematicalAnalysis1.AppendixC.Dual
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Zoerich.MathematicalAnalysis1.AppendixC
noncomputable section
open Set Filter Topology

variable {I : Set ℝ} {f : ℝ → ℝ} {x p : ℝ}

-- (C.3). A maximum on the domain is an ambient local maximum here.
theorem p591_l06 (hx : x ∈ interior I) (df : DifferentiableAt ℝ f x)
    (hm : IsMaxOn (fun y => p*y-f y) I x) : p = deriv f x := by
  have h := hm.isLocalMax (mem_interior_iff_mem_nhds.mp hx)
  have z := h.hasDerivAt_eq_zero (((hasDerivAt_id' x).const_mul p).sub df.hasDerivAt)
  linarith
abbrev InteriorContactSlope := @p591_l06

theorem p591_l11 (hx : x ∈ interior I) (df : DifferentiableAt ℝ f x)
    (hm : IsMaxOn (fun y => p*y-f y) I x) :
    p ∈ (YoungDual I f).1 ∧ (YoungDual I f).2 p = p*x-f x ∧
      p*x-f x = x*deriv f x-f x := by
  have e := Chapter05.exercise_5_4_8_d_corrected (f := f) (p := p)
    (interior_subset hx) (by
      intro y hy
      have h : p*y-f y ≤ p*x-f x := isMaxOn_iff.mp hm y hy
      linarith)
  exact ⟨e.1,e.2,by rw [p591_l06 hx df hm, mul_comm]⟩
abbrev EulerContactValue := @p591_l11

-- The secant proof of §5.4 also works at an included endpoint with
-- an ambient derivative. No differentiability away from x is needed.
theorem p591_l20 (hf : ConvexOn ℝ I f) (hx : x ∈ I) (df : HasDerivAt f p x) :
    IsLocalMaxOn (fun y => p*y-f y) I x ∧ IsMaxOn (fun y => p*y-f y) I x ∧
    p ∈ (YoungDual I f).1 ∧ (YoungDual I f).2 p = p*x-f x := by
  have support (y : ℝ) (hy : y ∈ I) : f x + p*(y-x) ≤ f y := by
    rcases lt_trichotomy x y with h|rfl|h
    · have k := hf.le_slope_of_hasDerivAt hx hy h df
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at k
      linarith
    · simp
    · have k := hf.slope_le_of_hasDerivAt hy hx h df
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at k
      linarith
  have m : IsMaxOn (fun y => p*y-f y) I x := isMaxOn_iff.mpr (by
    intro y hy
    change p*y-f y ≤ p*x-f x
    linarith [support y hy])
  exact ⟨m.localize,m,Chapter05.exercise_5_4_8_d_corrected hx support⟩
abbrev ConvexStationaryMaximum := @p591_l20

-- Strict increase is not surjectivity onto the entire finite domain.
theorem p591_l23_obstruction :
    StrictConvexOn ℝ univ Real.exp ∧ Differentiable ℝ Real.exp ∧
    0 ∈ (YoungDual univ Real.exp).1 ∧ ¬∃ x, deriv Real.exp x = 0 :=
  ⟨strictConvexOn_exp, Real.differentiable_exp, Chapter05.exercise_5_4_8_d_obstruction⟩
abbrev MissingEndpointSlope := @p591_l23_obstruction

theorem p591_l23_corrected (hf : StrictConvexOn ℝ I f)
    (df : ∀ y ∈ I, DifferentiableAt ℝ f y) :
    StrictMonoOn (deriv f) I ∧
    ∀ p : ℝ, (∃! x, x ∈ I ∧ deriv f x = p) ↔ p ∈ deriv f '' I := by
  have h := hf.strictMonoOn_deriv df
  refine ⟨h,fun p => ⟨?_,?_⟩⟩
  · rintro ⟨x,⟨hx,e⟩,_⟩
    exact ⟨x,hx,e⟩
  · rintro ⟨x,hx,e⟩
    exact ⟨x,⟨hx,e⟩,fun y hy => h.injOn hy.1 hx (hy.2.trans e.symm)⟩
abbrev UniqueSlopePreimage := @p591_l23_corrected

theorem p591_l25 {S : Set ℝ} (hf : ConvexOn ℝ I f) (u : ℝ → ℝ)
    (hu : MapsTo u S I) (df : ∀ t ∈ S, HasDerivAt f t (u t)) :
    S ⊆ (YoungDual I f).1 ∧ EqOn (YoungDual I f).2 (fun t => t*u t-f (u t)) S :=
  ⟨fun t ht => (p591_l20 hf (hu ht) (df t ht)).2.2.1,
    fun t ht => (p591_l20 hf (hu ht) (df t ht)).2.2.2⟩
abbrev SubstituteSlopeSolution := @p591_l25

end
end Zoerich.MathematicalAnalysis1.AppendixC
