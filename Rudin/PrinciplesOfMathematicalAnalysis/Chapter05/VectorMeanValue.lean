import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u v : ℝ → V}

theorem theorem_5_19 (hab : a < b) (hc : ContinuousOn u (Icc a b))
    (h : ∀ t ∈ Ioo a b, HasDerivAt u (v t) t) :
    ∃ t ∈ Ioo a b, ‖u b-u a‖ ≤ (b-a)*‖v t‖ := by
  let z := u b-u a
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun r => inner ℝ z (u r)) (inner ℝ z (v t)) t := by
    simpa using (hasDerivAt_const t z).inner ℝ (h t ht)
  obtain ⟨t,ht,e⟩ := theorem_5_10 hab (continuousOn_const.inner hc) hd
  change inner ℝ z (u b) - inner ℝ z (u a) = (b-a)*inner ℝ z (v t) at e
  rw [← inner_sub_right,show u b-u a = z from rfl,real_inner_self_eq_norm_sq] at e
  refine ⟨t,ht,?_⟩
  change ‖z‖ ≤ _
  by_cases hz : z=0
  · rw [hz,norm_zero]
    exact mul_nonneg (sub_nonneg.mpr hab.le) (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  rw [← sq,e, mul_left_comm ‖z‖]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) (sub_nonneg.mpr hab.le)
noncomputable abbrev VectorMeanValueBound := @theorem_5_19

theorem derivative_sup (hab : a < b) (hc : ContinuousOn u (Icc a b))
    (h : ∀ t ∈ Ioo a b, HasDerivAt u (v t) t)
    (hb : BddAbove ((fun t => ‖v t‖) '' Ioo a b)) :
    ‖u b-u a‖ ≤ (b-a)*sSup ((fun t => ‖v t‖) '' Ioo a b) := by
  obtain ⟨t,ht,e⟩ := theorem_5_19 hab hc h
  exact e.trans (mul_le_mul_of_nonneg_left (le_csSup hb ⟨t,ht,rfl⟩) (sub_nonneg.mpr hab.le))
noncomputable abbrev DerivativeSupremumBound := @derivative_sup

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
