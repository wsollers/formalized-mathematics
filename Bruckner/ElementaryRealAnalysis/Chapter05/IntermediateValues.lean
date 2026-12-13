import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Topology.Order.IntermediateValue

/-! §5.4.1. We order the arguments, but allow either order of their values.
The strict target interval is empty when the two values agree. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set

def definition_5_27 (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, a < b → ∀ d ∈ uIoo (f a) (f b), ∃ c ∈ Ioo a b, f c = d

abbrev IntermediateValueOn := definition_5_27

theorem p328_l11 {I : Set ℝ} (hI : I.OrdConnected) {F D : ℝ → ℝ}
    (h : ∀ x ∈ I, HasDerivWithinAt F (D x) I x) :
    IntermediateValueOn D I := by
  intro a ha b hb hab d hd
  have hsub : Icc a b ⊆ I := hI.out ha hb
  have hD : ∀ x ∈ Icc a b, HasDerivWithinAt F (D x) (Icc a b) x :=
    fun x hx => (h x (hsub hx)).mono hsub
  rcases le_total (D a) (D b) with hu | hu
  · rw [uIoo_of_le hu] at hd
    exact exists_hasDerivWithinAt_eq_of_gt_of_lt hab.le hD hd.1 hd.2
  · rw [uIoo_of_ge hu] at hd
    exact exists_hasDerivWithinAt_eq_of_lt_of_gt hab.le hD hd.2 hd.1

abbrev DerivativesHaveIntermediateValues := @p328_l11

end Bruckner.ElementaryRealAnalysis.Chapter05
