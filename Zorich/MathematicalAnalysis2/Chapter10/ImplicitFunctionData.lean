import Zorich.MathematicalAnalysis2.Chapter10.OperatorInversion
import Zorich.MathematicalAnalysis2.Chapter10.ContinuousDifferentiability
import Mathlib.Analysis.Normed.Operator.Prod

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Metric Filter Topology

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]

-- PDF 113:37–114:24. Work throughout on the open rectangle W.
-- As in (10.50), ambient functions provide the notation for
-- increments. Only values inside the rectangle enter the data.
def implicitRectangle (p : X × Y) (α β : ℝ) :=
  ball p.1 α ×ˢ ball p.2 β

-- F′ᵧ is the restriction of the total derivative to increments
-- (0,k), the binary product form of §10.3 Proposition 3.
def secondPartialOperator (A : (X × Y) →L[K] Z) : Y →L[K] Z :=
  A.comp (ContinuousLinearMap.inr K X Y)

-- D is a witness for F′ on W, with the operator norm.
-- The printed condition 3 concerns the full derivative.
-- In condition 4 the inverse is continuous in both directions
-- as specified by the footnote on printed page 97.
structure ImplicitHypotheses (p : X × Y) (α β : ℝ) (F : X × Y → Z)
    (D : X × Y → (X × Y) →L[K] Z) : Prop where
  firstRadius : 0 < α
  secondRadius : 0 < β
  vanishes : F p = 0
  continuous : ContinuousAt F p
  derivative : ∀ q ∈ implicitRectangle p α β,
    definition_10_3_2 (implicitRectangle p α β) F q (textbookOperator (D q))
  derivativeContinuous : ContinuousAt D p
  invertible : secondPartialOperator (D p) ∈ invertibleOperators K Y Z

-- The conclusions 1′–4′. The neighborhoods need not be open.
-- MapsTo records exactly the codomain of the restriction f : U → V.
def ImplicitGraph (p : X × Y) (α β : ℝ) (F : X × Y → Z) : Prop :=
  ∃ U ∈ 𝓝 p.1, ∃ V ∈ 𝓝 p.2, ∃ f : X → Y,
    MapsTo f U V ∧ U ×ˢ V ⊆ implicitRectangle p α β ∧
    (∀ x ∈ U, ∀ y ∈ V, F (x,y) = 0 ↔ y = f x) ∧
    p.2 = f p.1 ∧ ContinuousAt f p.1

-- Translating the two coordinates adds the base point p.
-- There is no translation in the target because F(p) = 0.
def translateImplicit {E : Type*} (p : X × Y) (F : X × Y → E) (q : X × Y) := F (p + q)

variable {p : X × Y} {α β : ℝ} {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}

theorem implicitRectangleTranslated (q h : X × Y) :
    h ∈ implicitRectangle (p - q) α β ↔ q + h ∈ implicitRectangle p α β := by
  simp only [implicitRectangle, Set.mem_prod, mem_ball, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add, dist_eq_norm]
  rw [show h.1 - (p.1 - q.1) = q.1 + h.1 - p.1 by abel,
    show h.2 - (p.2 - q.2) = q.2 + h.2 - p.2 by abel]

-- Adding q to every base point changes neither its admissible
-- increments nor the linear part or the remainder of (10.31).
theorem ImplicitHypotheses.translated (data : ImplicitHypotheses p α β F D) (q : X × Y) :
    ImplicitHypotheses (p - q) α β (translateImplicit q F) (translateImplicit q D) := by
  have center : q + (p - q) = p := by abel
  have add : ContinuousAt (fun t : X × Y => q + t) (p - q) :=
    continuousAt_const.add continuousAt_id
  refine ⟨data.firstRadius, data.secondRadius, ?_, ?_, ?_, ?_, ?_⟩
  · rw [translateImplicit, center, data.vanishes]
  · exact ContinuousAt.comp (g := F) (f := fun t => q + t)
      (show ContinuousAt F (q + (p - q)) by rw [center]; exact data.continuous) add
  · intro t member
    have translated := (implicitRectangleTranslated q t).mp member
    obtain ⟨_, remainder, expansion, small⟩ := data.derivative _ translated
    have openBox : IsOpen (implicitRectangle (p - q) α β) := isOpen_ball.prod isOpen_ball
    refine ⟨openBox.interior_eq.symm ▸ member, remainder, ?_, ?_⟩
    · intro h inside
      have target := (implicitRectangleTranslated q (t + h)).mp inside
      rw [← add_assoc] at target
      unfold translateImplicit
      rw [← add_assoc]
      exact expansion h target
    have increments : admissibleIncrements (implicitRectangle (p - q) α β) t =
        admissibleIncrements (implicitRectangle p α β) (q + t) := by
      ext h
      simp only [admissibleIncrements, mem_setOf_eq, implicitRectangleTranslated, add_assoc]
    rw [increments]
    exact small
  · exact ContinuousAt.comp (g := D) (f := fun t => q + t)
      (show ContinuousAt D (q + (p - q)) by rw [center]; exact data.derivativeContinuous) add
  · rw [translateImplicit, center]
    exact data.invertible

end
end Zorich.MathematicalAnalysis2.Chapter10
