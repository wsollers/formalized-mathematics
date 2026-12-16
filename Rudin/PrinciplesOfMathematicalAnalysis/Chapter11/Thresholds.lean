import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.MeasureSpaces
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
open scoped ENNReal Function
variable {X : Type*}
variable [MeasurableSpace X]

theorem theorem_11_15 (f : X → EReal) :
    (definition_11_13 f ↔ Measurable f) ∧
    ((∀ a : ℝ, MeasurableSet {x | (a:EReal) ≤ f x}) ↔ Measurable f) ∧
    ((∀ a : ℝ, MeasurableSet {x | f x < (a:EReal)}) ↔ Measurable f) ∧
    ((∀ a : ℝ, MeasurableSet {x | f x ≤ (a:EReal)}) ↔ Measurable f) := by
  have h : definition_11_13 f ∨ (∀ a : ℝ, MeasurableSet {x | (a:EReal) ≤ f x}) →
      Measurable f := by
    intro H
    apply measurable_of_Ioi
    intro b
    let I := {q : ℚ // b < ((q:ℝ):EReal)}
    rcases H with H|H
    · have e : f ⁻¹' Ioi b = ⋃ q : I, {x | ((q.val:ℝ):EReal) < f x} := by
        ext x
        simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_setOf_eq]
        constructor
        · intro h
          obtain ⟨q,u,v⟩ := EReal.exists_rat_btwn_of_lt h
          exact ⟨⟨q,u⟩,v⟩
        · rintro ⟨q,l⟩
          exact q.property.trans l
      rw [e]
      exact MeasurableSet.iUnion fun q => H _
    · have e : f ⁻¹' Ioi b = ⋃ q : I, {x | ((q.val:ℝ):EReal) ≤ f x} := by
        ext x
        simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_setOf_eq]
        constructor
        · intro h
          obtain ⟨q,u,v⟩ := EReal.exists_rat_btwn_of_lt h
          exact ⟨⟨q,u⟩,v.le⟩
        · rintro ⟨q,l⟩
          exact q.property.trans_le l
      rw [e]
      exact MeasurableSet.iUnion fun q => H _
  refine ⟨⟨fun t => h (.inl t), fun t a => t measurableSet_Ioi⟩,
    ⟨fun t => h (.inr t), fun t a => t measurableSet_Ici⟩,
    ⟨fun t => h (.inr fun a => ?_), fun t a => t measurableSet_Iio⟩,
    ⟨fun t => h (.inl fun a => ?_), fun t a => t measurableSet_Iic⟩⟩
  · rw [show {x | (a:EReal) ≤ f x} = {x | f x < (a:EReal)}ᶜ by ext; simp]
    exact (t a).compl
  · rw [show {x | (a:EReal) < f x} = {x | f x ≤ (a:EReal)}ᶜ by ext; simp]
    exact (t a).compl
noncomputable abbrev MeasurableThresholds := @theorem_11_15

theorem theorem_11_16 {f : X → EReal} (h : Measurable f) :
    Measurable fun x => max (f x) (-f x) := h.max h.neg
noncomputable abbrev AbsoluteMeasurable := @theorem_11_16

theorem theorem_11_17 {f : ℕ → X → EReal} (h : ∀ i, Measurable (f i)) :
    (Measurable fun x => ⨆ i, f i x) ∧
    (Measurable fun x => limsup (fun i => f i x) atTop) ∧
    (Measurable fun x => ⨅ i, f i x) ∧
    (Measurable fun x => liminf (fun i => f i x) atTop) :=
  ⟨Measurable.iSup h, Measurable.limsup h, Measurable.iInf h, Measurable.liminf h⟩
noncomputable abbrev MeasurableLimits := @theorem_11_17

theorem theorem_11_17_parts {f g : X → EReal} (h : Measurable f) (k : Measurable g) :
    (Measurable fun x => max (f x) (g x)) ∧ (Measurable fun x => min (f x) (g x)) ∧
    (Measurable fun x => max (f x) 0) ∧ (Measurable fun x => -min (f x) 0) :=
  ⟨h.max k, h.min k, h.max measurable_const, (h.min measurable_const).neg⟩
noncomputable abbrev MeasurableParts := @theorem_11_17_parts

theorem theorem_11_17_limit {f : ℕ → X → EReal} (h : ∀ i, Measurable (f i))
    {g : X → EReal} (l : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (g x))) :
    Measurable g := by
  rw [show g = fun x => limsup (fun i => f i x) atTop from funext fun x => (l x).limsup_eq.symm]
  exact Measurable.limsup h
noncomputable abbrev MeasurablePointwiseLimit := @theorem_11_17_limit

theorem theorem_11_18 {f g : X → ℝ} (h : Measurable f) (k : Measurable g)
    {F : ℝ × ℝ → ℝ} (c : Continuous F) :
    (Measurable fun x => F (f x,g x)) ∧ Measurable (f + g) ∧ Measurable (f * g) :=
  ⟨c.measurable.comp (h.prodMk k), h.add k, h.mul k⟩
noncomputable abbrev ContinuousCombination := @theorem_11_18

theorem theorem_11_18_composition {f : X → ℝ} {g : ℝ → ℝ}
    (h : Measurable f) (k : Measurable g) : Measurable (g ∘ f) := k.comp h
noncomputable abbrev MeasurableComposition := @theorem_11_18_composition

theorem theorem_11_18_borel (f : ℝ → ℝ) :
    (∀ a, MeasurableSet {x | a < f x}) ↔ Measurable f :=
  ⟨fun h => measurable_of_Ioi h, fun h a => h measurableSet_Ioi⟩
noncomputable abbrev BorelFunction := @theorem_11_18_borel

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
