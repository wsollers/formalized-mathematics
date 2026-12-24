import Tao.Analysis2.Chapter07.MeasurableArithmetic
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Lemma 7.5.8 and Definition 7.5.9. First recover closed rays,
then use the one-dimensional boxes as in Exercise 7.5.4. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set

variable {n : ℕ} {Ω : Set (Coordinates n)} {f : Coordinates n → ℝ}

theorem p179_l23 (h : ∀ a : ℝ, Lebesgue (Ω ∩ f ⁻¹' Ioi a)) (a : ℝ) :
    Lebesgue (Ω ∩ f ⁻¹' Ici a) := by
  let E (q : {q : ℚ // (q:ℝ) < a}) := Ω ∩ f ⁻¹' Ioi (q.val:ℝ)
  have he : Ω ∩ f ⁻¹' Ici a = ⋂ q, E q := by
    ext x
    rw [mem_iInter]
    refine ⟨fun hx q => ⟨hx.1,q.property.trans_le hx.2⟩,?_⟩
    intro hx
    obtain ⟨q,hq⟩ := exists_rat_lt a
    refine ⟨(hx ⟨q,hq⟩).1,show a ≤ f x from le_of_not_gt ?_⟩
    intro hlt
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hlt
    exact hr.not_ge (le_of_lt (hx ⟨r,hr'⟩).2)
  rw [he]
  exact (lemma_7_4_9 (E := E) fun q => h q.val).2

abbrev ClosedRayPreimages := @p179_l23

theorem lemma_7_5_8 : MeasurableOnDomain Ω f ↔
    ∀ a : ℝ, Lebesgue (Ω ∩ f ⁻¹' Ioi a) := by
  refine ⟨fun h a => h _ isOpen_Ioi,?_⟩
  intro h
  let g (x : Coordinates n) : Coordinates 1 := fun _ => f x
  have hg : MeasurableOnDomain Ω g := by
    apply lemma_7_5_3.mpr
    intro B
    have he : Ω ∩ g ⁻¹' inside B =
        (Ω ∩ f ⁻¹' Ioi (B.lo 0)) \ (Ω ∩ f ⁻¹' Ici (B.hi 0)) := by
      rw [(p161_l37 B).1]
      ext x
      by_cases hx : x ∈ Ω <;> simp [g,hx]
    rw [he]
    exact measurableDifference (h _) (p179_l23 h _)
  exact corollary_7_5_4.mp hg 0

abbrev MeasurableByOpenRays := @lemma_7_5_8
abbrev exercise_7_5_4 := @lemma_7_5_8
abbrev VerifyOpenRayCriterion := @exercise_7_5_4

def definition_7_5_9 (Ω : Set (Coordinates n)) (f : Coordinates n → EReal) :=
  ∀ a : ℝ, Lebesgue (Ω ∩ f ⁻¹' Ioi (a:EReal))

abbrev ExtendedMeasurable (Ω : Set (Coordinates n)) (f : Coordinates n → EReal) :=
  definition_7_5_9 Ω f

theorem p178_l22 : ExtendedMeasurable Ω (fun x => (f x : EReal)) ↔
    MeasurableOnDomain Ω f := by
  rw [lemma_7_5_8]
  have he (a : ℝ) : (fun x => (f x : EReal)) ⁻¹' Ioi (a:EReal) = f ⁻¹' Ioi a := by
    ext x
    exact EReal.coe_lt_coe_iff
  simp only [ExtendedMeasurable,definition_7_5_9,he]

abbrev ExtendedRealCompatibility := @p178_l22

end

end Tao.Analysis2.Chapter07
