import Tao.Analysis2.Chapter02.Continuity

/-! §2.1. Counterexamples and restrictions (PDF 38, 40). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set
open scoped Classical

variable {X Y : Type*} {d : X → X → ℝ} {ρ : Y → Y → ℝ} {f : X → Y}

def spike (a x : ℝ) : ℝ := if x = a then 1 else 0

theorem spike_discontinuous_at (a : ℝ) :
    ¬ ContinuousAtIn RealDistance RealDistance (spike a) a := by
  intro h
  obtain ⟨δ, hδ, hb⟩ := h 1 zero_lt_one
  have hne : a + δ / 2 ≠ a := by linarith
  have hm : RealDistance (a + δ / 2) a < δ := by
    change |a + δ / 2 - a| < δ
    rw [abs_lt]
    constructor <;> linarith
  have := hb _ hm
  norm_num [spike, hne, RealDistance, p016_l14] at this

theorem spike_discontinuous (a : ℝ) :
    ¬ ContinuousIn RealDistance RealDistance (spike a) :=
  fun h => spike_discontinuous_at a (h a)

/- The corollary asserts sufficiency of the two hypotheses together. None of
   these examples has both hypotheses, and each satisfies the conclusion. -/
theorem exercise_2_1_4_a :
    ∃ f g : ℝ → ℝ, ¬ ContinuousIn RealDistance RealDistance f ∧
      ContinuousIn RealDistance RealDistance g ∧ ContinuousIn RealDistance RealDistance (g ∘ f) :=
  ⟨spike 0, fun _ => 0, spike_discontinuous 0, continuousBridge.mpr continuous_const,
    continuousBridge.mpr continuous_const⟩

abbrev DiscontinuousInner := exercise_2_1_4_a

theorem exercise_2_1_4_b :
    ∃ f g : ℝ → ℝ, ContinuousIn RealDistance RealDistance f ∧
      ¬ ContinuousIn RealDistance RealDistance g ∧ ContinuousIn RealDistance RealDistance (g ∘ f) :=
  ⟨fun _ => 0, spike 0, continuousBridge.mpr continuous_const, spike_discontinuous 0,
    continuousBridge.mpr continuous_const⟩

abbrev DiscontinuousOuter := exercise_2_1_4_b

theorem exercise_2_1_4_c :
    ∃ f g : ℝ → ℝ, ¬ ContinuousIn RealDistance RealDistance f ∧
      ¬ ContinuousIn RealDistance RealDistance g ∧ ContinuousIn RealDistance RealDistance (g ∘ f) := by
  refine ⟨spike 0, spike 2, spike_discontinuous 0, spike_discontinuous 2, ?_⟩
  have he : spike 2 ∘ spike 0 = fun _ => 0 := by
    funext x
    by_cases hx : x = 0 <;> norm_num [Function.comp, spike, hx]
  rw [he]
  exact continuousBridge.mpr continuous_const

abbrev DiscontinuousPair := exercise_2_1_4_c

theorem exercise_2_1_5 (d : X → X → ℝ) (E : Set X) :
    ContinuousIn (fun x y : E => d x y) d Subtype.val :=
  fun _ ε hε => ⟨ε, hε, fun _ h => h⟩

abbrev SubspaceInclusionContinuous := @exercise_2_1_5

theorem exercise_2_1_6_at (hd : MetricLaws d) (hρ : MetricLaws ρ) (E : Set X) (x : E)
    (hf : ContinuousAtIn d ρ f x.val) :
    ContinuousAtIn (fun a b : E => d a b) ρ (fun a => f a.val) x :=
  corollary_2_1_7_a (example_1_1_5 hd E) hd hρ (exercise_2_1_5 d E x) hf

abbrev RestrictDomainAt := @exercise_2_1_6_at

theorem exercise_2_1_6_converse :
    ∃ (f : ℝ → ℝ) (E : Set ℝ) (x : E),
      ContinuousAtIn (fun a b : E => RealDistance a b) RealDistance (fun a => f a.val) x ∧
        ¬ ContinuousAtIn RealDistance RealDistance f x.val := by
  refine ⟨spike 0, {0}, ⟨0, rfl⟩, ?_, spike_discontinuous_at 0⟩
  intro ε hε
  refine ⟨1, zero_lt_one, fun y _ => ?_⟩
  have hy : y.val = 0 := y.property
  change RealDistance (spike 0 y.val) (spike 0 0) < ε
  rw [hy, example_1_1_4.self]
  exact hε

abbrev RestrictionCanHideDiscontinuity := exercise_2_1_6_converse

theorem exercise_2_1_6 (hd : MetricLaws d) (hρ : MetricLaws ρ) (E : Set X)
    (hf : ContinuousIn d ρ f) :
    ContinuousIn (fun a b : E => d a b) ρ (fun a => f a.val) :=
  fun x => exercise_2_1_6_at hd hρ E x (hf x.val)

abbrev RestrictDomain := @exercise_2_1_6
abbrev remark_2_1_3 := @exercise_2_1_6
abbrev ContinuousOnSubspace := @remark_2_1_3

theorem exercise_2_1_7_at (d : X → X → ℝ) (ρ : Y → Y → ℝ) (E : Set Y)
    (hf : ∀ x, f x ∈ E) (x : X) :
    ContinuousAtIn d ρ f x ↔
      ContinuousAtIn d (fun a b : E => ρ a b) (E.codRestrict f hf) x := Iff.rfl

abbrev RestrictCodomainAt := @exercise_2_1_7_at

theorem exercise_2_1_7 (d : X → X → ℝ) (ρ : Y → Y → ℝ) (E : Set Y)
    (hf : ∀ x, f x ∈ E) :
    ContinuousIn d ρ f ↔ ContinuousIn d (fun a b : E => ρ a b) (E.codRestrict f hf) :=
  forall_congr' (exercise_2_1_7_at d ρ E hf)

abbrev RestrictCodomain := @exercise_2_1_7

end

end Tao.Analysis2.Chapter02
