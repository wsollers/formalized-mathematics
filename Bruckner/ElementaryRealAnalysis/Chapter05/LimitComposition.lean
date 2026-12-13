import Bruckner.ElementaryRealAnalysis.Chapter05.LimitAlgebraOrder
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitSequences
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field

/-! §§5.2.5–6. The outer function can be extended arbitrarily outside a
neighborhood of the limit. The real square root has its own domain. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology Real

variable {E D : Set ℝ} {x L M : ℝ} {f g F : ℝ → ℝ}

theorem p313_l20 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) :
    Tendsto (fun y => f y ^ 2) (𝓝[E \ {x}] x) (𝓝 (L ^ 2)) := by
  simpa only [pow_two] using hf.mul hf

abbrev SquareLimitFromProduct := @p313_l20

theorem p313_l27 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L))
    (hp : 0 < L) :
    x ∈ derivedSet (E ∩ {y | 0 ≤ f y}) ∧
    Tendsto (fun y => √(f y)) (𝓝[(E ∩ {y | 0 ≤ f y}) \ {x}] x) (𝓝 (√L)) := by
  exact (exercise_5_1_22 hx f L hf (.inl hp)).2

abbrev PositiveLimitAllowsRealSquareRoot := @p313_l27

theorem p313_l34 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) :
    Tendsto (fun y => Real.exp (f y)) (𝓝[E \ {x}] x) (𝓝 (Real.exp L)) := by
  exact (Real.continuous_exp.tendsto L).comp hf

abbrev ExponentiateAnExistingLimit := @p313_l34

theorem p314_l25 (F : ℝ → ℝ) (L : ℝ) :
    Tendsto F (𝓝[≠] L) (𝓝 (F L)) ↔
      ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝 L) → Tendsto (fun n => F (u n)) atTop (𝓝 (F L)) := by
  rw [← continuousAt_iff_punctured_nhds, ContinuousAt]
  exact tendsto_nhds_iff_seq_tendsto

abbrev OuterLimitAllowsSequencesHittingCenter := p314_l25

theorem theorem_5_25 (hx : x ∈ derivedSet E) (hF : Tendsto F (𝓝[≠] L) (𝓝 (F L)))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) :
    Tendsto (fun y => F (f y)) (𝓝[E \ {x}] x) (𝓝 (F L)) := by
  exact (continuousAt_iff_punctured_nhds.mpr hF).tendsto.comp hf

abbrev LimitUnderContinuousOuterFunction := @theorem_5_25

theorem p315_l18 (F : ℝ → ℝ) (L : ℝ) :
    ContinuousAt F L ↔ Tendsto F (𝓝[≠] L) (𝓝 (F L)) := by
  exact continuousAt_iff_punctured_nhds

abbrev ContinuityMeansLimitEqualsValue := p315_l18

theorem exercise_5_2_23 :
    (∃ f : ℝ → ℝ, (0 : ℝ) ∈ derivedSet (Set.univ : Set ℝ) ∧
      Tendsto f (𝓝[≠] 0) (𝓝 0) ∧ (0 : ℝ) ∉ derivedSet {y | 0 ≤ f y}) ∧
    (∀ (E : Set ℝ) (x L : ℝ) (f : ℝ → ℝ), x ∈ derivedSet E →
      Tendsto f (𝓝[E \ {x}] x) (𝓝 L) → L < 0 →
      (¬ ∃ r : ℝ, r ^ 2 = L) ∧ x ∉ derivedSet (E ∩ {y | 0 ≤ f y})) := by
  refine ⟨example_5_5_obstruction, ?_⟩
  intro E x L f hx hf hn
  refine ⟨fun ⟨r, hr⟩ => hn.not_ge (hr ▸ sq_nonneg r), ?_⟩
  intro ha
  obtain ⟨u, hu, hne, ht⟩ := (p292_l04 _ _).mp ha
  have h := (definition_5_4 hx f L).mp hf u (fun n => (hu n).1) hne ht
  exact hn.not_ge (ge_of_tendsto h (Eventually.of_forall fun n => (hu n).2))

abbrev SquareRootDomainObstructions := exercise_5_2_23

theorem exercise_5_2_24 (hx : x ∈ derivedSet E) (hF : Tendsto F (𝓝[≠] L) (𝓝 (F L)))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) :
    Tendsto (fun y => F (f y)) (𝓝[E \ {x}] x) (𝓝 (F L)) := by
  apply (definition_5_4 hx _ _).mpr
  intro u hu hne ht
  exact (p314_l25 F L).mp hF (fun n => f (u n)) ((definition_5_4 hx f L).mp hf u hu hne ht)

abbrev CompositionBySequences := @exercise_5_2_24

theorem exercise_5_2_25 (hx : x ∈ derivedSet E) (hF : Tendsto F (𝓝[≠] L) (𝓝 (F L)))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) :
    Tendsto (fun y => F (f y)) (𝓝[E \ {x}] x) (𝓝 (F L)) := by
  apply (definition_5_1 hx _ _).mpr
  intro ε hε
  obtain ⟨η, hη, houter⟩ := Metric.tendsto_nhdsWithin_nhds.mp hF ε hε
  obtain ⟨δ, hδ, hinner⟩ := (definition_5_1 hx f L).mp hf η hη
  refine ⟨δ, hδ, ?_⟩
  intro y hy hn hd
  by_cases he : f y = L
  · simpa [he] using hε
  rw [← Real.dist_eq]
  exact houter (show f y ∈ ({L} : Set ℝ)ᶜ from he)
    (by rw [Real.dist_eq]; exact hinner y hy hn hd)

abbrev CompositionByTwoRadii := @exercise_5_2_25

theorem exercise_5_2_26 (hx : x ∈ derivedSet E) (hF : Tendsto F (𝓝[≠] L) (𝓝 (F L)))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) :
    Tendsto (fun y => F (f y)) (𝓝[E \ {x}] x) (𝓝 (F L)) := by
  apply (definition_5_6 hx _ _).mpr
  intro V ho hv
  obtain ⟨W, hw, hL, hWV⟩ := mem_nhdsWithin.mp (hF (ho.mem_nhds hv))
  have hmap : MapsTo F W V := by
    intro z hz
    by_cases he : z = L
    · subst z; exact hv
    exact hWV ⟨hz, he⟩
  obtain ⟨U, hu, hxu, hUW⟩ := (definition_5_6 hx _ _).mp hf W hw hL
  exact ⟨U, hu, hxu, hmap.comp hUW⟩

abbrev CompositionByOpenSetImages := @exercise_5_2_26

theorem exercise_5_2_27 :
    ∃ f F : ℝ → ℝ, Tendsto f (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun y => F (f y)) (𝓝[≠] 0) (𝓝 1) ∧ 1 ≠ F 0 := by
  refine ⟨id, fun z => if z = 0 then 0 else 1, tendsto_id.mono_left nhdsWithin_le_nhds,
    ?_, by norm_num⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (if_neg (show y ≠ 0 from hy)).symm

abbrev DiscontinuousOuterValueChangesComposition := exercise_5_2_27

theorem note_106 (L : ℝ) : Tendsto (fun t : ℝ => |t|) (𝓝[≠] L) (𝓝 |L|) := by
  exact continuousAt_iff_punctured_nhds.mp continuous_id.abs.continuousAt

abbrev AbsoluteValueSatisfiesOuterHypothesis := note_106

theorem exercise_5_2_28 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) :
    Tendsto (fun y => |f y|) (𝓝[E \ {x}] x) (𝓝 |L|) := by
  exact theorem_5_25 hx (note_106 L) hf

abbrev AbsoluteValueByComposition := @exercise_5_2_28

theorem note_107 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L))
    (h : 0 < L ∨ ∀ᶠ y in 𝓝[E \ {x}] x, 0 ≤ f y) :
    0 ≤ L ∧ (∀ᶠ y in 𝓝[E \ {x}] x, 0 ≤ f y) ∧
    Tendsto (fun y => √(f y)) (𝓝[E \ {x}] x) (𝓝 (√L)) := by
  haveI := (p285_l11 E x).mp hx
  have hn : ∀ᶠ y in 𝓝[E \ {x}] x, 0 ≤ f y := h.elim
    (fun hp => (hf.eventually (lt_mem_nhds hp)).mono fun _ hy => le_of_lt hy) id
  exact ⟨ge_of_tendsto hf hn, hn, theorem_5_25 hx
    (continuousAt_iff_punctured_nhds.mp Real.continuous_sqrt.continuousAt) hf⟩

abbrev SufficientSquareRootAssumptions := @note_107

theorem exercise_5_2_29 (hx : x ∈ derivedSet E) (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) :
    Tendsto (fun y => √|f y|) (𝓝[E \ {x}] x) (𝓝 (√|L|)) := by
  exact (note_107 hx (exercise_5_2_28 hx hf)
    (.inr (Eventually.of_forall fun _ => abs_nonneg _))).2.2

abbrev RootOfAbsoluteValueByComposition := @exercise_5_2_29

theorem exercise_5_2_30 (hx : x ∈ derivedSet (E ∩ D))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hg : Tendsto g (𝓝[D \ {x}] x) (𝓝 M)) :
    Tendsto (fun y => max (f y) (g y)) (𝓝[(E ∩ D) \ {x}] x) (𝓝 (max L M)) ∧
    Tendsto (fun y => min (f y) (g y)) (𝓝[(E ∩ D) \ {x}] x) (𝓝 (min L M)) := by
  obtain ⟨_, _, h₁, h₂⟩ := p305_l37 hx hf hg
  have ha := (exercise_5_2_28 hx (h₁.sub h₂)).div_const 2
  have hs := (h₁.add h₂).div_const 2
  have hmax (a b : ℝ) := (p312_l10 a b).1
  have hmin (a b : ℝ) := (p312_l10 a b).2
  simp only [hmax, hmin]
  exact ⟨hs.add ha, hs.sub ha⟩

abbrev ExtremalLimitsByAbsoluteValueComposition := @exercise_5_2_30

end Bruckner.ElementaryRealAnalysis.Chapter05
