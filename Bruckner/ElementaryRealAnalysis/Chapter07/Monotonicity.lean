import Bruckner.ElementaryRealAnalysis.Chapter05.MonotoneLimits
import Bruckner.ElementaryRealAnalysis.Chapter07.Derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-! §7.7. Monotonicity. Derivatives at included endpoints are relative to the
interval; the mean value point is always an interior point. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

variable {I : Set ℝ} {f : ℝ → ℝ} {a b : ℝ}

theorem p457_l58 (hI : I.OrdConnected) (hc : ContinuousOn f I)
    (hd : DifferentiableOn ℝ f (interior I)) (hp : ∀ x ∈ interior I, 0 ≤ deriv f x) :
    MonotoneOn f I :=
  monotoneOn_of_deriv_nonneg hI.convex hc hd hp

abbrev InteriorSlopeCriterionForNondecrease := @p457_l58

abbrev definition_7_22_1 := Chapter05.NondecreasingOn
abbrev NondecreasingOnInterval := definition_7_22_1

abbrev definition_7_22_2 := Chapter05.IncreasingOn
abbrev IncreasingOnInterval := definition_7_22_2

open Chapter05 (NondecreasingOn IncreasingOn)

theorem p457_l64 (f : ℝ → ℝ) (I : Set ℝ) :
    (NondecreasingOn f I ↔ ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → x < y → f x ≤ f y) ∧
    (Chapter05.NonincreasingOn f I ↔ ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → x < y → f y ≤ f x) ∧
    (Chapter05.DecreasingOn f I ↔ ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → x < y → f y < f x) :=
  ⟨(Chapter05.p356_l04 f I).1, (Chapter05.p356_l04 f I).2, Iff.rfl⟩

abbrev ComparingStrictlyOrderedArguments := p457_l64

theorem p457_l65 (k : ℝ) (I : Set ℝ) :
    NondecreasingOn (fun _ => k) I ∧ Chapter05.NonincreasingOn (fun _ => k) I ∧
      (I.Nontrivial → ¬ IncreasingOn (fun _ => k) I ∧
        ¬ Chapter05.DecreasingOn (fun _ => k) I) := by
  refine ⟨fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun hI => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hI.exists_lt
  exact ⟨fun h => lt_irrefl k (h hx hy hxy), fun h => lt_irrefl k (h hx hy hxy)⟩

abbrev ConstantFunctionsAndStrictness := p457_l65

theorem p458_l06 (f : ℝ → ℝ) (I : Set ℝ) :
    Chapter05.MonotonicOn f I ↔ IncreasingOn f I ∨ Chapter05.DecreasingOn f I ∨
      NondecreasingOn f I ∨ Chapter05.NonincreasingOn f I := by
  refine ⟨fun h => .inr (.inr h), ?_⟩
  rintro (hi | hd | hw)
  · exact Or.inl hi.monotoneOn
  · exact Or.inr hd.antitoneOn
  · exact hw

abbrev FourFormsOfMonotonicity := p458_l06

theorem example_7_23 :
    let f : ℝ → ℝ := fun x => if x < 0 then x else x + 1
    StrictMono f ∧ ¬ ContinuousAt f 0 := by
  intro f
  constructor
  · intro x y hxy
    dsimp only [f]
    split_ifs <;> linarith
  · intro hc
    have h0 : 0 < f 0 := by simp [f]
    have h : ∀ᶠ x in 𝓝[<] (0 : ℝ), 0 < f x :=
      (hc.tendsto.eventually (eventually_gt_nhds h0)).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hp, hx⟩ := (h.and self_mem_nhdsWithin).exists
    have hx' : x < 0 := hx
    rw [show f x = x from if_pos hx'] at hp
    exact hx'.not_ge hp.le

abbrev IncreasingFunctionWithUnitJump := example_7_23

theorem p458_l08 :
    ∃ f : ℝ → ℝ, Chapter05.MonotonicOn f univ ∧ ¬ DifferentiableAt ℝ f 0 ∧
      ¬ ContinuousAt f 0 := by
  obtain ⟨hm, hc⟩ := example_7_23
  exact ⟨fun x => if x < 0 then x else x + 1, Or.inl (hm.monotone.monotoneOn _),
    fun hd => hc hd.continuousAt, hc⟩

abbrev MonotonicityDoesNotImplyRegularity := p458_l08

theorem p458_l30 (hI : I.OrdConnected) (hf : DifferentiableOn ℝ f I)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
    ∃ c ∈ Ioo a b, c ∈ I ∧ f b - f a = derivWithin f I c * (b - a) := by
  have hsub : Icc a b ⊆ I := hI.out ha hb
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f hab (hf.continuousOn.mono hsub)
    (hf.mono (Ioo_subset_Icc_self.trans hsub))
  have hn : I ∈ 𝓝 c := mem_of_superset (Icc_mem_nhds hc.1 hc.2) hsub
  refine ⟨c, hc, hsub (Ioo_subset_Icc_self hc), ?_⟩
  rw [derivWithin_of_mem_nhds hn]
  exact ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm

abbrev NetChangeAtAnInteriorSlope := @p458_l30

theorem theorem_7_24_i (hI : I.OrdConnected) (hf : DifferentiableOn ℝ f I)
    (hp : ∀ x ∈ I, 0 ≤ derivWithin f I x) : NondecreasingOn f I := by
  apply monotoneOn_iff_forall_lt.mpr
  intro a ha b hb hab
  obtain ⟨c, _, hc, he⟩ := p458_l30 hI hf ha hb hab
  rw [← sub_nonneg, he]
  exact mul_nonneg (hp c hc) (sub_nonneg.mpr hab.le)

abbrev NonnegativeDerivativeGivesNondecrease := @theorem_7_24_i

theorem theorem_7_24_ii (hI : I.OrdConnected) (hf : DifferentiableOn ℝ f I)
    (hp : ∀ x ∈ I, 0 < derivWithin f I x) : IncreasingOn f I := by
  refine strictMonoOn_of_deriv_pos hI.convex hf.continuousOn fun x hx => ?_
  rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
  exact hp x (interior_subset hx)

abbrev PositiveDerivativeGivesIncrease := @theorem_7_24_ii

theorem theorem_7_24_iii (hI : I.OrdConnected) (hf : DifferentiableOn ℝ f I)
    (hn : ∀ x ∈ I, derivWithin f I x ≤ 0) : Chapter05.NonincreasingOn f I := by
  refine antitoneOn_of_deriv_nonpos hI.convex hf.continuousOn (hf.mono interior_subset)
    fun x hx => ?_
  rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
  exact hn x (interior_subset hx)

abbrev NonpositiveDerivativeGivesNonincrease := @theorem_7_24_iii

theorem theorem_7_24_iv (hI : I.OrdConnected) (hf : DifferentiableOn ℝ f I)
    (hn : ∀ x ∈ I, derivWithin f I x < 0) : Chapter05.DecreasingOn f I := by
  refine strictAntiOn_of_deriv_neg hI.convex hf.continuousOn fun x hx => ?_
  rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
  exact hn x (interior_subset hx)

abbrev NegativeDerivativeGivesDecrease := @theorem_7_24_iv

theorem theorem_7_24_v (hI : I.OrdConnected) (hf : DifferentiableOn ℝ f I)
    (hz : ∀ x ∈ I, derivWithin f I x = 0) : ∃ k, ∀ x ∈ I, f x = k := by
  have hm := theorem_7_24_i hI hf fun x hx => (hz x hx).ge
  have ha := theorem_7_24_iii hI hf fun x hx => (hz x hx).le
  rcases I.eq_empty_or_nonempty with rfl | ⟨a, ha'⟩
  · exact ⟨0, fun _ hx => (notMem_empty _ hx).elim⟩
  refine ⟨f a, fun x hx => ?_⟩
  rcases le_total x a with h | h
  · exact le_antisymm (hm hx ha' h) (ha hx ha' h)
  · exact le_antisymm (ha ha' hx h) (hm ha' hx h)

abbrev ZeroDerivativeGivesConstancy := @theorem_7_24_v

end Bruckner.ElementaryRealAnalysis.Chapter07
