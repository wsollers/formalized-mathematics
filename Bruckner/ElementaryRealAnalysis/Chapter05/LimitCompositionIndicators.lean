import Bruckner.ElementaryRealAnalysis.Chapter05.LimitComposition
import Bruckner.ElementaryRealAnalysis.Chapter04.TopologyCantor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LeftRightNhds

/-! §5.2.6. Indicators, their two horizontal graph levels, and limits.
Both indices in Exercise 5.2.37 start at one. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology Real
open Chapter04 (RationalPoints)

noncomputable section

abbrev p318_l29 (E : Set ℝ) := E.indicator (fun _ => (1 : ℝ))
abbrev RealCharacteristic := p318_l29

theorem p318_l33 (x : ℝ) :
    (x ∈ RationalPoints → RealCharacteristic RationalPoints x = 1) ∧
    (x ∉ RationalPoints → RealCharacteristic RationalPoints x = 0) := by
  exact ⟨fun h => indicator_of_mem h _, fun h => indicator_of_notMem h _⟩

abbrev RationalCharacteristicValues := p318_l33

private theorem indicatorLimitCriterion (E : Set ℝ) (l : Filter ℝ) :
    (∃ L : ℝ, Tendsto (RealCharacteristic E) l (𝓝 L)) ↔ E ∈ l ∨ Eᶜ ∈ l := by
  constructor
  · rintro ⟨L, h⟩
    by_cases he : L = 0
    · subst L
      right
      filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with y hy
      intro hE
      change RealCharacteristic E y < 1 at hy
      simp [RealCharacteristic, p318_l29, hE] at hy
    left
    filter_upwards [h.eventually (isOpen_ne.mem_nhds he)] with y hy
    by_contra hn
    exact hy (indicator_of_notMem hn _)
  · rintro (h | h)
    · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [h] with y hy
      exact (indicator_of_mem hy (fun _ => (1 : ℝ))).symm
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [h] with y hy
      exact (indicator_of_notMem (show y ∉ E from hy) (fun _ => (1 : ℝ))).symm

private theorem twoColors (E : Set ℝ) (hE : ∀ a b : ℝ, a < b →
    (Ioo a b ∩ E).Nonempty ∧ (Ioo a b ∩ Eᶜ).Nonempty) (x : ℝ) :
    (¬ ∃ L : ℝ, Tendsto (RealCharacteristic E) (𝓝[>] x) (𝓝 L)) ∧
    (¬ ∃ L : ℝ, Tendsto (RealCharacteristic E) (𝓝[<] x) (𝓝 L)) := by
  have h (a b : ℝ) (hab : a < b) : (¬ Ioo a b ⊆ E) ∧ (¬ Ioo a b ⊆ Eᶜ) := by
    obtain ⟨⟨u, hu, h₁⟩, ⟨v, hv, h₂⟩⟩ := hE a b hab
    exact ⟨fun hs => h₂ (hs hv), fun hs => hs hu h₁⟩
  rw [indicatorLimitCriterion, indicatorLimitCriterion]
  constructor
  · rintro (h₁ | h₂)
    · obtain ⟨b, hb, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₁
      exact (h x b hb).1 hs
    · obtain ⟨b, hb, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₂
      exact (h x b hb).2 hs
  · rintro (h₁ | h₂)
    · obtain ⟨a, ha, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h₁
      exact (h a x ha).1 hs
    · obtain ⟨a, ha, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h₂
      exact (h a x ha).2 hs

theorem p319_l06 (x : ℝ) :
    (¬ ∃ L : ℝ, Tendsto (RealCharacteristic RationalPoints) (𝓝[>] x) (𝓝 L)) ∧
    (¬ ∃ L : ℝ, Tendsto (RealCharacteristic RationalPoints) (𝓝[<] x) (𝓝 L)) := by
  exact twoColors RationalPoints Chapter04.example_4_2_5.2 x

abbrev RationalIndicatorHasNeitherSideLimit := p319_l06

private theorem factorialCosine (x : ℝ) (m : ℕ) :
    |Real.cos ((m.factorial : ℝ) * π * x)| = 1 ↔
      ∃ k : ℤ, (k : ℝ) = (m.factorial : ℝ) * x := by
  rw [Real.abs_cos_eq_one_iff, mul_right_comm (m.factorial : ℝ) π x]
  exact exists_congr fun _ => mul_left_inj' Real.pi_ne_zero

theorem exercise_5_2_37 (x : ℝ) :
    ∃ u : ℕ → ℝ, (∀ m : ℕ, Tendsto
      (fun n : ℕ => |Real.cos (((m + 1).factorial : ℝ) * π * x)| ^ (n + 1))
      atTop (𝓝 (u m))) ∧ Tendsto u atTop (𝓝 (RealCharacteristic RationalPoints x)) := by
  let b (m : ℕ) := |Real.cos (((m + 1).factorial : ℝ) * π * x)|
  refine ⟨fun m => if b m = 1 then 1 else 0, ?_, ?_⟩
  · intro m
    by_cases h : b m = 1
    · change Tendsto (fun n : ℕ => b m ^ (n + 1)) atTop (𝓝 (if b m = 1 then 1 else 0))
      rw [if_pos h]
      simp only [h, one_pow]
      exact tendsto_const_nhds
    change Tendsto (fun n : ℕ => b m ^ (n + 1)) atTop (𝓝 (if b m = 1 then 1 else 0))
    rw [if_neg h]
    have hm : b m < 1 := lt_of_le_of_ne (Real.abs_cos_le_one _) h
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hm).comp
      (tendsto_add_atTop_nat 1)
  · apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ RationalPoints
    · rw [(p318_l33 x).1 hx]
      obtain ⟨q, rfl⟩ := hx
      filter_upwards [eventually_ge_atTop q.den] with m hm
      apply Eq.symm
      apply if_pos
      apply (factorialCosine _ _).mpr
      obtain ⟨k, hk⟩ := Nat.dvd_factorial q.den_pos (hm.trans (Nat.le_succ m))
      refine ⟨k * q.num, ?_⟩
      rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm (q.den : ℝ), mul_assoc]
      congr 1
      simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using
        congrArg (fun a : ℚ => (a : ℝ)) (Rat.den_mul_eq_num q).symm
    rw [(p318_l33 x).2 hx]
    refine Eventually.of_forall fun m => Eq.symm (if_neg ?_)
    intro h
    obtain ⟨k, hk⟩ := (factorialCosine x (m + 1)).mp h
    have hpos : 0 < (((m + 1).factorial : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    apply hx
    refine ⟨(k : ℚ) / (m + 1).factorial, ?_⟩
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_iff hpos.ne', mul_comm, hk]

abbrev RationalIndicatorByIteratedCosineLimits := exercise_5_2_37

theorem exercise_5_2_38 (x : ℝ) :
    ∀ E ∈ ({RationalPoints, RationalPointsᶜ} : Set (Set ℝ)),
    (¬ ∃ L : ℝ, Tendsto (RealCharacteristic E) (𝓝[>] x) (𝓝 L)) ∧
    (¬ ∃ L : ℝ, Tendsto (RealCharacteristic E) (𝓝[<] x) (𝓝 L)) := by
  intro E hE
  rcases mem_insert_iff.mp hE with rfl | h
  · exact p319_l06 x
  rw [mem_singleton_iff] at h
  subst E
  refine twoColors _ ?_ x
  intro a b hab
  rw [compl_compl]
  exact (Chapter04.example_4_2_5.2 a b hab).symm

abbrev NeitherColorHasOneSidedLimits := exercise_5_2_38

private theorem twoLevelGraph (E : Set ℝ) :
    (Set.univ : Set ℝ).graphOn (RealCharacteristic E) =
      E ×ˢ ({1} : Set ℝ) ∪ Eᶜ ×ˢ ({0} : Set ℝ) := by
  ext ⟨x, y⟩
  by_cases hx : x ∈ E <;> simp [RealCharacteristic, p318_l29, hx, eq_comm]

theorem exercise_5_2_39 :
    (Set.univ : Set ℝ).graphOn (RealCharacteristic RationalPoints) =
      RationalPoints ×ˢ ({1} : Set ℝ) ∪ RationalPointsᶜ ×ˢ ({0} : Set ℝ) ∧
    Dense RationalPoints ∧ Dense RationalPointsᶜ := by
  exact ⟨twoLevelGraph _, Chapter01.theorem_1_15, dense_irrational⟩

abbrev RationalGraphTwoDenseHorizontalLevels := exercise_5_2_39

theorem exercise_5_2_40 :
    (∀ x : ℝ, ∃ L : ℝ, Tendsto (RealCharacteristic {0}) (𝓝[≠] x) (𝓝 L)) ∧
    ∀ E : Set ℝ, (∀ x : ℝ, ∃ L : ℝ, Tendsto (RealCharacteristic E) (𝓝[≠] x) (𝓝 L)) ↔
      ∀ x : ℝ, E ∈ 𝓝[≠] x ∨ Eᶜ ∈ 𝓝[≠] x := by
  refine ⟨fun x => (indicatorLimitCriterion _ _).mpr (.inr ?_), fun E =>
    forall_congr' fun x => indicatorLimitCriterion E (𝓝[≠] x)⟩
  exact nhdsNE_le_cofinite x (by simp [Filter.mem_cofinite])

abbrev TwoSidedIndicatorLimitsIffLocallyOneColorOffCenter := exercise_5_2_40

theorem exercise_5_2_41 :
    (∀ x : ℝ, (∃ R : ℝ, Tendsto (RealCharacteristic (Ici 0)) (𝓝[>] x) (𝓝 R)) ∧
      ∃ L : ℝ, Tendsto (RealCharacteristic (Ici 0)) (𝓝[<] x) (𝓝 L)) ∧
    ∀ E : Set ℝ, (∀ x : ℝ, (∃ R : ℝ, Tendsto (RealCharacteristic E) (𝓝[>] x) (𝓝 R)) ∧
      ∃ L : ℝ, Tendsto (RealCharacteristic E) (𝓝[<] x) (𝓝 L)) ↔
      ∀ x : ℝ, (∃ b > x, Ioo x b ⊆ E ∨ Ioo x b ⊆ Eᶜ) ∧
        ∃ a < x, Ioo a x ⊆ E ∨ Ioo a x ⊆ Eᶜ := by
  constructor
  · intro x
    rw [indicatorLimitCriterion, indicatorLimitCriterion]
    constructor
    · rcases lt_or_ge x 0 with h | h
      · exact .inr (mem_nhdsWithin_of_mem_nhds (by rw [compl_Ici]; exact gt_mem_nhds h))
      · exact .inl (mem_of_superset self_mem_nhdsWithin fun _ hy => h.trans (mem_Ioi.mp hy).le)
    · rcases lt_or_ge 0 x with h | h
      · exact .inl (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds h))
      · exact .inr (mem_of_superset self_mem_nhdsWithin fun _ hy =>
          (lt_of_lt_of_le (mem_Iio.mp hy) h).not_ge)
  · intro E
    apply forall_congr'
    intro x
    simp only [indicatorLimitCriterion, mem_nhdsGT_iff_exists_Ioo_subset,
      mem_nhdsLT_iff_exists_Ioo_subset, mem_Ioi, mem_Iio]
    constructor
    · rintro ⟨hr, hl⟩
      constructor
      · rcases hr with ⟨b, hb, hs⟩ | ⟨b, hb, hs⟩
        · exact ⟨b, hb, .inl hs⟩
        · exact ⟨b, hb, .inr hs⟩
      · rcases hl with ⟨a, ha, hs⟩ | ⟨a, ha, hs⟩
        · exact ⟨a, ha, .inl hs⟩
        · exact ⟨a, ha, .inr hs⟩
    · rintro ⟨⟨b, hb, hr⟩, ⟨a, ha, hl⟩⟩
      exact ⟨hr.imp (fun h => ⟨b, hb, h⟩) (fun h => ⟨b, hb, h⟩),
        hl.imp (fun h => ⟨a, ha, h⟩) (fun h => ⟨a, ha, h⟩)⟩

abbrev OneSidedIndicatorLimitsIffSeparateMonochromeIntervals := exercise_5_2_41

private theorem cantorInteriorEmpty : interior cantorSet = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨a, b, h, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨y, hxy, hyb⟩ := exists_between h.2
  obtain ⟨u, v, hxu, huv, hvy, hd⟩ := Chapter04.exercise_4_4_9_e x y (hs h)
    (hs ⟨h.1.trans hxy, hyb⟩) hxy
  obtain ⟨z, huz, hzv⟩ := exists_between huv
  exact disjoint_left.mp hd ⟨huz, hzv⟩ (hs ⟨h.1.trans (hxu.trans huz), hzv.trans (hvy.trans hyb)⟩)

theorem note_112 (x : ℝ) :
    (x ∉ cantorSet → ∃ a b : ℝ, x ∈ Ioo a b ∧ Ioo a b ⊆ cantorSetᶜ) ∧
    (x ∈ cantorSet → ∃ u v : ℕ → ℝ, (∀ n, u n ∈ cantorSet ∧ u n ≠ x ∧ v n ∉ cantorSet) ∧
      Tendsto u atTop (𝓝 x) ∧ Tendsto v atTop (𝓝 x)) := by
  refine ⟨fun hx => mem_nhds_iff_exists_Ioo_subset.mp
    (isClosed_cantorSet.isOpen_compl.mem_nhds hx), ?_⟩
  intro hx
  have hd : Dense cantorSetᶜ := interior_eq_empty_iff_dense_compl.mp cantorInteriorEmpty
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (hd x)
  let e := cantorSetHomeomorphNatToBool
  let w := e ⟨x, hx⟩
  let flip (n i : ℕ) := if i = n then !(w i) else w i
  have hf : Tendsto flip atTop (𝓝 w) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [flip, hn.ne]
  have hu : Tendsto (fun n => e.symm (flip n)) atTop (𝓝 (⟨x, hx⟩ : cantorSet)) := by
    simpa only [Function.comp_def, w, Homeomorph.symm_apply_apply] using (e.symm.continuous.tendsto w).comp hf
  refine ⟨fun n => (e.symm (flip n) : ℝ), v, fun n => ⟨(e.symm (flip n)).property, ?_, hv n⟩,
    (continuous_subtype_val.tendsto _).comp hu, ht⟩
  intro he
  have hsub : e.symm (flip n) = (⟨x, hx⟩ : cantorSet) := Subtype.ext he
  have hflip : flip n = w := (e.apply_symm_apply _).symm.trans (congrArg e hsub)
  have h := congrFun hflip n
  cases hbit : w n <;> simp [flip, hbit] at h

abbrev CantorComplementIntervalsAndTwoApproachingSequences := note_112

theorem p322_l12 (x : ℝ) :
    (x ∉ cantorSet → Tendsto (RealCharacteristic cantorSet) (𝓝[≠] x) (𝓝 0)) ∧
    (x ∈ cantorSet → ¬ ∃ L : ℝ, Tendsto (RealCharacteristic cantorSet) (𝓝[≠] x) (𝓝 L)) := by
  constructor
  · intro hx
    obtain ⟨a, b, h, hs⟩ := (note_112 x).1 hx
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h)] with y hy
    exact (indicator_of_notMem (show y ∉ cantorSet from hs hy) _).symm
  · rintro hx ⟨L, hL⟩
    obtain ⟨u, v, h, hu, hv⟩ := (note_112 x).2 hx
    have hu' : Tendsto u atTop (𝓝[≠] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall fun n => (h n).2.1⟩
    have hv' : Tendsto v atTop (𝓝[≠] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hv, Eventually.of_forall fun n =>
        show v n ≠ x from fun he => (h n).2.2 (he.symm ▸ hx)⟩
    have h₁ : Tendsto (RealCharacteristic cantorSet ∘ u) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun n => (indicator_of_mem (h n).1 (fun _ => (1 : ℝ))).symm
    have h₀ : Tendsto (RealCharacteristic cantorSet ∘ v) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n => (indicator_of_notMem (h n).2.2 (fun _ => (1 : ℝ))).symm
    exact one_ne_zero ((tendsto_nhds_unique h₁ (hL.comp hu')).trans
      (tendsto_nhds_unique (hL.comp hv') h₀))

abbrev CantorIndicatorLimitDichotomy := p322_l12

theorem exercise_5_2_44 :
    (Set.univ : Set ℝ).graphOn (RealCharacteristic cantorSet) =
      cantorSet ×ˢ ({1} : Set ℝ) ∪ cantorSetᶜ ×ˢ ({0} : Set ℝ) ∧
    ∀ x : ℝ, (x ∉ cantorSet → Tendsto (RealCharacteristic cantorSet) (𝓝[≠] x) (𝓝 0)) ∧
      (x ∈ cantorSet → ¬ ∃ L : ℝ, Tendsto (RealCharacteristic cantorSet) (𝓝[≠] x) (𝓝 L)) := by
  exact ⟨twoLevelGraph _, p322_l12⟩

abbrev CantorIndicatorGraphAndLimits := exercise_5_2_44

end
end Bruckner.ElementaryRealAnalysis.Chapter05
