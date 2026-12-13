import Bruckner.ElementaryRealAnalysis.Chapter04.ChallengeDistanceSets
import Bruckner.ElementaryRealAnalysis.Chapter05.UniformCore

/-! §5.6, Exercises 6, 7 and 10; Notes 120, 121 and 123. Compact pieces
may intersect. The finite gluing proof uses closedness, not a positive gap. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

private theorem uniformOfConstantOn {f : ℝ → ℝ} {A : Set ℝ} (c : ℝ)
    (h : ∀ t ∈ A, f t = c) : UniformContinuousOn f A :=
  (show UniformContinuous (fun _ : ℝ => c) from uniformContinuous_const).uniformContinuousOn.congr
    (fun t ht => (h t ht).symm)

private theorem smallStepAtOne {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 2 * r < δ := by
  refine ⟨min (δ / 3) (1 / 2), by positivity, ?_, ?_⟩
  · exact (min_le_right _ _).trans_lt (by norm_num)
  · linarith [min_le_left (δ / 3) (1 / 2)]

theorem exercise_5_6_6_a :
    ∃ f : ℝ → ℝ, UniformContinuousOn f (Ioo 0 1) ∧ UniformContinuousOn f (Icc 1 2) ∧
      ¬ ContinuousOn f (Ioo 0 1 ∪ Icc 1 2) := by
  let f : ℝ → ℝ := fun t => if t < 1 then 0 else 1
  refine ⟨f, uniformOfConstantOn 0 (fun t ht => if_pos ht.2),
    uniformOfConstantOn 1 (fun t ht => if_neg ht.1.not_gt), ?_⟩
  intro hc
  obtain ⟨δ, hδ, h⟩ := (p343_l16 _ _).mp hc 1 (Or.inr ⟨le_rfl, by norm_num⟩) 1 zero_lt_one
  obtain ⟨r, hr, hr₁, hrδ⟩ := smallStepAtOne hδ
  have hl : 1 - r < 1 := sub_lt_self _ hr
  have hb := h (1 - r) (Or.inl ⟨sub_pos.mpr hr₁, hl⟩)
    (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have h₀ : f (1 - r) = 0 := if_pos hl
  have h₁ : f 1 = 1 := if_neg (lt_irrefl _)
  norm_num [h₀, h₁] at hb

abbrev PiecewiseUniformCanFailContinuityAtJoin := exercise_5_6_6_a

theorem note_5_6_7_two {A B : Set ℝ} {f : ℝ → ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (hf : UniformContinuousOn f A) (hg : UniformContinuousOn f B) :
    UniformContinuousOn f (A ∪ B) :=
  exercise_5_6_1 (hA.union hB)
    (hf.continuousOn.union_of_isClosed hg.continuousOn hA.isClosed hB.isClosed)

abbrev GlueTwoCompactPiecesEvenWithOverlap := @note_5_6_7_two

theorem exercise_5_6_7_a {ι : Type*} [Finite ι] {X : ι → Set ℝ} {f : ℝ → ℝ}
    (hX : ∀ i, IsCompact (X i)) (hf : ∀ i, UniformContinuousOn f (X i)) :
    UniformContinuousOn f (⋃ i, X i) := by
  have h (S : Set ι) (hS : S.Finite) :
      IsCompact (⋃ i ∈ S, X i) ∧ UniformContinuousOn f (⋃ i ∈ S, X i) := by
    induction S, hS using Set.Finite.induction_on with
    | empty =>
      rw [biUnion_empty]
      exact ⟨isCompact_empty, uniformOfConstantOn 0 (by simp)⟩
    | @insert i S _ _ ih =>
      rw [biUnion_insert]
      exact ⟨(hX i).union ih.1, note_5_6_7_two (hX i) ih.1 (hf i) ih.2⟩
  simpa only [biUnion_univ] using (h Set.univ finite_univ).2

abbrev UniformContinuityOnFiniteUnionOfCompactPieces := @exercise_5_6_7_a

theorem note_5_6_7_overlap :
    ∃ A B : Set ℝ, IsCompact A ∧ IsCompact B ∧ A.Nonempty ∧ B.Nonempty ∧
      Chapter04.DistanceBetweenRealSets A B = 0 :=
  ⟨{0}, Icc 0 1, isCompact_singleton, isCompact_Icc, singleton_nonempty _,
    ⟨0, le_rfl, zero_le_one⟩, Chapter04.exercise_4_7_11_a _ _ ⟨0, rfl, le_rfl, zero_le_one⟩⟩

abbrev CompactPiecesCanHaveZeroDistance := note_5_6_7_overlap

theorem note_5_6_7_corrected {A B : Set ℝ} (ha : A.Nonempty) (hb : B.Nonempty)
    (hA : IsCompact A) (hB : IsCompact B) (hd : Disjoint A B) :
    0 < Chapter04.DistanceBetweenRealSets A B :=
  Chapter04.exercise_4_7_11_c A B ha hb hA hB.isClosed (disjoint_iff_inter_eq_empty.mp hd)

abbrev DisjointNonemptyCompactPiecesHavePositiveDistance := @note_5_6_7_corrected

theorem exercise_5_6_7_b :
    Bornology.IsBounded (Ioo (0 : ℝ) 1) ∧ Bornology.IsBounded (Ioo (1 : ℝ) 2) ∧
    ¬ IsClosed (Ioo (0 : ℝ) 1) ∧ ¬ IsClosed (Ioo (1 : ℝ) 2) ∧
    ∃ f : ℝ → ℝ, UniformContinuousOn f (Ioo 0 1) ∧ UniformContinuousOn f (Ioo 1 2) ∧
      ContinuousOn f (Ioo 0 1 ∪ Ioo 1 2) ∧ ¬ UniformContinuousOn f (Ioo 0 1 ∪ Ioo 1 2) := by
  let f : ℝ → ℝ := fun t => if t < 1 then 0 else 1
  have hl : UniformContinuousOn f (Ioo 0 1) :=
    uniformOfConstantOn 0 fun _ ht => if_pos ht.2
  have hr : UniformContinuousOn f (Ioo 1 2) :=
    uniformOfConstantOn 1 fun _ ht => if_neg ht.1.not_gt
  refine ⟨Metric.isBounded_Ioo _ _, Metric.isBounded_Ioo _ _,
    by norm_num [isClosed_Ioo_iff], by norm_num [isClosed_Ioo_iff], f, hl, hr,
    hl.continuousOn.union_of_isOpen hr.continuousOn isOpen_Ioo isOpen_Ioo, ?_⟩
  intro hu
  obtain ⟨δ, hδ, h⟩ := (definition_5_46 _ _).mp hu 1 zero_lt_one
  obtain ⟨r, hr₀, hr₁, hrδ⟩ := smallStepAtOne hδ
  have hleft : 1 - r < 1 := sub_lt_self _ hr₀
  have hright : 1 < 1 + r := lt_add_of_pos_right _ hr₀
  have hb := h (1 - r) (Or.inl ⟨sub_pos.mpr hr₁, hleft⟩)
    (1 + r) (Or.inr ⟨hright, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have h₀ : f (1 - r) = 0 := if_pos hleft
  have h₁ : f (1 + r) = 1 := if_neg hright.not_gt
  norm_num [h₀, h₁] at hb

abbrev MissingJoinDefeatsUniformityOnBoundedPieces := exercise_5_6_7_b

theorem exercise_5_6_6_b :
    ∃ f : ℝ → ℝ, UniformContinuousOn f (Ioo 0 1) ∧ UniformContinuousOn f (Ioo 1 2) ∧
      ContinuousOn f (Ioo 0 1 ∪ Ioo 1 2) ∧ ¬ UniformContinuousOn f (Ioo 0 1 ∪ Ioo 1 2) :=
  exercise_5_6_7_b.2.2.2.2

abbrev ContinuousUnionOfUniformRestrictionsNeedNotBeUniform := exercise_5_6_6_b

private theorem escapingRealRange {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    IsClosed (range u) ∧ ¬ Bornology.IsBounded (range u) :=
  ⟨isClosed_range_of_not_tendsto fun a φ hφ =>
    not_tendsto_nhds_of_tendsto_atTop (hu.comp hφ.tendsto_atTop) a,
    fun hb => not_bddAbove_of_tendsto_atTop hu hb.bddAbove⟩

private theorem natCastGap {i j : ℕ} (h : i < j) : (i : ℝ) + 1 ≤ j := by
  exact_mod_cast (Nat.succ_le_of_lt h)

theorem note_5_6_5_unbounded :
    IsClosed (range (fun n : ℕ => (n : ℝ))) ∧
    ¬ Bornology.IsBounded (range (fun n : ℕ => (n : ℝ))) ∧
    ∀ f : ℝ → ℝ, UniformContinuousOn f (range (fun n : ℕ => (n : ℝ))) := by
  obtain ⟨hc, hb⟩ := escapingRealRange (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨hc, hb, fun f => (definition_5_46 _ _).mpr ?_⟩
  intro ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  rcases lt_trichotomy i j with h | rfl | h
  · linarith [natCastGap h]
  · simpa using hε
  · linarith [natCastGap h]

abbrev NaturalNumbersUnboundedYetEveryMapUniform := note_5_6_5_unbounded

-- The two sets in Note 121 share the point 1. Give it value zero in both,
-- changing to one only on the shifted tail of the second set.
theorem exercise_5_6_7_c :
    ∃ A B : Set ℝ, IsClosed A ∧ IsClosed B ∧ ¬ Bornology.IsBounded A ∧
      ¬ Bornology.IsBounded B ∧ (1 : ℝ) ∈ A ∩ B ∧
      ∃ f : ℝ → ℝ, UniformContinuousOn f A ∧ UniformContinuousOn f B ∧
        ContinuousOn f (A ∪ B) ∧ ¬ UniformContinuousOn f (A ∪ B) := by
  classical
  let u : ℕ → ℝ := fun n => (n : ℝ) + 2
  let v : ℕ → ℝ := fun n => u n + 1 / u n
  let A : Set ℝ := {1} ∪ range u
  let B : Set ℝ := {1} ∪ range v
  let f : ℝ → ℝ := fun t => if t ∈ range v then 1 else 0
  have htwo (n : ℕ) : 2 ≤ u n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hpos (n : ℕ) : 0 < u n := by linarith [htwo n]
  have hlt (n : ℕ) : u n < v n := lt_add_of_pos_right _ (one_div_pos.mpr (hpos n))
  have hgt (n : ℕ) : 2 < v n := (htwo n).trans_lt (hlt n)
  have hu : Tendsto u atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
      (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hv := tendsto_atTop_mono (fun n => (hlt n).le) hu
  obtain ⟨hcu, hbu⟩ := escapingRealRange hu
  obtain ⟨hcv, hbv⟩ := escapingRealRange hv
  have hA : IsClosed A := isClosed_singleton.union hcu
  have hB : IsClosed B := isClosed_singleton.union hcv
  have h₁ : f 1 = 0 := by
    apply if_neg
    rintro ⟨n, hn⟩
    linarith [hgt n]
  have hzero (m : ℕ) : f (u m) = 0 := by
    apply if_neg
    rintro ⟨n, hn⟩
    have hnm : n < m := by
      apply (Nat.cast_lt (α := ℝ)).mp
      have h := (hlt n).trans_eq hn
      dsimp only [u] at h
      linarith
    have hsmall : 1 / u n < 1 := (div_lt_one (hpos n)).mpr (by linarith [htwo n])
    have hstep : u n + 1 ≤ u m := by
      dsimp only [u]
      linarith [natCastGap hnm]
    change u n + 1 / u n = u m at hn
    linarith
  have hone (n : ℕ) : f (v n) = 1 := if_pos (mem_range_self n)
  have hfA : UniformContinuousOn f A := by
    apply uniformOfConstantOn 0
    rintro _ (rfl | ⟨m, rfl⟩)
    · exact h₁
    · exact hzero m
  have hfB : UniformContinuousOn f B := by
    apply (definition_5_46 _ _).mpr
    intro ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    rintro _ (rfl | ⟨i, rfl⟩) _ (rfl | ⟨j, rfl⟩) hd
    · simpa using hε
    · linarith [(abs_lt.mp hd).1, hgt j]
    · linarith [(abs_lt.mp hd).2, hgt i]
    · simpa only [hone, sub_self, abs_zero] using hε
  refine ⟨A, B, hA, hB, fun hb => hbu (hb.subset subset_union_right),
    fun hb => hbv (hb.subset subset_union_right), ⟨Or.inl rfl, Or.inl rfl⟩, f, hfA, hfB,
    hfA.continuousOn.union_of_isClosed hfB.continuousOn hA hB, ?_⟩
  intro hun
  obtain ⟨δ, hδ, h⟩ := (definition_5_46 _ _).mp hun 1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hd : |v n - u n| < δ := by
    change |u n + 1 / u n - u n| < δ
    rw [add_sub_cancel_left, abs_of_pos (one_div_pos.mpr (hpos n))]
    have hl : (n : ℝ) + 1 < u n := by dsimp only [u]; linarith
    exact (one_div_lt_one_div_of_lt (by positivity) hl).trans hn
  have hb := h (v n) (Or.inr (Or.inr (mem_range_self n)))
    (u n) (Or.inl (Or.inr (mem_range_self n))) hd
  norm_num [hone, hzero] at hb

abbrev ClosedUnboundedPiecesDefeatUniformGluing := exercise_5_6_7_c

theorem note_5_6_10 (x : ℝ) (f : ℝ → ℝ) : UniformContinuousOn f {x} := by
  apply uniformOfConstantOn (f x)
  rintro _ rfl
  rfl

abbrev EveryMapUniformOnSingleton := note_5_6_10

theorem exercise_5_6_10 {X : Set ℝ} (hX : X.Finite) (f : ℝ → ℝ) :
    UniformContinuousOn f X := by
  letI : Finite X := hX.to_subtype
  have hu := exercise_5_6_7_a (X := fun x : X => ({(x : ℝ)} : Set ℝ))
    (fun _ => isCompact_singleton) (fun x => note_5_6_10 x f)
  rwa [iUnion_of_singleton_coe] at hu

abbrev FiniteUniformityByGluingSingletons := @exercise_5_6_10

end Bruckner.ElementaryRealAnalysis.Chapter05
