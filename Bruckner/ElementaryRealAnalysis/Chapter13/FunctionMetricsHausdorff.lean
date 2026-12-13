import Bruckner.ElementaryRealAnalysis.Chapter13.Metric
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exercises 13.3.8–9. Work in the ambient real line so a thickened
set includes the parts of its intervals outside the unit interval. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set TopologicalSpace Metric

abbrev p832_l07 :=
  {K : TopologicalSpace.NonemptyCompacts ℝ // (K : Set ℝ) ⊆ Icc 0 1}

abbrev ClosedUnitFamily := p832_l07

private def closedMember (S : Set ℝ) (hn : S.Nonempty) (hc : IsCompact S)
    (hs : S ⊆ Icc 0 1) : ClosedUnitFamily := ⟨⟨⟨S, hc⟩, hn⟩, hs⟩

theorem p832_l07_iff (S : Set ℝ) :
    (∃ K : ClosedUnitFamily, (K.val : Set ℝ) = S) ↔
      S.Nonempty ∧ IsClosed S ∧ S ⊆ Icc 0 1 := by
  constructor
  · rintro ⟨K, rfl⟩
    exact ⟨K.val.nonempty, K.val.isCompact.isClosed, K.property⟩
  · rintro ⟨hn, hc, hs⟩
    exact ⟨closedMember S hn (isCompact_Icc.of_isClosed_subset hc hs) hs, rfl⟩

abbrev ClosedUnitFamilyCharacterization := p832_l07_iff

def p832_l08 (A B : ClosedUnitFamily) :=
  sInf {r : ℝ | ∃ x ∈ A.val, ∃ y ∈ B.val, r = |x - y|}

abbrev MinimumSetSeparation := p832_l08

theorem p832_l08_glb (A B : ClosedUnitFamily) :
    IsGLB {r : ℝ | ∃ x ∈ A.val, ∃ y ∈ B.val, r = |x - y|} (MinimumSetSeparation A B) := by
  obtain ⟨x, hx⟩ := A.val.nonempty
  obtain ⟨y, hy⟩ := B.val.nonempty
  refine isGLB_csInf ⟨_, x, hx, y, hy, rfl⟩ ⟨0, ?_⟩
  rintro _ ⟨u, _, v, _, rfl⟩
  exact abs_nonneg _

abbrev SetSeparationIsGreatestLowerBound := p832_l08_glb

private theorem overlapZero {A B : ClosedUnitFamily} {x : ℝ} (ha : x ∈ A.val)
    (hb : x ∈ B.val) : MinimumSetSeparation A B = 0 := by
  have h := p832_l08_glb A B
  refine le_antisymm (h.1 ⟨x, ha, x, hb, by simp⟩) (h.2 ?_)
  rintro _ ⟨u, _, v, _, rfl⟩
  exact abs_nonneg _

private def wholeUnit : ClosedUnitFamily :=
  closedMember (Icc 0 1) (nonempty_Icc.mpr zero_le_one) isCompact_Icc (Subset.rfl)

private def unitPoint (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ClosedUnitFamily :=
  closedMember {x} (singleton_nonempty _) isCompact_singleton (singleton_subset_iff.mpr hx)

theorem exercise_13_3_8 : ¬ MetricLaws MinimumSetSeparation := by
  let A := unitPoint 0 ⟨le_rfl, zero_le_one⟩
  have hz : MinimumSetSeparation A wholeUnit = 0 :=
    overlapZero (x := 0) (show (0 : ℝ) ∈ ({0} : Set ℝ) from rfl)
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
  intro h
  have he := (h.2.1 _ _).mp hz
  have h1 : (1 : ℝ) ∈ A.val := he.symm ▸
    (show (1 : ℝ) ∈ wholeUnit.val from ⟨zero_le_one, le_rfl⟩)
  exact one_ne_zero (show (1 : ℝ) = 0 from h1)

abbrev MinimumSeparationDoesNotDistinguishIntersectingSets := exercise_13_3_8

def p832_l14 (A : Set ℝ) (δ : ℝ) := ⋃ x ∈ A, Icc (x - δ) (x + δ)
abbrev ClosedIntervalThickening := p832_l14

theorem p832_l14_iff (A : Set ℝ) (δ x : ℝ) :
    x ∈ ClosedIntervalThickening A δ ↔ ∃ y ∈ A, dist x y ≤ δ := by
  simp only [ClosedIntervalThickening, p832_l14, mem_iUnion, exists_prop, mem_Icc,
    Real.dist_eq, abs_le]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

abbrev ThickeningByClosedIntervalsMeansWithinRadius := p832_l14_iff

def p832_l16 (A B : Set ℝ) : ℝ :=
  sInf {δ : ℝ | 0 < δ ∧ A ⊆ ClosedIntervalThickening B δ ∧ B ⊆ ClosedIntervalThickening A δ}

abbrev MutualCoverDistance := p832_l16

private theorem finiteHausdorff {A B : Set ℝ} (ha : A.Nonempty) (hb : B.Nonempty)
    (sa : A ⊆ Icc 0 1) (sb : B ⊆ Icc 0 1) : hausdorffEDist A B ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded ha hb
    (isCompact_Icc.isBounded.subset sa) (isCompact_Icc.isBounded.subset sb)

theorem p832_l16_eq {A B : Set ℝ} (ha : A.Nonempty) (hb : B.Nonempty)
    (sa : A ⊆ Icc 0 1) (sb : B ⊆ Icc 0 1) :
    MutualCoverDistance A B = hausdorffDist A B := by
  let D := {δ : ℝ | 0 < δ ∧ A ⊆ ClosedIntervalThickening B δ ∧ B ⊆ ClosedIntervalThickening A δ}
  have hl : hausdorffDist A B ∈ lowerBounds D := by
    rintro δ ⟨hp, h, k⟩
    exact hausdorffDist_le_of_mem_dist hp.le
      (fun x hx => (p832_l14_iff B δ x).mp (h hx))
      (fun x hx => (p832_l14_iff A δ x).mp (k hx))
  have hu (δ : ℝ) (hδ : hausdorffDist A B < δ) : δ ∈ D := by
    refine ⟨hausdorffDist_nonneg.trans_lt hδ, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, h⟩ := exists_dist_lt_of_hausdorffDist_lt hx hδ
        (finiteHausdorff ha hb sa sb)
      exact (p832_l14_iff _ _ _).mpr ⟨y, hy, h.le⟩
    · rw [hausdorffDist_comm] at hδ
      obtain ⟨y, hy, h⟩ := exists_dist_lt_of_hausdorffDist_lt hx hδ
        (finiteHausdorff hb ha sb sa)
      exact (p832_l14_iff _ _ _).mpr ⟨y, hy, h.le⟩
  have hn : D.Nonempty := ⟨_, hu _ (lt_add_one _)⟩
  change sInf D = hausdorffDist A B
  refine le_antisymm ?_ (le_csInf hn hl)
  by_contra! h
  obtain ⟨δ, hδ, hδ'⟩ := exists_between h
  exact hδ'.not_ge (csInf_le ⟨_, hl⟩ (hu δ hδ))

abbrev MutualCoverInfimumIsHausdorffDistance := @p832_l16_eq

def p832_l15 (A B : ClosedUnitFamily) := MutualCoverDistance A.val B.val
abbrev ClosedUnitHausdorffDistance := p832_l15

private theorem coverEq (A B : ClosedUnitFamily) :
    ClosedUnitHausdorffDistance A B = hausdorffDist (A.val : Set ℝ) (B.val : Set ℝ) :=
  p832_l16_eq A.val.nonempty B.val.nonempty A.property B.property

theorem exercise_13_3_9_a (A B : ClosedUnitFamily) :
    IsGreatest ((fun x => infDist x B.val) '' (A.val : Set ℝ) ∪
      (fun y => infDist y A.val) '' (B.val : Set ℝ)) (ClosedUnitHausdorffDistance A B) := by
  rw [coverEq]
  have ha (x) (hx : x ∈ A.val) : infDist x B.val ≤ hausdorffDist (A.val : Set ℝ) (B.val : Set ℝ) :=
    infDist_le_hausdorffDist_of_mem hx
      (finiteHausdorff A.val.nonempty B.val.nonempty A.property B.property)
  have hb (y) (hy : y ∈ B.val) : infDist y A.val ≤ hausdorffDist (A.val : Set ℝ) (B.val : Set ℝ) := by
    rw [hausdorffDist_comm]
    exact infDist_le_hausdorffDist_of_mem hy
      (finiteHausdorff B.val.nonempty A.val.nonempty B.property A.property)
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, mx⟩ := A.val.isCompact.exists_isMaxOn A.val.nonempty
      (continuous_infDist_pt B.val).continuousOn
    obtain ⟨y, hy, my⟩ := B.val.isCompact.exists_isMaxOn B.val.nonempty
      (continuous_infDist_pt A.val).continuousOn
    rcases le_total (infDist x B.val) (infDist y A.val) with h | h
    · exact Or.inr ⟨y, hy, le_antisymm (hb y hy)
        (hausdorffDist_le_of_infDist infDist_nonneg
          (fun _ hu => (mx hu).trans h) (fun _ hv => my hv))⟩
    · exact Or.inl ⟨x, hx, le_antisymm (ha x hx)
        (hausdorffDist_le_of_infDist infDist_nonneg
          (fun _ hu => mx hu) (fun _ hv => (my hv).trans h))⟩
  · rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ha x hx
    · exact hb y hy

abbrev HausdorffDistanceIsTheGreatestPointToSetDistance := exercise_13_3_9_a

theorem p832_l12 (A B : ClosedUnitFamily) (δ : ℝ) :
    ClosedUnitHausdorffDistance A B < δ ↔
      (∀ x ∈ (A.val : Set ℝ), ∃ y ∈ (B.val : Set ℝ), |x - y| < δ) ∧
      (∀ y ∈ (B.val : Set ℝ), ∃ x ∈ (A.val : Set ℝ), |y - x| < δ) := by
  simp only [← Real.dist_eq, ← infDist_lt_iff A.val.nonempty, ← infDist_lt_iff B.val.nonempty]
  have hm := exercise_13_3_9_a A B
  constructor
  · intro h
    exact ⟨fun x hx => lt_of_le_of_lt (hm.2 (Or.inl ⟨x, hx, rfl⟩)) h,
      fun y hy => lt_of_le_of_lt (hm.2 (Or.inr ⟨y, hy, rfl⟩)) h⟩
  · rintro ⟨ha, hb⟩
    rcases hm.1 with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
    · exact he ▸ ha x hx
    · exact he ▸ hb y hy

abbrev StrictHausdorffBoundIffMutualStrictApproximation := p832_l12

theorem exercise_13_3_9_b : MetricLaws ClosedUnitHausdorffDistance := by
  have he : ClosedUnitHausdorffDistance = (dist : ClosedUnitFamily → ClosedUnitFamily → ℝ) :=
    funext fun A => funext fun B => coverEq A B
  rw [he]
  exact p819_l09

abbrev HausdorffMetricOnClosedUnitSubsets := exercise_13_3_9_b

private def reciprocals : Set ℝ := insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1))

private theorem reciprocalsSubset : reciprocals ⊆ Icc (0 : ℝ) 1 := by
  rintro x (rfl | ⟨n, rfl⟩)
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨by positivity, div_le_self zero_le_one (by simp)⟩

private def reciprocalMember : ClosedUnitFamily :=
  closedMember reciprocals (insert_nonempty _ _)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range reciprocalsSubset

private theorem halfInReciprocals : (1 / 2 : ℝ) ∈ reciprocals :=
  Or.inr ⟨1, by norm_num⟩

private theorem zeroInReciprocals : (0 : ℝ) ∈ reciprocals := Or.inl rfl

private theorem midDistance (A : ClosedUnitFamily) (ha : (0 : ℝ) ∈ A.val) :
    ClosedUnitHausdorffDistance A (unitPoint (1 / 2) (by norm_num)) = 1 / 2 := by
  rw [coverEq]
  change hausdorffDist (A.val : Set ℝ) ({1 / 2} : Set ℝ) = 1 / 2
  refine le_antisymm (hausdorffDist_le_of_mem_dist (by norm_num) ?_ ?_) ?_
  · intro x hx
    refine ⟨1 / 2, rfl, ?_⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(A.property hx).1, (A.property hx).2]
  · intro y hy
    change y = 1 / 2 at hy
    subst y
    exact ⟨0, ha, by norm_num [Real.dist_eq]⟩
  · have h := infDist_le_hausdorffDist_of_mem ha (finiteHausdorff A.val.nonempty
      (singleton_nonempty (1 / 2 : ℝ)) A.property (singleton_subset_iff.mpr (by norm_num)))
    simpa only [infDist_singleton, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using h

private theorem reciprocalDistance :
    ClosedUnitHausdorffDistance reciprocalMember wholeUnit = 1 / 4 := by
  rw [coverEq]
  change hausdorffDist reciprocals (Icc (0 : ℝ) 1) = 1 / 4
  refine le_antisymm (hausdorffDist_le_of_mem_dist (by norm_num) ?_ ?_) ?_
  · exact fun x hx => ⟨x, reciprocalsSubset hx, by simp⟩
  · intro x hx
    rcases le_total x (1 / 4) with h | h
    · refine ⟨0, zeroInReciprocals, ?_⟩
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    rcases le_total x (3 / 4) with k | k
    · refine ⟨1 / 2, halfInReciprocals, ?_⟩
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    · refine ⟨1, Or.inr ⟨0, by norm_num⟩, ?_⟩
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hx.2]
  · rw [hausdorffDist_comm]
    have h : 1 / 4 ≤ infDist (3 / 4) reciprocals := by
      refine (le_infDist ⟨0, zeroInReciprocals⟩).mpr ?_
      rintro y (rfl | ⟨n, rfl⟩)
      · norm_num [Real.dist_eq]
      cases n with
      | zero => norm_num [Real.dist_eq]
      | succ k =>
        have h : (1 : ℝ) / ((k.succ : ℝ) + 1) ≤ 1 / 2 := by
          refine one_div_le_one_div_of_le (by norm_num) ?_
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) k]
        rw [Real.dist_eq]
        refine le_trans ?_ (le_abs_self _)
        linarith
    exact h.trans (infDist_le_hausdorffDist_of_mem (by norm_num : (3 / 4 : ℝ) ∈ Icc 0 1)
      (finiteHausdorff (nonempty_Icc.mpr zero_le_one) ⟨0, zeroInReciprocals⟩
        (Subset.rfl) reciprocalsSubset))

theorem exercise_13_3_9_c :
    ∃ A B C : ClosedUnitFamily,
      (A.val : Set ℝ) = insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1)) ∧
      (B.val : Set ℝ) = Icc 0 1 ∧ (C.val : Set ℝ) = {1 / 2} ∧
      ClosedUnitHausdorffDistance A B = 1 / 4 ∧
      ClosedUnitHausdorffDistance B C = 1 / 2 ∧
      ClosedUnitHausdorffDistance A C = 1 / 2 :=
  ⟨reciprocalMember, wholeUnit, unitPoint (1 / 2) (by norm_num), rfl, rfl, rfl,
    reciprocalDistance, midDistance wholeUnit ⟨le_rfl, zero_le_one⟩,
    midDistance reciprocalMember zeroInReciprocals⟩

abbrev ThreeHausdorffDistancesForReciprocalsIntervalAndMidpoint := exercise_13_3_9_c

abbrev p832_l23 := {S : Set ℝ // S.Nonempty ∧ S ⊆ Icc 0 1}
abbrev NonemptyUnitFamily := p832_l23

def p832_l24 (A B : NonemptyUnitFamily) := MutualCoverDistance A.val B.val
abbrev ArbitraryUnitHausdorffDistance := p832_l24

private theorem arbitraryEq (A B : NonemptyUnitFamily) :
    ArbitraryUnitHausdorffDistance A B = hausdorffDist (A.val : Set ℝ) (B.val : Set ℝ) :=
  p832_l16_eq A.property.1 B.property.1 A.property.2 B.property.2

theorem exercise_13_3_9_d_rationals :
    ∃ A B : NonemptyUnitFamily, A.val = Icc 0 1 ∩ range Rat.cast ∧ B.val = Icc 0 1 ∧
      A ≠ B ∧ ArbitraryUnitHausdorffDistance A B = 0 := by
  let A : NonemptyUnitFamily :=
    ⟨Icc 0 1 ∩ range Rat.cast, ⟨0, ⟨le_rfl, zero_le_one⟩, 0, Rat.cast_zero⟩, inter_subset_left⟩
  let B : NonemptyUnitFamily := ⟨Icc 0 1, nonempty_Icc.mpr zero_le_one, Subset.rfl⟩
  refine ⟨A, B, rfl, rfl, ?_, ?_⟩
  · intro he
    obtain ⟨x, hx, h₀, h₁⟩ := exists_irrational_btwn (zero_lt_one : (0 : ℝ) < 1)
    have hxB : x ∈ B.val := ⟨h₀.le, h₁.le⟩
    have hxA : x ∈ A.val := he.symm ▸ hxB
    exact hx hxA.2
  · rw [arbitraryEq, hausdorffDist_zero_iff_closure_eq_closure
      (finiteHausdorff A.property.1 B.property.1 A.property.2 B.property.2)]
    exact closure_ordConnected_inter_rat ordConnected_Icc
      ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩

abbrev RationalUnitPointsHaveZeroDistanceFromTheWholeInterval := exercise_13_3_9_d_rationals

theorem exercise_13_3_9_d :
    (∀ A B, 0 ≤ ArbitraryUnitHausdorffDistance A B) ∧
    (∀ A, ArbitraryUnitHausdorffDistance A A = 0) ∧
    (∀ A B, ArbitraryUnitHausdorffDistance A B = ArbitraryUnitHausdorffDistance B A) ∧
    (∀ A B C, ArbitraryUnitHausdorffDistance A B ≤
      ArbitraryUnitHausdorffDistance A C + ArbitraryUnitHausdorffDistance C B) ∧
    (∀ A B, ArbitraryUnitHausdorffDistance A B = 0 ↔ closure A.val = closure B.val) ∧
    ¬ MetricLaws ArbitraryUnitHausdorffDistance := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B
    rw [arbitraryEq]
    exact hausdorffDist_nonneg
  · intro A
    rw [arbitraryEq, hausdorffDist_self_zero]
  · intro A B
    rw [arbitraryEq, arbitraryEq, hausdorffDist_comm]
  · intro A B C
    simp only [arbitraryEq]
    exact hausdorffDist_triangle
      (finiteHausdorff A.property.1 C.property.1 A.property.2 C.property.2)
  · intro A B
    rw [arbitraryEq]
    exact hausdorffDist_zero_iff_closure_eq_closure
      (finiteHausdorff A.property.1 B.property.1 A.property.2 B.property.2)
  · obtain ⟨A, B, _, _, hne, hz⟩ := exercise_13_3_9_d_rationals
    exact fun h => hne ((h.2.1 A B).mp hz)

abbrev HausdorffDistanceOnAllSubsetsFailsOnlySeparation := exercise_13_3_9_d

end Bruckner.ElementaryRealAnalysis.Chapter13
