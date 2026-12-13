import Bruckner.ElementaryRealAnalysis.Chapter04.CantorGaps
import Bruckner.ElementaryRealAnalysis.Chapter04.TopologyCantor
import Bruckner.ElementaryRealAnalysis.Chapter06.CantorArithmetic
import Mathlib.Tactic.FieldSimp

/-! ## §6.5.3 — The Cantor function: constructing the steps (PDF 391–392)

Use the finite left/right addresses of Exercise 4.3.23. A word of length `n`
labels one of the `2^n` gaps deleted at the book's stage `n + 1`. A branch
scales horizontal coordinates by a third but heights by a half.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Chapter04

noncomputable section

def p391_l31 : List Bool → ℝ
  | [] => 1 / 2
  | b :: w => ((if b then 1 else 0) + p391_l31 w) / 2

abbrev CantorStepHeight := p391_l31

private lemma heightBounds (w : List Bool) : 0 < p391_l31 w ∧ p391_l31 w < 1 := by
  induction w with
  | nil => norm_num [p391_l31]
  | cons b w ih =>
    obtain ⟨hl, hr⟩ := ih
    cases b <;> constructor <;> norm_num [p391_l31] <;> linarith

/-- Comparing the first unequal branches also compares gaps from different stages.
At a word that ends first, compare its middle third to the other word's next branch. -/
private lemma orderedHeights (u v : List Bool) (hne : u ≠ v)
    (h : cantorGapPoint u (1 / 3) < cantorGapPoint v (2 / 3)) :
    p391_l31 u < p391_l31 v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact (hne rfl).elim
    | cons b v =>
      have hr := (cantorGapBounds v).2.2
      have hl := (heightBounds v).1
      cases b <;> norm_num [cantorGapPoint, p391_l31] at h ⊢ <;> linarith
  | cons b u ih =>
    have hl := (cantorGapBounds u).1
    have hu := (heightBounds u).2
    cases v with
    | nil =>
      cases b <;> norm_num [cantorGapPoint, p391_l31] at h ⊢ <;> linarith
    | cons c v =>
      by_cases e : b = c
      · subst c
        rw [cantorGapPoint, cantorGapPoint] at h
        have h' := ih v (fun he => hne (congrArg (List.cons b) he)) (by linarith)
        rw [p391_l31, p391_l31]
        linarith
      · have hr := (cantorGapBounds v).2.2
        have hv := (heightBounds v).1
        cases b <;> cases c <;> first | exact (e rfl).elim | (norm_num [cantorGapPoint, p391_l31] at h ⊢ <;> linarith)

theorem p391_l32 (w : List Bool) :
    (CantorGapInterval w).Nonempty ∧ CantorGapInterval w ⊆ CantorGapOpenSet := by
  have hm : CantorGapInterval w ∈ connectedComponentIn CantorGapOpenSet '' CantorGapOpenSet := by
    rw [exercise_4_3_23_a.2]
    exact mem_range_self w
  obtain ⟨x, hx, he⟩ := hm
  rw [← he]
  exact ⟨⟨x, mem_connectedComponentIn hx⟩, connectedComponentIn_subset _ _⟩

abbrev CantorStepBasesAreNonemptyGaps := p391_l32

theorem p392_l04_gaps :
    CantorGapOpenSet = Icc 0 1 \ cantorSet ∧
    ∀ x : ℝ, x ∈ CantorGapOpenSet ↔ ∃! w, x ∈ CantorGapInterval w := by
  have hG : CantorGapOpenSet = MiddleThirdLosses := (p257_l15 0).2.2.1
  constructor
  · ext x
    constructor
    · exact fun hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩
    · rintro ⟨hx, hn⟩
      by_contra h
      apply hn
      rw [exercise_4_4_9.2, ← hG]
      exact ⟨hx, h⟩
  · intro x
    constructor
    · intro hx
      have hm : connectedComponentIn CantorGapOpenSet x ∈
          connectedComponentIn CantorGapOpenSet '' CantorGapOpenSet := ⟨x, hx, rfl⟩
      rw [exercise_4_3_23_a.2] at hm
      obtain ⟨w, hw⟩ := hm
      have hxw : x ∈ CantorGapInterval w := by
        rw [hw]
        exact mem_connectedComponentIn hx
      refine ⟨w, hxw, ?_⟩
      intro v hxv
      by_contra hne
      exact (orderedHeights v w hne (hxv.1.trans hxw.2)).not_ge
        (orderedHeights w v (Ne.symm hne) (hxw.1.trans hxv.2)).le
    · rintro ⟨w, hx, _⟩
      exact (p391_l32 w).2 hx

abbrev CantorComplementHasUniqueGapAddresses := p392_l04_gaps

private def lowerHeights (x : ℝ) : Set ℝ :=
  {y | ∃ w, (∃ t ∈ CantorGapInterval w, t < x) ∧ p391_l31 w = y}

/-- Take the supremum of the assigned heights strictly to the left, with
the stated separate convention at zero. Only the unit interval is used. -/
def p392_l04 (x : ℝ) : ℝ := if 0 < x then sSup (lowerHeights x) else 0

abbrev CantorFunction := p392_l04

private lemma boundedHeights (x : ℝ) : BddAbove (lowerHeights x) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨w, _, rfl⟩
  exact (heightBounds w).2.le

private lemma lowerNonempty {x : ℝ} (hx : 0 < x) (h₁ : x ≤ 1) :
    (lowerHeights x).Nonempty := by
  by_cases hk : x ∈ cantorSet
  · obtain ⟨a, b, ha, hab, hb, hgap⟩ := exercise_4_4_9_e 0 x zero_mem_cantorSet hk hx
    obtain ⟨t, hat, htb⟩ := exists_between hab
    have ht : t ∈ CantorGapOpenSet :=
      ⟨⟨ha.trans hat, (htb.trans hb).trans_le h₁⟩, disjoint_left.mp hgap ⟨hat, htb⟩⟩
    obtain ⟨w, hw, _⟩ := (p392_l04_gaps.2 t).mp ht
    exact ⟨_, w, ⟨t, hw, htb.trans hb⟩, rfl⟩
  · have hg : x ∈ CantorGapOpenSet := by
      rw [p392_l04_gaps.1]
      exact ⟨⟨hx.le, h₁⟩, hk⟩
    obtain ⟨w, hw, _⟩ := (p392_l04_gaps.2 x).mp hg
    obtain ⟨t, ht, htx⟩ := exists_between hw.1
    exact ⟨_, w, ⟨t, ⟨ht, htx.trans hw.2⟩, htx⟩, rfl⟩

/-- The extension agrees with the original assignment, even though the
supremum defining it does not look at the point itself. -/
theorem p391_l33 (w : List Bool) :
    EqOn CantorFunction (fun _ => CantorStepHeight w) (CantorGapInterval w) := by
  intro x hx
  have hxG := (p391_l32 w).2 hx
  obtain ⟨t, ht, htx⟩ := exists_between hx.1
  have hm : p391_l31 w ∈ lowerHeights x :=
    ⟨w, ⟨t, ⟨ht, htx.trans hx.2⟩, htx⟩, rfl⟩
  change p392_l04 x = p391_l31 w
  rw [p392_l04, if_pos hxG.1.1]
  refine le_antisymm (csSup_le ⟨_, hm⟩ ?_) (le_csSup (boundedHeights x) hm)
  rintro _ ⟨v, ⟨s, hs, hsx⟩, rfl⟩
  rcases eq_or_ne v w with rfl | hne
  · exact le_rfl
  · exact (orderedHeights v w hne (hs.1.trans (hsx.trans hx.2))).le

abbrev CantorFunctionOnOpenGaps := p391_l33

theorem p392_l05 :
    CantorFunction 0 = 0 ∧ ∀ x ∈ Ioc (0 : ℝ) 1,
      let S := CantorFunction '' (CantorGapOpenSet ∩ Iio x)
      S.Nonempty ∧ BddAbove S ∧ IsLUB S (CantorFunction x) ∧ CantorFunction x = sSup S := by
  refine ⟨by simp [CantorFunction, p392_l04], ?_⟩
  intro x hx S
  have hS : S = lowerHeights x := by
    ext y
    constructor
    · rintro ⟨t, ⟨ht, htx⟩, rfl⟩
      obtain ⟨w, hw, _⟩ := (p392_l04_gaps.2 t).mp ht
      exact ⟨w, ⟨t, hw, htx⟩, (p391_l33 w hw).symm⟩
    · rintro ⟨w, ⟨t, ht, htx⟩, rfl⟩
      exact ⟨t, ⟨(p391_l32 w).2 ht, htx⟩, p391_l33 w ht⟩
  rw [hS, CantorFunction, p392_l04, if_pos hx.1]
  have hn := lowerNonempty hx.1 hx.2
  exact ⟨hn, boundedHeights x, isLUB_csSup hn (boundedHeights x), rfl⟩

abbrev CantorFunctionByLeftSupremum := p392_l05

theorem p392_l06 : MapsTo CantorFunction (Icc 0 1) (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, p392_l05.1]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨y, hy⟩ := lowerNonempty h hx.2
  rw [CantorFunction, p392_l04, if_pos h]
  refine ⟨le_trans ?_ (le_csSup (boundedHeights x) hy), csSup_le ⟨y, hy⟩ ?_⟩
  · obtain ⟨w, _, rfl⟩ := hy
    exact (heightBounds w).1.le
  · rintro _ ⟨w, _, rfl⟩
    exact (heightBounds w).2.le

abbrev CantorFunctionMapsUnitIntervalIntoItself := p392_l06

theorem exercise_6_5_11_b : MonotoneOn CantorFunction (Icc 0 1) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, p392_l05.1]
    exact (p392_l06 hy).1
  simp only [CantorFunction, p392_l04, if_pos h, if_pos (h.trans_le hxy)]
  refine csSup_le_csSup (boundedHeights y) (lowerNonempty h hx.2) ?_
  rintro _ ⟨w, ⟨t, ht, htx⟩, rfl⟩
  exact ⟨w, ⟨t, ht, htx.trans_le hxy⟩, rfl⟩

abbrev CantorFunctionIsNondecreasing := exercise_6_5_11_b

private def oddStep (n k : ℕ) : ℝ := (2 * (k : ℝ) + 1) / 2 ^ (n + 1)

private lemma halfSteps (n k : ℕ) :
    oddStep n k / 2 = oddStep (n + 1) k ∧
    (1 + oddStep n k) / 2 = oddStep (n + 1) (2 ^ n + k) := by
  unfold oddStep
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  simp only [pow_succ]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  constructor <;> field_simp <;> ring

private lemma heightGrid (n : ℕ) (y : ℝ) :
    (∃ w : List Bool, w.length = n ∧ p391_l31 w = y) ↔
    ∃ k : ℕ, k < 2 ^ n ∧ oddStep n k = y := by
  induction n generalizing y with
  | zero =>
    simp [Nat.lt_one_iff, p391_l31, oddStep]
  | succ n ih =>
    rw [pow_succ]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases w with _ | ⟨b, w⟩
      · simp at hw
      have hw' : w.length = n := Nat.succ.inj hw
      obtain ⟨k, hk, he⟩ := (ih (p391_l31 w)).mp ⟨w, hw', rfl⟩
      cases b
      · refine ⟨k, by omega, ?_⟩
        rw [← (halfSteps n k).1, he]
        simp [p391_l31]
      · refine ⟨2 ^ n + k, by omega, ?_⟩
        rw [← (halfSteps n k).2, he]
        simp [p391_l31]
    · rintro ⟨k, hk, rfl⟩
      by_cases hl : k < 2 ^ n
      · obtain ⟨w, hw, he⟩ := (ih _).mpr ⟨k, hl, rfl⟩
        refine ⟨false :: w, by simp [hw], ?_⟩
        simp [p391_l31, he, (halfSteps n k).1]
      · have hr : k - 2 ^ n < 2 ^ n := by omega
        obtain ⟨w, hw, he⟩ := (ih _).mpr ⟨k - 2 ^ n, hr, rfl⟩
        refine ⟨true :: w, by simp [hw], ?_⟩
        simp [p391_l31, he, (halfSteps n (k - 2 ^ n)).2, Nat.add_sub_of_le (le_of_not_gt hl)]

theorem p391_l34 (n : ℕ) :
    (CantorGapStage n).ncard = 2 ^ n ∧
    CantorFunction '' (⋃₀ CantorGapStage n) =
      {y | ∃ k : ℕ, k < 2 ^ n ∧ (2 * (k : ℝ) + 1) / 2 ^ (n + 1) = y} := by
  refine ⟨(p257_l15 n).2.2.2.1, ?_⟩
  ext y
  change _ ↔ ∃ k : ℕ, k < 2 ^ n ∧ oddStep n k = y
  rw [← heightGrid]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨J, ⟨v, rfl⟩, hv⟩ := mem_sUnion.mp hx
    exact ⟨v.val, v.property, (p391_l33 v.val hv).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, hx⟩ := (p391_l32 w).1
    exact ⟨x, mem_sUnion.mpr ⟨CantorGapInterval w, ⟨⟨w, hw⟩, rfl⟩, hx⟩, p391_l33 w hx⟩

abbrev CantorStageCountsAndOddDyadicValues := p391_l34

theorem p391_l40 (n : ℕ) {I J : Set ℝ} (hI : I ∈ CantorGapStage n)
    (hJ : J ∈ CantorGapStage n) (hne : I ≠ J) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J)
    (hxy : x < y) : CantorFunction x < CantorFunction y := by
  obtain ⟨u, rfl⟩ := hI
  obtain ⟨v, rfl⟩ := hJ
  rw [p391_l33 u.val hx, p391_l33 v.val hy]
  exact orderedHeights u.val v.val (fun he => hne (congrArg CantorGapInterval he))
    (hx.1.trans (hxy.trans hy.2))

abbrev CantorStepsIncreaseWithinEachStage := @p391_l40

end

end Bruckner.ElementaryRealAnalysis.Chapter06
