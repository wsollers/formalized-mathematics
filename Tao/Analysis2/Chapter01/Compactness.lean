import Tao.Analysis2.Chapter01.CompleteSpaces
import Tao.Analysis1.Chapter09.Compactness
import Mathlib.Topology.MetricSpace.Bounded

/-! §1.5. Sequential compactness, completeness and boundedness (PDF 33–34). -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Filter Set Topology

variable {X : Type*} {d : X → X → ℝ}

def definition_1_5_1 (d : X → X → ℝ) :=
  ∀ u : ℕ → X, ∃ v x, Subsequence v u ∧ ConvergesIn d 0 v x

abbrev CompactIn := @definition_1_5_1

def definition_1_5_1_set (d : X → X → ℝ) (Y : Set X) :=
  CompactIn (fun x y : Y => d x y)

abbrev CompactSubset := @definition_1_5_1_set

theorem remark_1_5_2 {d' : X → X → ℝ} (Y : Set X)
    (h : ∀ x ∈ Y, ∀ y ∈ Y, d x y = d' x y) :
    (CompactSubset d Y ↔ CompactSubset d' Y) ∧
    (CompleteIn (fun x y : Y => d x y) ↔ CompleteIn (fun x y : Y => d' x y)) := by
  have he : (fun x y : Y => d x y) = (fun x y : Y => d' x y) :=
    funext fun x => funext fun y => h _ x.property _ y.property
  unfold CompactSubset definition_1_5_1_set
  rw [he]
  simp

abbrev IntrinsicCompactness := @remark_1_5_2

theorem compactSubsetCriterion (d : X → X → ℝ) (Y : Set X) :
    CompactSubset d Y ↔ ∀ u : ℕ → X, (∀ n, u n ∈ Y) →
      ∃ x ∈ Y, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergesIn d 0 (u ∘ φ) x := by
  constructor
  · intro h u hu
    obtain ⟨v, x, ⟨φ, hφ, hv⟩, hx⟩ := h (fun n => ⟨u n, hu n⟩)
    have he : (fun n => (v n).val) = u ∘ φ := funext fun n => congrArg Subtype.val (hv n)
    exact ⟨x.val, x.property, φ, hφ, by rw [← he]; exact hx⟩
  · intro h u
    obtain ⟨x, hx, φ, hφ, hv⟩ := h (fun n => (u n).val) (fun n => (u n).property)
    exact ⟨u ∘ φ, ⟨x, hx⟩, ⟨φ, hφ, fun _ => rfl⟩, hv⟩

theorem compactBridge [MetricSpace X] (Y : Set X) : CompactSubset dist Y ↔ IsCompact Y := by
  rw [compactSubsetCriterion, isCompact_iff_isSeqCompact]
  simp_rw [convergenceBridge]
  exact ⟨fun h _ => h _, fun h _ hu => h hu⟩

def definition_1_5_3 (d : X → X → ℝ) (Y : Set X) :=
  ∀ x : X, ∃ r : ℝ, 0 < r ∧ Y ⊆ OpenBall d x r

abbrev BoundedIn := @definition_1_5_3

theorem boundedBridge [MetricSpace X] (Y : Set X) : BoundedIn dist Y ↔ Bornology.IsBounded Y := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty X with hX | hX
    · rw [Set.eq_empty_of_isEmpty Y]
      exact Bornology.isBounded_empty
    obtain ⟨x⟩ := hX
    obtain ⟨r, _, hr⟩ := h x
    exact (Metric.isBounded_iff_subset_ball x).mpr ⟨r, hr⟩
  · exact fun h x => h.subset_ball_lt 0 x

theorem remark_1_5_4 (Y : Set ℝ) :
    BoundedIn RealDistance Y ↔ Tao.Analysis1.Chapter09.Confined Y :=
  (boundedBridge Y).trans (Tao.Analysis1.Chapter09.ConfinedBridge Y).symm

abbrev RealBoundedAgreement := remark_1_5_4
abbrev exercise_1_5_1 := remark_1_5_4
abbrev VerifyRealBoundedAgreement := exercise_1_5_1

theorem proposition_1_5_5 (hd : MetricLaws d) (h : CompactIn d) :
    CompleteIn d ∧ BoundedIn d univ := by
  constructor
  · intro u hu
    by_contra hne
    obtain ⟨v, x, hv, hx⟩ := h u
    exact hne ⟨x, lemma_1_4_9 hd hu hv hx⟩
  · intro x
    by_contra hne
    have hex : ∀ n : ℕ, ∃ y, (n : ℝ) + 1 ≤ d y x := by
      intro n
      by_contra! hlt
      exact hne ⟨n + 1, by positivity, fun y _ => hlt y⟩
    choose u hu using hex
    obtain ⟨v, y, ⟨φ, hφ, hv⟩, hy⟩ := h u
    obtain ⟨N, _, hN⟩ := hy 1 zero_lt_one
    obtain ⟨M, hM⟩ := exists_nat_gt (d y x)
    let n := max N M
    have hm : (M : ℝ) ≤ φ n := by exact_mod_cast (le_max_right N M).trans (hφ.id_le n)
    have hi := hN n (le_max_left _ _)
    rw [hv] at hi
    linarith [hu (φ n), hd.triangle (u (φ n)) y x]

abbrev CompactCompleteBounded := @proposition_1_5_5
abbrev exercise_1_5_2 := @proposition_1_5_5
abbrev VerifyCompactCompleteBounded := @exercise_1_5_2

theorem p033_l17 (hd : MetricLaws d) (Y : Set X) :
    BoundedIn d Y ↔ BoundedIn (fun x y : Y => d x y) univ := by
  constructor
  · intro h x
    obtain ⟨r, hr, hb⟩ := h x.val
    exact ⟨r, hr, fun y _ => hb y.property⟩
  · intro hb x
    rcases Y.eq_empty_or_nonempty with he | ⟨y, hy⟩
    · exact ⟨1, zero_lt_one, he ▸ empty_subset _⟩
    obtain ⟨r, hr, hball⟩ := hb ⟨y, hy⟩
    refine ⟨r + d y x, add_pos_of_pos_of_nonneg hr (hd.nonneg ..), fun z hz => ?_⟩
    have hzy : d z y < r := hball (mem_univ (⟨z, hz⟩ : Y))
    exact (hd.triangle z y x).trans_lt (add_lt_add_left hzy _)

abbrev IntrinsicBoundedness := @p033_l17

theorem corollary_1_5_6 (hd : MetricLaws d) (Y : Set X) (h : CompactSubset d Y) :
    ClosedIn d Y ∧ BoundedIn d Y := by
  obtain ⟨hc, hb⟩ := proposition_1_5_5 (example_1_1_5 hd Y) h
  exact ⟨proposition_1_4_12_a hd Y hc, (p033_l17 hd Y).mpr hb⟩

abbrev CompactSubsetClosedBounded := @corollary_1_5_6

theorem p033_l19 (Y : Set ℝ) :
    CompactSubset RealDistance Y ↔ ClosedIn RealDistance Y ∧ BoundedIn RealDistance Y := by
  change CompactSubset dist Y ↔ ClosedIn dist Y ∧ BoundedIn RealDistance Y
  rw [compactSubsetCriterion, closedBridge, remark_1_5_4, Tao.Analysis1.Chapter09.theorem_9_1_24]
  simp_rw [convergenceBridge]

abbrev RealHeineBorel := p033_l19

theorem exercise_1_5_9 (d : X → X → ℝ) :
    CompactIn d ↔ ∀ u : ℕ → X, ∃ x, LimitPoint d u x := by
  constructor
  · intro h u
    obtain ⟨v, x, hv, hx⟩ := h u
    exact ⟨x, proposition_1_4_5.mpr ⟨v, hv, hx⟩⟩
  · intro h u
    obtain ⟨x, hx⟩ := h u
    obtain ⟨v, hv, h⟩ := proposition_1_4_5.mp hx
    exact ⟨v, x, hv, h⟩

abbrev EverySequenceHasLimitPoint := @exercise_1_5_9

end
end Tao.Analysis2.Chapter01
