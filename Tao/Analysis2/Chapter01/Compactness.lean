import Tao.Analysis2.Chapter01.CompleteSpaces
import Tao.Analysis2.Chapter01.RealBoundedness
import Mathlib.Topology.Order.LiminfLimsup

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
  rw [compactSubsetCriterion, closedBridge, RealBoundedAgreement]
  simp_rw [convergenceBridge]
  constructor
  · intro selectLimit
    constructor
    · apply IsSeqClosed.isClosed
      intro u x inSet converges
      obtain ⟨y, member, φ, increasing, selected⟩ := selectLimit u inSet
      have sameLimit : y = x := tendsto_nhds_unique selected
        (converges.comp increasing.tendsto_atTop)
      exact sameLimit ▸ member
    · by_contra unbounded
      have escape (n : ℕ) : ∃ y ∈ Y, (n : ℝ) < |y| := by
        by_contra! allSmall
        apply unbounded
        refine ⟨n + 1, by positivity, fun y member => abs_le.mp ?_⟩
        exact (allSmall y member).trans (lt_add_one _).le
      choose u inSet far using escape
      obtain ⟨x, _, φ, increasing, selected⟩ := selectLimit u inSet
      obtain ⟨N, close⟩ := Metric.tendsto_atTop.mp selected 1 zero_lt_one
      obtain ⟨M, large⟩ := exists_nat_gt (|x| + 1)
      let n := max N M
      have near : |u (φ n) - x| < 1 := close n (le_max_left _ _)
      have indexBound : (M : ℝ) ≤ φ n := by
        exact_mod_cast (le_max_right N M).trans (increasing.id_le n)
      have upper : |u (φ n)| ≤ |u (φ n) - x| + |x| := by
        simpa using abs_add_le (u (φ n) - x) x
      linarith [far (φ n)]
  · rintro ⟨closed, M, _, contains⟩ u inSet
    have lower : IsBoundedUnder (· ≥ ·) atTop u :=
      ⟨-M, eventually_map.mpr <| Eventually.of_forall fun n => (contains (inSet n)).1⟩
    have upper : IsBoundedUnder (· ≤ ·) atTop u :=
      ⟨M, eventually_map.mpr <| Eventually.of_forall fun n => (contains (inSet n)).2⟩
    obtain ⟨φ, increasing, converges⟩ :=
      (MapClusterPt.limsup lower.isCoboundedUnder_le upper).tendsto_subseq
    exact ⟨_, closed.mem_of_tendsto converges
      (Eventually.of_forall fun n => inSet (φ n)), φ, increasing, converges⟩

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
