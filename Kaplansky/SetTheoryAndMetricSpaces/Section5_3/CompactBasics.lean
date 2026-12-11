import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_3
open Set Filter TopologicalSpace
open scoped Topology
universe u v

abbrev compact (α : Type u) [TopologicalSpace α] := CompactSpace α
abbrev Compact := @compact
abbrev totallyBounded (α : Type u) [UniformSpace α] := TotallyBounded (univ : Set α)
abbrev TotallyBoundedSpace := @totallyBounded
abbrev upperSemicontinuous {α : Type u} [TopologicalSpace α] (f : α → ℝ) := UpperSemicontinuous f
abbrev UpperSemicontinuousFunction := @upperSemicontinuous

def lebesgueNumber {α : Type u} [MetricSpace α] {ι : Type v} (U : ι → Set α) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ A : Set α, Metric.ediam A < ENNReal.ofReal ε → ∃ i, A ⊆ U i
abbrev LebesgueNumber := @lebesgueNumber

theorem compactSequenceCriterion (α : Type u) [MetricSpace α] :
    CompactSpace α ↔ ∀ s : ℕ → α, ∃ x, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (s ∘ φ) atTop (nhds x) := by
  rw [compactSpace_iff_seqCompactSpace, seqCompactSpace_iff]
  simp only [IsSeqCompact, mem_univ, forall_const, true_and]
abbrev CompactSequenceCriterion := compactSequenceCriterion

theorem theorem_63 {α : Type u} [MetricSpace α] (s : ℕ → α)
    (_hs : Function.Injective s) {x : α} (hx : x ∈ closure (range s)) (hn : x ∉ range s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (s ∘ φ) atTop (nhds x) := by
  apply MapClusterPt.tendsto_subseq
  apply mapClusterPt_atTop_iff_forall_mem_closure.mpr
  intro n
  have he : range s = (s '' Iio n) ∪ (s '' Ici n) := by
    ext y
    simp only [mem_range, mem_union, mem_image, mem_Iio, mem_Ici]
    constructor
    · rintro ⟨k, rfl⟩
      rcases lt_or_ge k n with hk | hk
      · exact Or.inl ⟨k, hk, rfl⟩
      · exact Or.inr ⟨k, hk, rfl⟩
    · rintro (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) <;> exact ⟨k, rfl⟩
  rw [he, closure_union, (finite_Iio n).image s |>.isClosed.closure_eq] at hx
  exact hx.resolve_left (fun h => hn (image_subset_range _ _ h))
abbrev ClosurePointOutsideRangeIsSubsequenceLimit := @theorem_63

theorem theorem_64 (α : Type u) [MetricSpace α] :
    (∀ s : ℕ → α, ∃ x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (s ∘ φ) atTop (nhds x)) ↔
      ∀ A : Set α, A.Infinite → ∃ x, AccPt x (𝓟 A) := by
  rw [← compactSequenceCriterion, ← isCompact_univ_iff, isCompact_iff_isSeqCompact,
    ← isCountablyCompact_iff_isSeqCompact, isCountablyCompact_iff_infinite_subset_has_accPt]
  simp only [subset_univ, mem_univ, true_and, forall_const]
abbrev SequentialCompactnessIffLimitPointCompactness := theorem_64

theorem theorem_65 (a b : ℝ) : IsCompact (Icc a b) := isCompact_Icc
abbrev ClosedRealIntervalsAreCompact := theorem_65

theorem theorem_66 {α : Type u} [MetricSpace α] [CompactSpace α] (A : Set α)
    (hA : IsClosed A) : IsCompact A := hA.isCompact
abbrev ClosedSubsetOfCompactSpaceIsCompact := @theorem_66

theorem theorem_67 (α : Type u) [MetricSpace α] [CompactSpace α] : CompleteSpace α := inferInstance
abbrev CompactMetricSpaceIsComplete := theorem_67

theorem theorem_68 (α : Type u) [MetricSpace α] [CompactSpace α] :
    Metric.ediam (univ : Set α) < ⊤ ∧
      (Nonempty α → ∃ x y : α, edist x y = Metric.ediam (univ : Set α)) := by
  refine ⟨lt_top_iff_ne_top.mpr isCompact_univ.isBounded.ediam_ne_top, ?_⟩
  intro hn
  letI := hn
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set (α × α)).Nonempty)
    (continuous_fst.edist continuous_snd).continuousOn
  refine ⟨p.1, p.2, le_antisymm (Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _)) ?_⟩
  apply Metric.ediam_le
  intro x _ y _
  exact hp (mem_univ (x, y))
abbrev CompactSpaceHasFiniteAttainedDiameter := theorem_68

theorem theorem_69 {α : Type u} [MetricSpace α] [CompactSpace α] (f : α → ℝ)
    (hf : Continuous f) : Bornology.IsBounded (range f) ∧
      (Nonempty α → ∃ a b : α, (∀ x, f a ≤ f x) ∧ (∀ x, f x ≤ f b)) := by
  refine ⟨isCompact_range hf |>.isBounded, ?_⟩
  intro hn
  letI := hn
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  exact ⟨a, b, fun x => ha (mem_univ x), fun x => hb (mem_univ x)⟩
abbrev ContinuousRealFunctionAttainsBoundsOnCompactSpace := @theorem_69

theorem theorem_70 (α : Type u) [MetricSpace α] [CompactSpace α] : SeparableSpace α := inferInstance
abbrev CompactMetricSpaceIsSeparable := theorem_70

theorem theorem_71 (α : Type u) [MetricSpace α] :
    CompactSpace α ↔ ∀ F : ℕ → Set α, (∀ n, IsClosed (F n)) →
      (∀ n, (F n).Nonempty) → Antitone F → (⋂ n, F n).Nonempty := by
  constructor
  · intro hc F hF hn ha
    letI := hc
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      (fun n => ha (Nat.le_succ n)) hn (hF 0).isCompact hF
  · intro h
    apply (compactSequenceCriterion α).mpr
    intro s
    let F : ℕ → Set α := fun n => closure (s '' Ici n)
    obtain ⟨x, hx⟩ := h F (fun _ => isClosed_closure)
      (fun n => ⟨s n, subset_closure ⟨n, mem_Ici.mpr le_rfl, rfl⟩⟩)
      (fun m n hmn => closure_mono (image_mono (Ici_subset_Ici.mpr hmn)))
    exact ⟨x, (mapClusterPt_atTop_iff_forall_mem_closure.mpr (mem_iInter.mp hx)).tendsto_subseq⟩
abbrev CompactnessIffNestedClosedIntersectionProperty := theorem_71

theorem theorem_72 (α : Type u) [MetricSpace α] :
    (CompactSpace α ↔ ∀ (ι : Type u) (U : ι → Set α), (∀ i, IsOpen (U i)) →
      (⋃ i, U i) = univ → ∃ J : Finset ι, (⋃ i ∈ J, U i) = univ) ∧
    (CompactSpace α ↔ ∀ (ι : Type u) (F : ι → Set α), (∀ i, IsClosed (F i)) →
      (∀ J : Finset ι, (⋂ i ∈ J, F i).Nonempty) → (⋂ i, F i).Nonempty) := by
  constructor
  · rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
    simp only [univ_subset_iff]
  · rw [← isCompact_univ_iff, isCompact_iff_finite_subfamily_closed]
    simp only [univ_inter]
    constructor
    · intro h ι F hF hn
      by_contra he
      obtain ⟨J, hJ⟩ := h F hF (not_nonempty_iff_eq_empty.mp he)
      exact (hn J).ne_empty hJ
    · intro h ι F hF he
      by_contra hn
      have hne : ∀ J : Finset ι, (⋂ i ∈ J, F i).Nonempty := by
        intro J
        exact nonempty_iff_ne_empty.mpr (fun hJ => hn ⟨J, hJ⟩)
      exact (h ι F hF hne).ne_empty he
abbrev CompactnessOpenCoverAndFiniteIntersectionEquivalence := theorem_72

theorem theorem_73 {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]
    [CompactSpace α] (f : α → β) (hf : Continuous f) : UniformContinuous f :=
  CompactSpace.uniformContinuous_of_continuous hf
abbrev ContinuousMapOnCompactSpaceIsUniformlyContinuous := @theorem_73

end Kaplansky.SetTheoryAndMetricSpaces.Section5_3
