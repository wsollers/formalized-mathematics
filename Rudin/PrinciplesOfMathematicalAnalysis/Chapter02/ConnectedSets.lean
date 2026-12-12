import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.Compactness
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02

def definition_2_45_separated {X : Type*} [MetricSpace X] (A B : Set X) : Prop :=
  Disjoint A (definition_2_26 B) ∧ Disjoint (definition_2_26 A) B
abbrev SeparatedSubsets := @definition_2_45_separated

def definition_2_45 {X : Type*} [MetricSpace X] (E : Set X) : Prop :=
  ¬ ∃ A B : Set X, A.Nonempty ∧ B.Nonempty ∧ definition_2_45_separated A B ∧ E = A ∪ B
abbrev ConnectedByAbsenceOfSeparatedPartition := @definition_2_45

theorem helper_separated_iff {X : Type*} [MetricSpace X] (A B : Set X) :
    definition_2_45_separated A B ↔ Disjoint A (closure B) ∧ Disjoint (closure A) B := by
  simp only [definition_2_45_separated,helper_closure_iff]
abbrev SeparationAgreesWithAmbientClosures := @helper_separated_iff

theorem helper_connected_iff {X : Type*} [MetricSpace X] (E : Set X) :
    definition_2_45 E ↔ IsPreconnected E := by
  constructor
  · intro h
    rw [isPreconnected_iff_subset_of_disjoint_closed]
    intro U V hU hV hcover hdis
    by_contra! hn
    obtain ⟨x,hx,hxu⟩ := Set.not_subset.mp hn.1
    obtain ⟨y,hy,hyv⟩ := Set.not_subset.mp hn.2
    apply h
    refine ⟨E ∩ U,E ∩ V,⟨y,hy,(hcover hy).resolve_right hyv⟩,
      ⟨x,hx,(hcover hx).resolve_left hxu⟩,(helper_separated_iff _ _).mpr ⟨?_,?_⟩,?_⟩
    · rw [Set.disjoint_left]
      intro z hz hzv
      have hv : z ∈ V := closure_minimal Set.inter_subset_right hV hzv
      have hh : z ∈ E ∩ (U ∩ V) := ⟨hz.1,hz.2,hv⟩
      rw [hdis] at hh
      exact hh
    · rw [Set.disjoint_left]
      intro z hzu hz
      have hu : z ∈ U := closure_minimal Set.inter_subset_right hU hzu
      have hh : z ∈ E ∩ (U ∩ V) := ⟨hz.1,hu,hz.2⟩
      rw [hdis] at hh
      exact hh
    · ext z; constructor
      · intro hz; rcases hcover hz with hu | hv
        · exact Or.inl ⟨hz,hu⟩
        · exact Or.inr ⟨hz,hv⟩
      · rintro (hz | hz) <;> exact hz.1
  · intro h
    rintro ⟨A,B,⟨a,ha⟩,⟨b,hb⟩,hs,rfl⟩
    obtain ⟨hs1,hs2⟩ := (helper_separated_iff _ _).mp hs
    have hc : A ∪ B ⊆ closure A ∪ closure B := Set.union_subset_union subset_closure subset_closure
    have he : (A ∪ B) ∩ (closure A ∩ closure B) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz,hza,hzb⟩
      rcases hz with hz | hz
      · exact Set.disjoint_left.mp hs1 hz hzb
      · exact Set.disjoint_left.mp hs2 hza hz
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp h _ _ isClosed_closure isClosed_closure hc he with hA | hB
    · exact Set.disjoint_left.mp hs2 (hA (Or.inr hb)) hb
    · exact Set.disjoint_left.mp hs1 ha (hB (Or.inl ha))
abbrev SourceConnectednessAgreesWithPreconnectedness := @helper_connected_iff

theorem remark_2_46_disjoint {X : Type*} [MetricSpace X] (A B : Set X)
    (h : definition_2_45_separated A B) : Disjoint A B :=
  ((helper_separated_iff A B).mp h).1.mono_right subset_closure
abbrev SeparatedSetsAreDisjoint := @remark_2_46_disjoint

theorem remark_2_46_counterexample : Disjoint (Set.Icc (0:ℝ) 1) (Set.Ioo 1 2) ∧
    ¬ definition_2_45_separated (Set.Icc (0:ℝ) 1) (Set.Ioo 1 2) := by
  constructor
  · rw [Set.disjoint_left]
    intro x hx hy; linarith [hx.2,hy.1]
  · intro h
    have hs := ((helper_separated_iff _ _).mp h).1
    have hx : (1:ℝ) ∈ closure (Set.Ioo (1:ℝ) 2) := by
      rw [closure_Ioo (by norm_num : (1:ℝ) ≠ 2)]
      norm_num
    exact Set.disjoint_left.mp hs (by norm_num) hx
abbrev DisjointIntervalsNeedNotBeSeparated := @remark_2_46_counterexample

theorem remark_2_46_segments : definition_2_45_separated (Set.Ioo (0:ℝ) 1) (Set.Ioo 1 2) := by
  rw [helper_separated_iff,closure_Ioo (by norm_num : (0:ℝ) ≠ 1),
    closure_Ioo (by norm_num : (1:ℝ) ≠ 2)]
  constructor <;> rw [Set.disjoint_left] <;> intro x hx hy <;> linarith [hx.2,hy.1]
abbrev AdjacentOpenSegmentsAreSeparated := @remark_2_46_segments

theorem theorem_2_47 (E : Set ℝ) : definition_2_45 E ↔
    ∀ x ∈ E, ∀ y ∈ E, ∀ z, x < z → z < y → z ∈ E := by
  rw [helper_connected_iff,isPreconnected_iff_ordConnected]
  constructor
  · intro h x hx y hy z hxz hzy; exact h.out hx hy ⟨hxz.le,hzy.le⟩
  · intro h
    rw [Set.ordConnected_iff]
    intro x hx y hy _ z hz
    rcases hz.1.eq_or_lt with he | hl
    · simpa [← he] using hx
    rcases hz.2.eq_or_lt with he | hr
    · simpa [he] using hy
    exact h x hx y hy z hl hr
abbrev ConnectedRealSetsArePreciselyIntervals := @theorem_2_47

theorem real_missing_point_separation (E : Set ℝ) (x y z : ℝ)
    (hx : x ∈ E) (hy : y ∈ E) (hxz : x < z) (hzy : z < y) (hz : z ∉ E) :
    (E ∩ Set.Iio z).Nonempty ∧ (E ∩ Set.Ioi z).Nonempty ∧
      definition_2_45_separated (E ∩ Set.Iio z) (E ∩ Set.Ioi z) ∧
      E = (E ∩ Set.Iio z) ∪ (E ∩ Set.Ioi z) := by
  refine ⟨⟨x,hx,hxz⟩,⟨y,hy,hzy⟩,(helper_separated_iff _ _).mpr ⟨?_,?_⟩,?_⟩
  · rw [Set.disjoint_left]
    intro p hp hc
    have hb : p ∈ Set.Ici z := closure_minimal
      (Set.inter_subset_right.trans Set.Ioi_subset_Ici_self) isClosed_Ici hc
    exact (not_lt_of_ge (show z ≤ p from hb)) (show p < z from hp.2)
  · rw [Set.disjoint_left]
    intro p hc hp
    have hb : p ∈ Set.Iic z := closure_minimal
      (Set.inter_subset_right.trans Set.Iio_subset_Iic_self) isClosed_Iic hc
    exact (not_lt_of_ge (show p ≤ z from hb)) (show z < p from hp.2)
  · ext p
    constructor
    · intro hp
      rcases lt_trichotomy p z with hl | he | hr
      · exact Or.inl ⟨hp,hl⟩
      · exact False.elim (hz (he ▸ hp))
      · exact Or.inr ⟨hp,hr⟩
    · rintro (hp | hp) <;> exact hp.1
abbrev MissingInteriorPointSeparatesRealSet := @real_missing_point_separation

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02

