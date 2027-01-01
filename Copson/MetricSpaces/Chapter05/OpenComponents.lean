import Copson.MetricSpaces.Chapter05.Components
import Copson.MetricSpaces.Chapter05.Intervals
import Copson.MetricSpaces.Chapter03.Adherence
import Mathlib.Topology.Bases

open Set
namespace Copson.MetricSpaces.Chapter05

variable {U V C D : Set ℝ} {x : ℝ}

theorem p074_l29 (opened : IsOpen U) :
    U = ⋃₀ {I | ∃ a b : ℝ, a < b ∧ I = Ioo a b ∧ I ⊆ U} := by
  apply Subset.antisymm
  · intro x inside
    obtain ⟨a, b, ⟨left, right⟩, within⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (opened.mem_nhds inside)
    exact ⟨Ioo a b, ⟨a, b, left.trans right, rfl, within⟩, left, right⟩
  · rintro x ⟨I, ⟨_, _, _, _, within⟩, inside⟩
    exact within inside
abbrev OpenSetAsUnionOfBoundedOpenIntervals := @p074_l29

theorem p075_l02 (part : C ∈ Components U) : C.OrdConnected :=
  (p072_l17_connected part).2.ordConnected
abbrev RealComponentsAreIntervals := @p075_l02

theorem p075_l04 (U : Set ℝ) : (Components U).PairwiseDisjoint id :=
  fun _ first _ second distinct => p068_l06 (p074_l35_apart first second distinct)
abbrev RealComponentsPairwiseDisjoint := p075_l04

theorem p075_l06 (first : C ∈ Components U) (second : D ∈ Components U) (distinct : C ≠ D)
    (meeting : x ∈ closure C ∩ closure D) : x ∉ C ∪ D := by
  have apart := p074_l35_apart first second distinct
  exact fun side => side.elim (fun left => disjoint_left.mp apart.1 left meeting.2)
    (disjoint_left.mp apart.2 meeting.1)
abbrev CommonAdherentPointInNeitherPart := @p075_l06

theorem p075_l11 (opened : IsOpen U) (part : C ∈ Components U) : IsOpen C := by
  rw [isOpen_iff_mem_nhds]
  intro x inside
  obtain ⟨a, b, between, within⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (opened.mem_nhds (componentSubset part inside))
  rw [componentAtMember part inside]
  exact Filter.mem_of_superset (Ioo_mem_nhds between.1 between.2)
    (isPreconnected_Ioo.subset_connectedComponentIn between within)
abbrev RealOpenSetHasOpenComponents := @p075_l11

theorem p075_l08 (opened : IsOpen U) (part : C ∈ Components U) (edge : x ∈ frontier C) :
    x ∉ C := by
  intro inside
  exact edge.2 ((p075_l11 opened part).interior_eq.symm ▸ inside)
abbrev ComponentExcludesFrontier := @p075_l08

def properOpenInterval (C : Set ℝ) : Prop :=
  (∃ a b, C = Ioo a b) ∨ (∃ a, C = Iio a) ∨ (∃ a, C = Ioi a)

theorem p075_l11_counterexample :
    (univ : Set ℝ) ∈ Components univ ∧ ¬ properOpenInterval univ := by
  refine ⟨⟨0, trivial, isPreconnected_univ.connectedComponentIn (mem_univ (0 : ℝ))⟩, ?_⟩
  rintro (⟨a, b, equality⟩ | ⟨a, equality⟩ | ⟨a, equality⟩)
  · exact lt_irrefl a ((equality ▸ mem_univ a : a ∈ Ioo a b).1)
  · exact lt_irrefl a (equality ▸ mem_univ a : a ∈ Iio a)
  · exact lt_irrefl a (equality ▸ mem_univ a : a ∈ Ioi a)
abbrev WholeLineOutsideThreeIntervalList := p075_l11_counterexample

-- Whole line added because of Errata Copson-024.
theorem p075_l11_corrected (opened : IsOpen U) (part : C ∈ Components U) :
    properOpenInterval C ∨ C = univ := by
  have interiorEq := (p075_l11 opened part).interior_eq.symm
  have shapes := p074_l26 (p072_l17_connected part).2
  simp only [mem_insert_iff, mem_singleton_iff] at shapes
  rcases shapes with closed | rightOpen | leftOpen | bounded | rightClosed | right |
    leftClosed | left | full | empty
  · exact Or.inl (Or.inl ⟨_, _, interiorEq.trans
      ((congrArg interior closed).trans interior_Icc)⟩)
  · exact Or.inl (Or.inl ⟨_, _, interiorEq.trans
      ((congrArg interior rightOpen).trans interior_Ico)⟩)
  · exact Or.inl (Or.inl ⟨_, _, interiorEq.trans
      ((congrArg interior leftOpen).trans interior_Ioc)⟩)
  · exact Or.inl (Or.inl ⟨_, _, bounded⟩)
  · exact Or.inl (Or.inr (Or.inr ⟨_, interiorEq.trans
      ((congrArg interior rightClosed).trans interior_Ici)⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨_, right⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨_, interiorEq.trans
      ((congrArg interior leftClosed).trans interior_Iic)⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨_, left⟩))
  · exact Or.inr full
  · exact ((p072_l17_connected part).nonempty.ne_empty empty).elim
abbrev OpenComponentShapesIncludingWholeLine := @p075_l11_corrected

theorem p075_l15 {family : Set (Set ℝ)} (apart : family.PairwiseDisjoint id)
    (opened : ∀ I ∈ family, IsOpen I) : family.Countable := by
  let occupied := {I ∈ family | I.Nonempty}
  have separated : occupied.PairwiseDisjoint id := apart.subset fun _ member => member.1
  have countable := separated.countable_of_isOpen (fun I member => opened I member.1)
    (fun _ member => member.2)
  refine (countable.insert ∅).mono ?_
  intro I member
  rcases I.eq_empty_or_nonempty with empty | inhabited
  · exact Or.inl empty
  · exact Or.inr ⟨member, inhabited⟩
abbrev CountableDisjointOpenFamily := @p075_l15

theorem p074_l33 (opened : IsOpen U) :
    ∃ family : Set (Set ℝ), family.Countable ∧ family.PairwiseDisjoint id ∧
      (∀ I ∈ family, I.Nonempty ∧ IsOpen I ∧ I.OrdConnected) ∧ ⋃₀ family = U :=
  ⟨Components U, p075_l15 (p075_l04 U) (fun _ => p075_l11 opened), p075_l04 U,
    fun _ part => ⟨(p072_l17_connected part).nonempty, p075_l11 opened part, p075_l02 part⟩,
    (p074_l35 U).1⟩
abbrev OpenRealSetDisjointIntervalDecomposition := @p074_l33

theorem p075_l38 (closed : IsClosed V) :
    ∃ family : Set (Set ℝ), family.Countable ∧ family.PairwiseDisjoint id ∧
      (∀ I ∈ family, I.Nonempty ∧ IsOpen I ∧ I.OrdConnected) ∧ V = (⋃₀ family)ᶜ := by
  obtain ⟨family, countable, disjoint, intervals, cover⟩ := p074_l33 closed.isOpen_compl
  exact ⟨family, countable, disjoint, intervals, by rw [cover, compl_compl]⟩
abbrev ClosedRealSetByComplementaryIntervals := @p075_l38

theorem p076_l03 (closed : IsClosed V) (isolated : Chapter03.IsolatedPoint x V) :
    ∃ C ∈ Components Vᶜ, ∃ D ∈ Components Vᶜ, C ≠ D ∧ IsOpen C ∧ IsOpen D ∧
      x ∈ closure C ∩ closure D ∧ C ⊆ Iio x ∧ D ⊆ Ioi x := by
  have member := Chapter03.isolatedMember isolated
  obtain ⟨_, radius, positive, unique⟩ := isolated
  rw [Real.ball_eq_Ioo] at unique
  have left : Ioo (x - radius) x ⊆ Vᶜ := by
    rintro y ⟨lower, upper⟩ inV
    exact upper.ne (mem_singleton_iff.mp (unique ⟨⟨lower, by linarith⟩, inV⟩))
  have right : Ioo x (x + radius) ⊆ Vᶜ := by
    rintro y ⟨lower, upper⟩ inV
    exact lower.ne' (mem_singleton_iff.mp (unique ⟨⟨by linarith, upper⟩, inV⟩))
  obtain ⟨a, first⟩ := nonempty_Ioo.mpr (show x - radius < x by linarith)
  obtain ⟨b, second⟩ := nonempty_Ioo.mpr (show x < x + radius by linarith)
  let C := connectedComponentIn Vᶜ a
  let D := connectedComponentIn Vᶜ b
  have partC : C ∈ Components Vᶜ := ⟨a, left first, rfl⟩
  have partD : D ∈ Components Vᶜ := ⟨b, right second, rfl⟩
  have lower : Ioo (x - radius) x ⊆ C := isPreconnected_Ioo.subset_connectedComponentIn first left
  have upper : Ioo x (x + radius) ⊆ D := isPreconnected_Ioo.subset_connectedComponentIn second right
  have below : C ⊆ Iio x := by
    intro y inside
    exact lt_of_not_ge fun greater => componentSubset partC
      ((p072_l17_connected partC).2.Icc_subset (lower first) inside ⟨first.2.le, greater⟩) member
  have above : D ⊆ Ioi x := by
    intro y inside
    exact lt_of_not_ge fun smaller => componentSubset partD
      ((p072_l17_connected partD).2.Icc_subset inside (upper second) ⟨smaller, second.1.le⟩) member
  refine ⟨C, partC, D, partD, fun same => lt_asymm first.2 (above (same ▸ lower first)),
    p075_l11 closed.isOpen_compl partC, p075_l11 closed.isOpen_compl partD,
    ⟨closure_mono lower ?_, closure_mono upper ?_⟩, below, above⟩
  · rw [closure_Ioo (by linarith)]
    exact ⟨by linarith, le_rfl⟩
  · rw [closure_Ioo (by linarith)]
    exact ⟨le_rfl, by linarith⟩
abbrev IsolatedPointBetweenComplementaryComponents := @p076_l03

theorem p075_l05 :
    ∃ C ∈ Components ({0}ᶜ : Set ℝ), ∃ D ∈ Components ({0}ᶜ : Set ℝ),
      C ≠ D ∧ (0 : ℝ) ∈ closure C ∩ closure D := by
  have isolated : Chapter03.IsolatedPoint (0 : ℝ) {0} :=
    ⟨subset_closure (mem_singleton _), 1, zero_lt_one, inter_subset_right⟩
  obtain ⟨C, first, D, second, distinct, _, _, touching, _⟩ :=
    p076_l03 isClosed_singleton isolated
  exact ⟨C, first, D, second, distinct, touching⟩
abbrev PuncturedLineComponentsAbut := p075_l05

end Copson.MetricSpaces.Chapter05
