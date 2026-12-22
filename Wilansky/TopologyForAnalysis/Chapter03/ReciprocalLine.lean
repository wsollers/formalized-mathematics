import Wilansky.TopologyForAnalysis.Chapter03.SequentialSpaces
import Mathlib.NumberTheory.Real.Irrational

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology Chapter02

-- At zero the open-set test is eventual containment of the reciprocal sequence.
def p050_l34 : TopologicalSpace ℝ where
  IsOpen U := (0 ∈ U → ∀ᶠ n in atTop, reciprocal n ∈ U) ∧
    ∀ x ∈ U, x ≠ 0 → U ∈ 𝓝 x
  isOpen_univ := ⟨fun _ => Eventually.of_forall fun _ => trivial,fun _ _ _ => univ_mem⟩
  isOpen_inter _ _ left right :=
    ⟨fun h => (left.1 h.1).and (right.1 h.2),
      fun x h different => inter_mem (left.2 x h.1 different) (right.2 x h.2 different)⟩
  isOpen_sUnion _ family := by
    constructor
    · rintro ⟨U,member,inside⟩
      exact ((family U member).1 inside).mono fun _ h => ⟨U,member,h⟩
    · rintro x ⟨U,member,inside⟩ different
      exact mem_of_superset ((family U member).2 x inside different) (subset_sUnion_of_mem member)
abbrev ReciprocalLine := p050_l34

theorem newLimits {u : Sequence ℝ} {x : ℝ}
    (test : ∀ U, IsOpen[ReciprocalLine] U → x ∈ U → ∀ᶠ n in atTop, u n ∈ U) :
    Tendsto u atTop (@nhds ℝ ReciprocalLine x) := by
  intro N near
  obtain ⟨U,included,opened,member⟩ := (@mem_nhds_iff _ ReciprocalLine _ _).1 near
  exact (test U opened member).mono fun _ h => included h

theorem problem_3_1_204_b : @SequentialSpace ℝ ReciprocalLine := by
  apply (@problem_3_1_110 ℝ ReciprocalLine).2
  intro U sequential
  constructor
  · exact fun member => sequential _ member reciprocal (newLimits fun _ opened => opened.1)
  · intro x member different
    apply problem_3_1_109.1 inferInstance x U
    intro u limit
    exact sequential x member u (newLimits fun V opened inside =>
      limit.eventually (eventually_mem_set.mpr (opened.2 x inside different)))
abbrev ReciprocalLineSequential := problem_3_1_204_b

theorem problem_3_1_204_c : ¬ @FrechetUrysohnSpace ℝ ReciprocalLine := by
  intro frechet
  let S := {x : ℝ | Irrational x}
  have adherent : (0 : ℝ) ∈ closure[ReciprocalLine] S := by
    apply (@mem_closure_iff ℝ ReciprocalLine _ _).2
    intro U opened member
    obtain ⟨n,inside⟩ := (opened.1 member).exists
    obtain ⟨r,positive,ball⟩ := Metric.mem_nhds_iff.1
      (opened.2 _ inside (reciprocalPositive n).ne')
    obtain ⟨y,irrational,left,right⟩ := exists_irrational_btwn (lt_add_of_pos_right (reciprocal n) positive)
    exact ⟨y,ball (by rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.2 left)]; linarith),irrational⟩
  obtain ⟨u,irrational,limit⟩ := frechet.closure_subset_seqClosure _ adherent
  have ordinary : Tendsto u atTop (𝓝 0) := by
    apply limit.mono_right
    apply nhds_mono
    intro U opened
    exact ⟨fun member => slowReciprocal.1.eventually (eventually_mem_set.mpr (opened.mem_nhds member)),
      fun _ member _ => opened.mem_nhds member⟩
  have excludes : IsOpen[ReciprocalLine] (range u)ᶜ := by
    constructor
    · intro _
      refine Eventually.of_forall fun n => ?_
      rintro ⟨k,equal⟩
      apply (show Irrational (u k) from irrational k).ne_rat (1/((n:ℚ)+1))
      rw [equal]
      simp [reciprocal]
    · intro x outside different
      exact mem_of_superset (ordinary.isCompact_insert_range.isClosed.isOpen_compl.mem_nhds
        (show x ∈ (insert 0 (range u))ᶜ from fun h => h.elim different outside))
        (compl_subset_compl.2 (subset_insert _ _))
  have zero : (0 : ℝ) ∈ (range u)ᶜ := by
    rintro ⟨k,equal⟩
    exact not_irrational_zero (equal ▸ (show Irrational (u k) from irrational k))
  letI := ReciprocalLine
  obtain ⟨k,outside⟩ := (limit.eventually (eventually_mem_set.mpr (excludes.mem_nhds zero))).exists
  exact outside (mem_range_self k)
abbrev ReciprocalLineNotClosureSequential := problem_3_1_204_c

end Wilansky.TopologyForAnalysis.Chapter03
