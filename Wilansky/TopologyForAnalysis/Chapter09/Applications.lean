import Wilansky.TopologyForAnalysis.Chapter09.CategoryExamples
import Mathlib.Analysis.Calculus.FDeriv.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Topology Filter Metric

private def cone (f : ℝ → ℝ) (n : ℕ) :=
  {x : ℝ | ∀ y, dist y x < 1 / ((n:ℝ)+1) → dist (f y) (f x) ≤ (n:ℝ) * dist y x}

private theorem continuityOnConeClosure {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (adherent : x ∈ closure (cone f n)) : ContinuousAt f x := by
  apply Metric.continuousAt_iff.mpr
  intro ε positive
  let scale := (n:ℝ) + 1
  have pos : 0 < scale := by unfold scale; positivity
  let δ := min (1 / scale / 3) (ε / scale / 4)
  have small : 0 < δ := by unfold δ; positivity
  have below : δ ≤ 1 / scale / 3 := min_le_left _ _
  have tiny : 4 * δ * scale ≤ ε := (le_div_iff₀ pos).mp (by
    linarith [show δ ≤ ε / scale / 4 from min_le_right _ _])
  obtain ⟨z, member, near⟩ := Metric.mem_closure_iff.mp adherent δ small
  refine ⟨δ, small, fun y close => ?_⟩
  have short : dist y z < 2 * δ := by linarith [dist_triangle y x z]
  have first := member y (show dist y z < 1 / scale by linarith)
  have second := member x (show dist x z < 1 / scale by linarith)
  have estimate := mul_le_mul_of_nonneg_left
    (show dist y z + dist x z ≤ 3 * δ by linarith) (Nat.cast_nonneg (α := ℝ) n)
  unfold scale at tiny
  nlinarith [dist_triangle_right (f y) (f x) (f z), mul_nonneg (Nat.cast_nonneg (α := ℝ) n) small.le]

theorem example_9_3_3_fort (f : ℝ → ℝ) (jumps : Dense {x | ¬ ContinuousAt f x})
    (smooth : Dense {x | DifferentiableAt ℝ f x}) :
    ResidualSet {x | ContinuousAt f x ∧ ¬ DifferentiableAt ℝ f x} := by
  have regular : Dense {x | ContinuousAt f x} := smooth.mono fun _ diff => diff.continuousAt
  have thin (n : ℕ) : IsNowhereDense (cone f n) := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x inside
    obtain ⟨z, here, bad⟩ := dense_iff_inter_open.mp jumps _ isOpen_interior ⟨x, inside⟩
    exact bad (continuityOnConeClosure (interior_subset here))
  have negligible : IsMeagre {x | DifferentiableAt ℝ f x} := by
    apply (isMeagre_iUnion fun n => (thin n).isMeagre).mono
    intro x diff
    obtain ⟨C, bound⟩ := Asymptotics.isBigO_iff.mp (DifferentiableAt.isBigO_sub diff)
    obtain ⟨δ, positive, inside⟩ := Metric.mem_nhds_iff.mp bound
    obtain ⟨m, larger⟩ := exists_nat_gt C
    obtain ⟨k, below⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds positive)).exists
    let n := max m k
    have slope : C ≤ (n:ℝ) := larger.le.trans (by exact_mod_cast le_max_left m k)
    have radius : 1 / ((n:ℝ) + 1) < δ := lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (add_le_add_left
        (show (k:ℝ) ≤ n by exact_mod_cast le_max_right m k) _)) below
    refine mem_iUnion.mpr ⟨n, fun y near => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact (inside (mem_ball.mpr (near.trans radius))).trans
      (mul_le_mul_of_nonneg_right slope (norm_nonneg _))
  exact inter_mem (problem_9_3_10 regular (IsGδ.setOf_continuousAt f)) negligible
abbrev DenseJumpsDenseDifferentiabilityResidualNondifferentiability := example_9_3_3_fort

private theorem openCoverSmall {X : Type*} [TopologicalSpace X] {U : Set X}
    (small : IsMeagre U) :
    ∃ N : ℕ → Set X, (∀ k, IsNowhereDense (N k) ∧ N k ⊆ U) ∧ U ⊆ ⋃ k, N k := by
  obtain ⟨family, nowhere, countable, covers⟩ := isMeagre_iff_countable_union_isNowhereDense.mp small
  obtain ⟨list, enumeration⟩ := (countable.insert ∅).exists_eq_range (insert_nonempty _ _)
  refine ⟨fun k => list k ∩ U, fun k => ⟨?_, inter_subset_right⟩, ?_⟩
  · have belongs : list k ∈ insert ∅ family := by rw [enumeration]; exact mem_range_self k
    apply IsNowhereDense.mono inter_subset_left
    rcases belongs with equal | member
    · rw [equal]; exact isNowhereDense_empty
    · exact nowhere _ member
  · intro x member
    obtain ⟨V, belongs, inside⟩ := covers member
    obtain ⟨k, rfl⟩ := (show V ∈ range list by rw [← enumeration]; exact .inr belongs)
    exact mem_iUnion.mpr ⟨k, inside, member⟩

theorem problem_9_3_124 {I X : Type*} [TopologicalSpace X] (U : I → Set X)
    (disjoint : Pairwise fun i j => Disjoint (U i) (U j)) (cover : ⋃ i, U i = univ)
    (clopen : ∀ i, IsClopen (U i)) (small : ∀ i, IsMeagre (U i)) :
    IsMeagre (univ : Set X) := by
  choose N thin covers using fun i => openCoverSmall (small i)
  have nowhere (k : ℕ) : IsNowhereDense (⋃ i, N i k) := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x inside
    obtain ⟨i, member⟩ := mem_iUnion.mp (show x ∈ ⋃ i, U i by rw [cover]; trivial)
    have localize : U i ∩ ⋃ j, N j k ⊆ N i k := by
      rintro y ⟨first, second⟩
      obtain ⟨j, belongs⟩ := mem_iUnion.mp second
      by_cases same : i = j
      · exact same.symm ▸ belongs
      · exact (disjoint_left.mp (disjoint same) first ((thin j k).2 belongs)).elim
    have included : U i ∩ interior (closure (⋃ j, N j k)) ⊆ closure (N i k) :=
      fun y both => closure_mono localize ((clopen i).2.inter_closure
        ⟨both.1, interior_subset both.2⟩)
    exact (eq_empty_iff_forall_notMem.mp (thin i k).1 x)
      (interior_maximal included ((clopen i).2.inter isOpen_interior) ⟨member, inside⟩)
  apply (isMeagre_iUnion fun k => (nowhere k).isMeagre).mono
  intro x member
  obtain ⟨i, inside⟩ := mem_iUnion.mp (show x ∈ ⋃ i, U i by rw [cover]; exact member)
  obtain ⟨k, belongs⟩ := mem_iUnion.mp (covers i inside)
  exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨i, belongs⟩⟩
abbrev DisjointClopenMeagreCoverIsMeagre := @problem_9_3_124

end Wilansky.TopologyForAnalysis.Chapter09
