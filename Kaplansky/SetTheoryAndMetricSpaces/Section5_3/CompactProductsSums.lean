import Kaplansky.SetTheoryAndMetricSpaces.Section5_3.CompactBasics
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_3
open Set Filter TopologicalSpace
open scoped Topology BigOperators Pointwise
universe u

theorem exercise_10 {α : Type u} [MetricSpace α] [CompactSpace α]
    (A : Set (α → ℝ)) (hn : A.Nonempty)
    (hm : ∀ f ∈ A, ∀ g ∈ A, f * g ∈ A)
    (hl : ∀ x : α, ∃ f ∈ A, ∀ᶠ y in nhds x, f y = 0) : (0 : α → ℝ) ∈ A := by
  classical
  obtain ⟨f₀, hf₀⟩ := hn
  by_cases hα : Nonempty α
  · letI := hα
    choose f hf hz using hl
    have hU (x : α) : ∃ U : Set α, U ⊆ {y | f x y = 0} ∧ IsOpen U ∧ x ∈ U :=
      mem_nhds_iff.mp (hz x)
    choose U hzero hopen hmem using hU
    obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover U hopen
      (fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩)
    have hJn : J.Nonempty := by
      obtain ⟨x⟩ := hα
      obtain ⟨j, hj, _⟩ := mem_iUnion₂.mp (hJ (mem_univ x))
      exact ⟨j, hj⟩
    have hp : (∏ j ∈ J, f j) ∈ A := Finset.prod_induction_nonempty f (· ∈ A)
      (fun a b ha hb => hm a ha b hb) hJn (fun j _ => hf j)
    have he : (∏ j ∈ J, f j) = (0 : α → ℝ) := by
      funext x
      obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp (hJ (mem_univ x))
      simp only [Finset.prod_apply, Pi.zero_apply]
      exact Finset.prod_eq_zero hj (hzero j hx)
    exact he ▸ hp
  · haveI : IsEmpty α := not_nonempty_iff.mp hα
    have he : f₀ = 0 := Subsingleton.elim _ _
    exact he ▸ hf₀
abbrev LocalVanishingProductZero := @exercise_10

theorem exercise_11 :
    (∃ A B : Set ℝ, IsClosed A ∧ IsClosed B ∧ ¬ IsClosed (A + B)) ∧
    (∀ A B : Set ℝ, IsClosed A → IsClosed B →
      (Bornology.IsBounded A ∨ Bornology.IsBounded B) → IsClosed (A + B)) := by
  classical
  constructor
  · let A : Set ℝ := range (fun n : ℤ => (n : ℝ) * Real.sqrt 2)
    let B : Set ℝ := range ((↑) : ℤ → ℝ)
    have hb : IsClosed B := Int.isClosedEmbedding_coe_real.isClosed_range
    have ha : IsClosed A := by
      have he : A = (fun x : ℝ => x * Real.sqrt 2) '' B := by simp [A, B, ← range_comp, Function.comp_def]
      rw [he]
      exact (Homeomorph.mulRight₀ (Real.sqrt 2) (by positivity)).isClosedMap B hb
    have he : A + B = (AddSubgroup.closure {Real.sqrt 2, (1 : ℝ)} : Set ℝ) := by
      ext x
      simp only [A, B, Set.mem_add, mem_range, SetLike.mem_coe, AddSubgroup.mem_closure_pair, zsmul_eq_mul, mul_one]
      constructor
      · rintro ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, h⟩; exact ⟨m, n, h⟩
      · rintro ⟨m, n, h⟩; exact ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, h⟩
    have hd : Dense (A + B) := by
      rw [he, dense_addSubgroupClosure_pair_iff, div_one]
      exact irrational_sqrt_two
    have hc : (A + B).Countable := (Set.countable_range _).image2 (Set.countable_range _) (· + ·)
    refine ⟨A, B, ha, hb, ?_⟩
    intro hclosed
    have hu : A + B = univ := by rw [← hclosed.closure_eq]; exact hd.closure_eq
    exact not_countable_univ (hu ▸ hc)
  · intro A B ha hb h
    rcases h with h | h
    · exact hb.add_left_of_isCompact (Metric.isCompact_iff_isClosed_bounded.mpr ⟨ha, h⟩)
    · exact ha.add_right_of_isCompact (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hb, h⟩)
abbrev ClosedSetSumCriterion := exercise_11

end Kaplansky.SetTheoryAndMetricSpaces.Section5_3
