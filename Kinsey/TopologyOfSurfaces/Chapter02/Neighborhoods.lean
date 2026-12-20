import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

namespace Kinsey.TopologyOfSurfaces.Chapter02
open Set Metric
open scoped Topology
noncomputable section

abbrev p013_l25 (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Point := p013_l25

theorem p014_l02 {n : ℕ} (x y : Point n) :
    dist x y = Real.sqrt (∑ i, (x i - y i) ^ 2) := by
  simp only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

abbrev DistanceFormula := @p014_l02

variable {X : Type*} [MetricSpace X]

abbrev definition_2_1 (x : X) (r : ℝ) := ball x r
abbrev Disc := @definition_2_1

theorem p014_l08 (x a b : ℝ) :
    (x ∈ Ioo a b ↔ a < x ∧ x < b) ∧ (x ∈ Icc a b ↔ a ≤ x ∧ x ≤ b) :=
  ⟨Iff.rfl, Iff.rfl⟩
abbrev IntervalConventions := p014_l08

theorem figure_2_1 (x r : ℝ) : ball x r = Ioo (x - r) (x + r) := Real.ball_eq_Ioo x r
abbrev RealDisc := figure_2_1

theorem figure_2_2 {n : ℕ} (x : Point n) (r : ℝ) :
    ball x r = {y | Real.sqrt (∑ i, (x i - y i) ^ 2) < r} ∧
    Disjoint (ball x r) (sphere x r) := by
  constructor
  · ext y
    rw [mem_ball, dist_comm, p014_l02, mem_setOf_eq]
  · exact disjoint_left.mpr fun _ h k => (mem_ball.mp h).ne (mem_sphere.mp k)
abbrev RoundDiscWithoutRim := @figure_2_2

theorem p015_l03 (A : Set X) (x : X) : (x ∈ Aᶜ ↔ x ∉ A) ∧ (x ∈ A ∨ x ∈ Aᶜ) :=
  ⟨Iff.rfl, Classical.em _⟩
abbrev MembershipDichotomy := @p015_l03

theorem definition_2_2_1 (A : Set X) (x : X) :
    x ∈ interior A ↔ ∃ r > 0, ball x r ⊆ A :=
  mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff
abbrev InteriorPoint := @definition_2_2_1

theorem definition_2_2_2 (A : Set X) (x : X) :
    x ∈ interior Aᶜ ↔ ∃ r > 0, ball x r ⊆ Aᶜ := definition_2_2_1 _ _
abbrev ExteriorPoint := @definition_2_2_2

def definition_2_2_3 (A : Set X) (x : X) := ∀ r > 0, (ball x r ∩ A).Nonempty
abbrev SetLimitPoint := @definition_2_2_3

theorem p015_l20 (A : Set X) (x : X) (hx : x ∈ A) : definition_2_2_3 A x :=
  fun _ hr => ⟨x, mem_ball_self hr, hx⟩
abbrev MembersAreLimitPoints := @p015_l20

def p015_l21 (A : Set X) (x : X) := x ∈ A ∧ ∃ r > 0, ball x r ∩ A = {x}
abbrev IsolatedPoint := @p015_l21

theorem exercise_2_2 (A : Set X) : closure A = {x | definition_2_2_3 A x} := by
  ext x
  rw [Metric.mem_closure_iff]
  constructor
  · intro h r hr
    obtain ⟨y, hy, hd⟩ := h r hr
    exact ⟨y, mem_ball.mpr (by rw [dist_comm]; exact hd), hy⟩
  · intro h r hr
    obtain ⟨y, hd, hy⟩ := h r hr
    exact ⟨y, hy, by rw [dist_comm]; exact mem_ball.mp hd⟩
abbrev ClosureFromDiscs := @exercise_2_2

theorem p015_l22 (A : Set X) (x : X) :
    x ∈ frontier A ↔ definition_2_2_3 A x ∧ definition_2_2_3 Aᶜ x := by
  simp only [frontier_eq_closure_inter_closure, exercise_2_2, mem_inter_iff, mem_setOf_eq]
abbrev FrontierPoint := @p015_l22

theorem p016_l02 (A : Set X) :
    frontier A ⊆ closure A ∧ closure A = frontier A ∪ interior A :=
  ⟨frontier_subset_closure, (closure_eq_interior_union_frontier A).trans (union_comm _ _)⟩
abbrev AdherentPointDecomposition := @p016_l02

theorem p016_l09 (A : Set X) (x : X) :
    (x ∈ interior A ∨ x ∈ interior Aᶜ ∨ x ∈ frontier A) ∧
    (x ∈ interior A → x ∈ A ∧ x ∉ interior Aᶜ ∧ x ∉ frontier A) ∧
    (x ∈ interior Aᶜ → x ∉ A ∧ x ∉ frontier A) := by
  rw [frontier_eq_inter_compl_interior]
  simp only [mem_inter_iff, mem_compl_iff]
  have h : x ∈ interior A → x ∈ A := fun hx => interior_subset hx
  have k : x ∈ interior Aᶜ → x ∉ A := fun hx => interior_subset hx
  tauto
abbrev PointTrichotomy := @p016_l09

theorem figure_2_4 (A : Set X) (x : X) :
    x ∈ interior A ↔ ∃ R > 0, ∀ r : ℝ, 0 < r → r ≤ R → ball x r ⊆ A := by
  rw [definition_2_2_1]
  exact ⟨fun ⟨R, h, k⟩ => ⟨R, h, fun _ _ hr => (ball_subset_ball hr).trans k⟩,
    fun ⟨R, h, k⟩ => ⟨R, h, k R h le_rfl⟩⟩
abbrev AllFinerDiscs := @figure_2_4

theorem definition_2_3 (A : Set X) : IsOpen A ↔ ∀ x ∈ A, x ∈ interior A :=
  ⟨fun h x hx => by rw [h.interior_eq]; exact hx,
    fun h => interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset (fun x hx => h x hx))⟩
abbrev OpenByInterior := @definition_2_3

theorem definition_2_4 (A : Set X) : IsClosed A ↔ ∀ x ∉ A, x ∈ interior Aᶜ :=
  isOpen_compl_iff.symm.trans (definition_2_3 Aᶜ)
abbrev ClosedByExterior := @definition_2_4

theorem definition_2_5 [Zero X] (A : Set X) :
    Bornology.IsBounded A ↔ ∃ r, A ⊆ ball 0 r := Metric.isBounded_iff_subset_ball _
abbrev BoundedByOriginDisc := @definition_2_5

abbrev definition_2_6 (A : Set X) := interior A
abbrev Inside := @definition_2_6

theorem p017_l21 (A : Set X) (x : X) [Filter.NeBot (𝓝[≠] x)] :
    interior A ⊆ A ∧ interior ({x} : Set X) = ∅ := ⟨interior_subset, interior_singleton x⟩
abbrev SingletonHasNoInterior := @p017_l21

abbrev definition_2_7 (A : Set X) := frontier A
abbrev Rim := @definition_2_7

theorem definition_2_8 (A : Set X) : closure A = A ∪ frontier A :=
  closure_eq_self_union_frontier _
abbrev ClosureByFrontier := @definition_2_8

theorem p018_l02 (A : Set X) : A ⊆ closure A := subset_closure
abbrev ClosureExtensive := @p018_l02

theorem theorem_2_9 (A : Set X) : IsClosed (closure A) := isClosed_closure
abbrev ClosureIsClosed := @theorem_2_9

theorem p018_l17 (A : Set X) (x : X) (r : ℝ) :
    ball x r ∩ A = ∅ → ball x r ∩ closure A = ∅ := by
  intro h
  have hs : A ⊆ (ball x r)ᶜ := by
    intro y hy hd
    have hk : y ∈ ball x r ∩ A := ⟨hd,hy⟩
    rw [h] at hk
    exact hk
  exact eq_empty_of_forall_notMem fun _ hy =>
    closure_minimal hs isOpen_ball.isClosed_compl hy.2 hy.1
abbrev DisjointDiscMissesClosure := @p018_l17

theorem figure_2_6 {x y : X} {r : ℝ} (hy : y ∈ ball x r) :
    0 < r - dist x y ∧ ball y (r - dist x y) ⊆ ball x r := by
  rw [dist_comm]
  exact ⟨sub_pos.mpr (mem_ball.mp hy), ball_subset_ball' (sub_add_cancel _ _).le⟩
abbrev RemainingRadius := @figure_2_6

theorem p019_l03 {P Q : Prop} (h : P → ¬ Q → False) : P → Q :=
  fun hp => Classical.byContradiction (h hp)
abbrev IndirectProof := @p019_l03

end
end Kinsey.TopologyOfSurfaces.Chapter02
