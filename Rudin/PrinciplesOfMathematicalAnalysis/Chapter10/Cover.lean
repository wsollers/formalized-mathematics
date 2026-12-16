import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Data.Fintype.EquivFin

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Metric Function
variable {X ι : Type*} [MetricSpace X] {K : Set X} {V : ι → Set X}

theorem theorem_10_8_balls {x : X} {U : Set X} (o : IsOpen U) (h : x ∈ U) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ closure (ball x r) ⊆ ball x R ∧ closure (ball x R) ⊆ U := by
  obtain ⟨R,a,b⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds h)
  exact ⟨R/2,R,half_pos a,half_lt_self a,closure_ball_subset_closedBall.trans
    (closedBall_subset_ball (half_lt_self a)),closure_ball_subset_closedBall.trans b⟩
noncomputable abbrev NestedCoverBalls := @theorem_10_8_balls

theorem theorem_10_8_finite (h : IsCompact K) (r : K → ℝ) (hr : ∀ x, 0 < r x) :
    ∃ s : Finset K, ∀ y ∈ K, ∃ x ∈ s, y ∈ ball x.val (r x) := by
  obtain ⟨s,a⟩ := h.elim_finite_subcover (fun x : K => ball x.val (r x))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (hr _)⟩)
  exact ⟨s,fun y hy => by simpa only [mem_iUnion,exists_prop] using a hy⟩
noncomputable abbrev FiniteInnerCover := @theorem_10_8_finite

theorem theorem_10_8_cutoff {x : X} {r R : ℝ} (a : closure (ball x r) ⊆ ball x R) :
    ∃ φ : X → ℝ, Continuous φ ∧ (∀ y, φ y ∈ Icc (0:ℝ) 1) ∧ EqOn φ 1 (ball x r) ∧
      EqOn φ 0 (ball x R)ᶜ ∧ tsupport φ ⊆ closure (ball x R) := by
  obtain ⟨φ,h,g,k⟩ := exists_continuous_zero_one_of_isClosed isOpen_ball.isClosed_compl
    isClosed_closure (disjoint_left.mpr fun _ u v => u (a v))
  refine ⟨φ,φ.continuous,k,g.mono subset_closure,h,closure_mono ?_⟩
  intro y hy
  by_contra t
  exact hy (h t)
noncomputable abbrev CoverCutoff := @theorem_10_8_cutoff

theorem helper_prod_bounds (s : Finset ℕ) (f : ℕ → ℝ) (h : ∀ i, f i ∈ Icc (0:ℝ) 1) :
    (∏ i ∈ s, (1 - f i)) ∈ Icc (0:ℝ) 1 := by
  have p (i : ℕ) := sub_nonneg.mpr (h i).2
  exact ⟨Finset.prod_nonneg fun i _ => p i,Finset.prod_le_one (fun i _ => p i)
    (fun i _ => sub_le_self _ (h i).1)⟩
noncomputable abbrev ComplementProductBounds := @helper_prod_bounds

def theorem_10_8_weight (φ : ℕ → X → ℝ) (i : ℕ) (x : X) :=
  φ i x * ∏ j ∈ Finset.range i, (1 - φ j x)
noncomputable abbrev PartitionWeight := @theorem_10_8_weight

theorem theorem_10_8_sum (φ : ℕ → X → ℝ) (s : ℕ) (x : X) :
    ∑ i ∈ Finset.range s, theorem_10_8_weight φ i x =
      1 - ∏ i ∈ Finset.range s, (1 - φ i x) := by
  induction s with
  | zero => simp
  | succ i h =>
    rw [Finset.sum_range_succ,Finset.prod_range_succ,h,theorem_10_8_weight]
    ring
noncomputable abbrev PartitionPartialSums := @theorem_10_8_sum

theorem theorem_10_8_one (φ : ℕ → X → ℝ) (s : ℕ) (x : X)
    (h : ∃ i < s, φ i x = 1) :
    ∑ i ∈ Finset.range s, theorem_10_8_weight φ i x = 1 := by
  obtain ⟨i,b,c⟩ := h
  rw [theorem_10_8_sum,Finset.prod_eq_zero (Finset.mem_range.mpr b) (by rw [c,sub_self]),sub_zero]
noncomputable abbrev PartitionOnCover := @theorem_10_8_one

theorem theorem_10_8 (h : IsCompact K) (o : ∀ i, IsOpen (V i)) (v : K ⊆ ⋃ i, V i) :
    ∃ (s : ℕ) (ψ : ℕ → X → ℝ),
      (∀ i < s, Continuous (ψ i) ∧ (∀ x, ψ i x ∈ Icc (0:ℝ) 1) ∧
        ∃ a, tsupport (ψ i) ⊆ V a) ∧
      ∀ x ∈ K, ∑ i ∈ Finset.range s, ψ i x = 1 := by
  classical
  choose a ha using fun x : K => mem_iUnion.mp (v x.property)
  choose r R hr lt b w using fun x : K => theorem_10_8_balls (o (a x)) (ha x)
  choose f c u e zero t using fun x : K => theorem_10_8_cutoff (b x)
  obtain ⟨s,l⟩ := theorem_10_8_finite h r hr
  let E := Fintype.equivFin ↥s
  let z (i : Fin (Fintype.card ↥s)) : K := (E.symm i).val
  let φ (i : ℕ) : X → ℝ := if b : i < Fintype.card ↥s then f (z ⟨i,b⟩) else 0
  have C (i : ℕ) : Continuous (φ i) := by
    unfold φ
    split
    · exact c _
    exact continuous_const
  have U (x : X) (i : ℕ) : φ i x ∈ Icc (0:ℝ) 1 := by
    unfold φ
    split
    · exact u _ _
    simp
  refine ⟨Fintype.card ↥s,theorem_10_8_weight φ,?_,?_⟩
  · intro i hi
    refine ⟨(C i).mul ?_,?_,a (z ⟨i,hi⟩),tsupport_mul_subset_left.trans ?_⟩
    · exact continuous_finsetProd _ fun j _ => continuous_const.sub (C j)
    · intro x
      have q := helper_prod_bounds (Finset.range i) (fun j => φ j x) (U x)
      exact ⟨mul_nonneg (U x i).1 q.1,mul_le_one₀ (U x i).2 q.1 q.2⟩
    simp only [φ,dif_pos hi]
    exact (t _).trans (w _)
  intro x hx
  obtain ⟨y,hy,m⟩ := l x hx
  let j := E ⟨y,hy⟩
  apply theorem_10_8_one
  refine ⟨j.val,j.isLt,?_⟩
  simp only [φ,dif_pos j.isLt,Fin.eta,z,j,Equiv.symm_apply_apply]
  exact e _ m
noncomputable abbrev SubordinatePartition := @theorem_10_8

theorem theorem_10_8_corollary {s : ℕ} {ψ : ℕ → X → ℝ}
    (g : ∀ i < s, Continuous (ψ i) ∧ (∀ x, ψ i x ∈ Icc (0:ℝ) 1) ∧
        ∃ a, tsupport (ψ i) ⊆ V a)
    (u : ∀ x ∈ K, ∑ i ∈ Finset.range s, ψ i x = 1)
    {f : X → ℝ} (c : Continuous f) (t : tsupport f ⊆ K) :
    (∀ x, f x = ∑ i ∈ Finset.range s, ψ i x * f x) ∧
      ∀ i < s, Continuous (fun x => ψ i x * f x) ∧
        ∃ a, tsupport (fun x => ψ i x * f x) ⊆ V a := by
  constructor
  · intro x
    rw [← Finset.sum_mul]
    by_cases h : f x = 0
    · simp [h]
    rw [u x (t (subset_closure h)),one_mul]
  intro i hi
  obtain ⟨C,_,a,b⟩ := g i hi
  exact ⟨C.mul c,a,tsupport_mul_subset_left.trans b⟩
noncomputable abbrev SmallSupportDecomposition := @theorem_10_8_corollary

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
