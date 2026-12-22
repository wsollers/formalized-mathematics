import Vasudeva.MetricSpaces.Chapter02.Bases
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Metrizable.Uniformity

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set Metric TopologicalSpace Filter UniformSpace
universe u
variable {X : Type u} [MetricSpace X] {ι : Type*}

def definition_2_3_8 (U : ι → Set X) (indices : Set ι) :=
  (∀ i ∈ indices, IsOpen (U i)) ∧ ∀ x, ∃ i ∈ indices, x ∈ U i
abbrev IndexedOpenCover := @definition_2_3_8

def definition_2_3_8_subcover (U : ι → Set X) (original smaller : Set ι) :=
  smaller ⊆ original ∧ IndexedOpenCover U smaller
abbrev OpenSubcover := @definition_2_3_8_subcover

theorem example_2_3_9_i :
    let long := fun n : ℤ => Ioo ((n : ℝ)-1) (n+1)
    let short := fun n : ℤ => Ioo (n : ℝ) (n+1)
    IndexedOpenCover long univ ∧ (∀ m n : ℤ, (m : ℝ) ∉ short n) ∧
      ∀ S, OpenSubcover long univ S → S = univ := by
  intro long short
  refine ⟨⟨fun _ _ => isOpen_Ioo, fun x => ⟨⌊x⌋, trivial, ?_, Int.lt_floor_add_one x⟩⟩, ?_, ?_⟩
  · linarith [Int.floor_le x]
  · intro m n inside
    have order : n < m ∧ m < n+1 := by
      exact_mod_cast (show (n : ℝ) < m ∧ (m : ℝ) < n+1 from inside)
    omega
  · intro S subcover
    apply eq_univ_of_forall
    intro m
    obtain ⟨n, chosen, inside⟩ := subcover.2.2 m
    have order : n-1 < m ∧ m < n+1 := by
      exact_mod_cast (show (n : ℝ)-1 < m ∧ (m : ℝ) < n+1 from inside)
    exact (show n = m by omega) ▸ chosen
abbrev IntegerIntervalCovers := example_2_3_9_i

section

local instance : MetricSpace (Fin 5) := TopologicalSpace.metrizableSpaceMetric (Fin 5)

theorem example_2_3_9_ii :
    let U : Fin 4 → Set (Fin 5) := ![{0}, {1,2}, {2,3}, {0,3,4}]
    IndexedOpenCover U univ ∧ OpenSubcover U univ {1,2,3} ∧ ({1,2,3} : Set (Fin 4)) ≠ univ := by
  intro U
  have covers : IndexedOpenCover U {1,2,3} := by
    refine ⟨fun _ _ => isOpen_discrete _, ?_⟩
    intro x
    have choices : ∀ y : Fin 5, y ∈ ({1,2} : Set (Fin 5)) ∨ y ∈ ({0,3,4} : Set (Fin 5)) := by
      simp only [mem_insert_iff, mem_singleton_iff]
      decide
    rcases choices x with left | right
    · exact ⟨1, by simp, left⟩
    · exact ⟨3, by simp, right⟩
  refine ⟨⟨fun _ _ => isOpen_discrete _, fun x => ?_⟩, ⟨subset_univ _, covers⟩, ?_⟩
  · obtain ⟨i, _, member⟩ := covers.2 x
    exact ⟨i, trivial, member⟩
  · intro equality
    have atZero : (0 : Fin 4) ∈ ({1,2,3} : Set (Fin 4)) := by rw [equality]; trivial
    simp only [mem_insert_iff, mem_singleton_iff] at atZero
    exact (by decide : ¬ ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 2 ∨ (0 : Fin 4) = 3)) atZero
abbrev FivePointSubcover := example_2_3_9_ii

end

theorem example_2_3_9_iii : let U := fun i : Fin 3 => {n : ℤ | ∃ k : ℤ, n = 3*k + i.val}
    IndexedOpenCover U univ ∧ ∀ S, OpenSubcover U univ S → S = univ := by
  intro U
  refine ⟨⟨fun _ _ => isOpen_discrete _, fun n =>
    ⟨⟨(n % 3).toNat, by omega⟩, trivial, n / 3, by simp; omega⟩⟩, ?_⟩
  intro S cover
  refine eq_univ_of_forall fun i => ?_
  obtain ⟨j, member, k, equal⟩ := cover.2.2 i.val
  have same : j = i := Fin.ext (by omega)
  exact same ▸ member
abbrev ResidueClassCover := example_2_3_9_iii

private lemma expandingCover (x : X) (r : ℕ → ℝ) (large : ∀ n : ℕ, (n : ℝ) + 1 ≤ r n)
    (removed : Set ℕ) (finite : removed.Finite) :
    IndexedOpenCover (fun n => ball x (r n)) removedᶜ := by
  refine ⟨fun _ _ => isOpen_ball, fun y => ?_⟩
  obtain ⟨N, bound⟩ := finite.bddAbove
  obtain ⟨m, bigger⟩ := exists_nat_gt (dist y x)
  refine ⟨m+N+1, fun member => ?_, ?_⟩
  · have := bound member; omega
  · rw [mem_ball]
    have above : (m : ℝ) ≤ ↑(m+N+1) := by exact_mod_cast (show m ≤ m+N+1 by omega)
    linarith [large (m+N+1)]

theorem example_2_3_9_iv (removed : Set ℕ) (finite : removed.Finite) :
    IndexedOpenCover (fun n : ℕ => Ioo (-((n : ℝ)+1)) (n+1)) removedᶜ ∧
    IndexedOpenCover (fun n : ℕ => {z : ℂ | ‖z+17‖ < ((n : ℝ)+1) ^ (3/2 : ℝ)}) removedᶜ := by
  constructor
  · simpa [Real.ball_eq_Ioo] using expandingCover (0 : ℝ) (fun n => n+1) (fun _ => le_rfl) removed finite
  · have large (n : ℕ) : (n : ℝ)+1 ≤ ((n : ℝ)+1) ^ (3/2 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by simp : (1 : ℝ) ≤ n + 1)
        (by norm_num : (1 : ℝ) ≤ 3/2)
    simpa [Metric.ball, dist_eq_norm, sub_neg_eq_add] using
      expandingCover (-17 : ℂ) _ large removed finite
abbrev CofiniteBallCovers := example_2_3_9_iv

theorem p091_l24 :
    Set.Infinite {S : Set ℕ | IndexedOpenCover (fun n : ℕ => Ioo (-((n : ℝ)+1)) (n+1)) S ∧
      IndexedOpenCover (fun n : ℕ => {z : ℂ | ‖z+17‖ < ((n : ℝ)+1) ^ (3/2 : ℝ)}) S} := by
  refine (infinite_range_of_injective (f := fun n : ℕ => ({n} : Set ℕ)ᶜ)
    (fun _ _ equal => singleton_injective (compl_injective equal))).mono ?_
  rintro _ ⟨n, rfl⟩
  exact example_2_3_9_iv _ (finite_singleton n)
abbrev InfinitelyManySubcovers := p091_l24

theorem definition_2_3_10 (X : Type u) [MetricSpace X] :
    LindelofSpace X ↔ ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) →
      univ ⊆ ⋃ i, U i → ∃ S : Set ι, S.Countable ∧ univ ⊆ ⋃ i ∈ S, U i :=
  isLindelof_univ_iff.symm.trans isLindelof_iff_countable_subcover
abbrev CountableSubcoverCriterion := @definition_2_3_10

theorem proposition_2_3_11 (X : Type*) [MetricSpace X] [SecondCountableTopology X] :
    LindelofSpace X := inferInstance
abbrev SecondCountabilityGivesLindelof := @proposition_2_3_11

theorem proposition_2_3_16 [SeparableSpace X] (Y : Set X) : SeparableSpace Y := by
  letI : SecondCountableTopology X := secondCountable_of_separable X
  infer_instance
abbrev SubspaceSeparability := @proposition_2_3_16

theorem p094_l22 (Y : Set X) (u : ℕ → X) (dense : DenseRange u) :
    ∃ D : Set Y, D.Countable ∧ Dense D ∧
      ∀ n m, (Y ∩ ball (u n) (stepRadius m)).Nonempty →
        ∃ y ∈ D, (y : X) ∈ ball (u n) (stepRadius m) := by
  let eligible := {p : ℕ × ℕ // (Y ∩ ball (u p.1) (stepRadius p.2)).Nonempty}
  have pick (p : eligible) : ∃ y : Y, (y : X) ∈ ball (u p.val.1) (stepRadius p.val.2) := by
    obtain ⟨y, member, near⟩ := p.property
    exact ⟨⟨y, member⟩, near⟩
  choose select within using pick
  refine ⟨range select, countable_range _, fun y => ?_, fun n m meets =>
    ⟨_, mem_range_self ⟨(n,m), meets⟩, within ⟨(n,m), meets⟩⟩⟩
  rw [Metric.mem_closure_iff]
  intro ε positive
  obtain ⟨m, small⟩ := smallRadius (half_pos positive)
  obtain ⟨_, ⟨n, rfl⟩, near⟩ := Metric.mem_closure_iff.mp (dense y.val) _ (radiusPositive m)
  let p : eligible := ⟨(n,m), y.val, y.property, near⟩
  refine ⟨_, mem_range_self p, ?_⟩
  have close : dist (select p).val (u n) < stepRadius m := within p
  change dist y.val (select p).val < ε
  linarith [dist_triangle_right y.val (select p).val (u n)]
abbrev RepresentativesOfSubspaceTraces := @p094_l22

theorem theorem_2_3_17 (X : Type*) [MetricSpace X] :
    (SeparableSpace X ↔ SecondCountableTopology X) ∧
    (SecondCountableTopology X ↔ LindelofSpace X) := by
  refine ⟨⟨fun separable => ?_, fun second => ?_⟩, ⟨fun second => ?_, fun lindelof => ?_⟩⟩
  · letI := separable; exact secondCountable_of_separable X
  · letI := second; infer_instance
  · letI := second; exact proposition_2_3_11 X
  · letI := lindelof; infer_instance
abbrev MetricCountabilityEquivalences := @theorem_2_3_17

theorem p095_l09 [LindelofSpace X] :
    ∃ centers : ℕ → Set X, (∀ n, (centers n).Countable) ∧
      (∀ n, ⋃ x ∈ centers n, ball x (stepRadius n) = univ) ∧
      (⋃ n, centers n).Countable ∧ Dense (⋃ n, centers n) := by
  choose centers countable covers using fun n => LindelofSpace.elim_nhds_subcover
    (fun x : X => ball x (stepRadius n)) (fun x => ball_mem_nhds x (radiusPositive n))
  refine ⟨centers, countable, covers, countable_iUnion countable,
    fun x => Metric.mem_closure_iff.mpr fun r positive => ?_⟩
  obtain ⟨n, small⟩ := smallRadius positive
  obtain ⟨y, member, near⟩ := mem_iUnion₂.mp
    (show x ∈ ⋃ y ∈ centers n, ball y (stepRadius n) by rw [covers]; trivial)
  exact ⟨y, mem_iUnion.mpr ⟨n, member⟩, (mem_ball.mp near).trans small⟩
abbrev CountableNetsGiveDensity := @p095_l09

end Vasudeva.MetricSpaces.Chapter02
