import OSearcoid.MetricSpaces.Chapter04.Topologies

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter04

open Set Metric Chapter01 Chapter02 Chapter03

variable {X : Type*} [MetricSpace X]

theorem definition_4_3_7 (X : Type*) [MetricSpace X] :
    (DiscreteTopology X ↔ ∀ S : Set X, IsOpen S) ∧
    (DiscreteTopology X ↔ ∀ S : Set X, IsClosed S) :=
  ⟨discreteTopology_iff_forall_isOpen, discreteTopology_iff_forall_isClosed⟩
abbrev DiscreteExactlyWhenAllSubsetsOpen := @definition_4_3_7

theorem example_4_3_6 (X : Type*) [Nonempty X] :
    letI := (example_1_1_7 X).toSpace
    (∀ x y : X, x ≠ y → PointDistance y {x} = 1) ∧
      (∀ x : X, Boundary {x} = ∅) ∧ ∀ S : Set X, IsClopen S := by
  classical
  letI := (example_1_1_7 X).toSpace
  have discreteSpace : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.mpr
    fun x => (example_4_1_8_singleton x).2.mpr (by rw [example_2_5_2 X]; trivial)
  have clopen (S : Set X) : IsClopen S :=
    ⟨discreteTopology_iff_forall_isClosed.mp discreteSpace S,
      discreteTopology_iff_forall_isOpen.mp discreteSpace S⟩
  refine ⟨?_, fun x => isClopen_iff_frontier_eq_empty.mp (clopen _), clopen⟩
  intro x y different
  rw [PointDistance, definition_2_2_1, infEDist_singleton, edist_dist]
  change ENNReal.ofReal (discrete y x) = 1
  simp [discrete, different.symm]
abbrev UnitDiscreteMetricMakesEverySubsetClopen := @example_4_3_6

theorem exercise_4_9 [DiscreteTopology X] : IsolatedPoints (univ : Set X) = univ :=
  eq_univ_of_forall fun x => (example_4_1_8_singleton x).2.mp
    (discreteTopology_iff_isOpen_singleton.mp inferInstance x)
abbrev DiscreteTopologyIsolatesEveryPoint := @exercise_4_9

theorem example_4_3_8_finite (X : Type*) [MetricSpace X] [Finite X] : DiscreteTopology X :=
  discreteTopology_iff_forall_isClosed.mpr fun S => (Set.toFinite S).isClosed
abbrev FiniteMetricSpaceDiscrete := @example_4_3_8_finite

private theorem isolatedSubspace (S : Set X) (isolated : ∀ x ∈ S, x ∈ IsolatedPoints S) :
    DiscreteTopology S := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  apply (example_4_1_8_singleton x).2.mpr
  refine ⟨trivial, ?_⟩
  have all : (Subtype.val ⁻¹' S : Set S) = univ := eq_univ_of_forall fun z => z.property
  have equality := p048_l10 (Subset.refl S) x
  rw [all] at equality
  rw [equality]
  exact (isolated x.val x.property).2

theorem example_4_3_8_usual : DiscreteTopology countingNumbers :=
  isolatedSubspace _ fun x inside => (example_2_5_3.1 x inside).2
abbrev PositiveIntegersDiscreteInRealLine := example_4_3_8_usual

theorem example_4_3_8_inverse : DiscreteTopology reciprocals ∧
    ∀ m n : ℕ, dist (reciprocal m) (reciprocal n) =
      |((m : ℝ)+1)⁻¹ - ((n : ℝ)+1)⁻¹| :=
  ⟨isolatedSubspace _ fun _ inside => example_2_6_3.2.2.symm.subset inside,
    fun _ _ => by simp [Real.dist_eq, reciprocal, one_div]⟩
abbrev PositiveIntegersDiscreteForReciprocalDistance := example_4_3_8_inverse

theorem exercise_4_15 : Countable ℚ ∧ ¬ DiscreteTopology ℚ := by
  refine ⟨inferInstance, fun discreteSpace => ?_⟩
  have singleton := discreteTopology_iff_isOpen_singleton.mp discreteSpace (0 : ℚ)
  obtain ⟨a, b, inside, confined⟩ := mem_nhds_iff_exists_Ioo_subset.mp (singleton.mem_nhds rfl)
  obtain ⟨q, positive, small⟩ := exists_between inside.2
  exact positive.ne' (confined ⟨inside.1.trans positive, small⟩)
abbrev CountableNondiscreteRationalSpace := exercise_4_15

section Inverse
local instance inverseSpace : MetricSpace CountingWithInfinity := example_1_1_12.2.1.toSpace

private theorem reciprocalIndex (n : ℕ+) :
    inverseCoordinate (some n) = reciprocal (n.val - 1) := by
  have positive : 1 ≤ n.val := n.property
  rw [inverseCoordinate, reciprocal, one_div, Nat.cast_sub positive, Nat.cast_one, sub_add_cancel]

theorem p079_l06 (n : ℕ+) : IsOpen ({some n} : Set CountingWithInfinity) := by
  have notLimit : inverseCoordinate (some n) ∉ AccumulationPoints (insert 0 reciprocals) :=
    by rw [reciprocalIndex]; exact (example_2_5_4_terms _).2.2
  rw [accumulation_iff] at notLimit
  push Not at notLimit
  obtain ⟨r, positive, excluded⟩ := notLimit
  apply Metric.isOpen_singleton_iff.mpr
  refine ⟨r, positive, fun y near => ?_⟩
  have member : inverseCoordinate y ∈ insert 0 reciprocals := by
    cases y with
    | none => exact Or.inl rfl
    | some m => exact Or.inr ⟨_, (reciprocalIndex m).symm⟩
  have gap : dist (inverseCoordinate (some n)) (inverseCoordinate y) = dist y (some n) := by
    rw [dist_comm, Real.dist_eq]; rfl
  by_contra different
  have distinct : inverseCoordinate y ≠ inverseCoordinate (some n) := by
    intro same
    rw [same, dist_self] at gap
    exact different (dist_eq_zero.mp gap.symm)
  exact (excluded _ member distinct).not_gt (gap.symm ▸ near)
abbrev FiniteIndexIsolatedEvenWithInfinity := p079_l06

theorem p079_l07 {U : Set CountingWithInfinity} (opened : IsOpen U) (includes : none ∈ U) :
    0 < PointDistance none Uᶜ ∧
    ∀ n : ℕ+, ENNReal.ofReal ((n.val : ℝ)⁻¹) < PointDistance none Uᶜ → some n ∈ U := by
  have inside := opened.interior_eq.symm.subset includes
  rw [theorem_3_6_10_iii] at inside
  refine ⟨inside, fun n small => Classical.byContradiction fun outside => ?_⟩
  have lower : PointDistance none Uᶜ ≤ edist none (some n) := infEDist_le_edist_of_mem outside
  rw [edist_dist, show dist none (some n) = (n.val : ℝ)⁻¹ from
    (example_1_1_12.2.2.2 n).2] at lower
  exact small.not_ge lower
abbrev InfinityClearanceForcesEverySmallerReciprocal := @p079_l07

theorem example_4_3_9 (U : Set CountingWithInfinity) :
    IsOpen U ↔ none ∉ U ∨ Uᶜ.Finite := by
  constructor
  · intro opened
    by_cases includes : none ∈ U
    · right
      obtain ⟨r, positive, within⟩ := Metric.isOpen_iff.mp opened none includes
      obtain ⟨N, large⟩ := exists_nat_gt (1/r)
      let term (m : ℕ) : CountingWithInfinity := some ⟨m + 1, Nat.succ_pos m⟩
      apply ((finite_lt_nat N).image term).subset
      rintro (_ | n) outside
      · exact (outside includes).elim
      have upper : n.val ≤ N := by
        by_contra! later
        apply outside
        apply within
        change inverseDistance (some n) none < r
        rw [(example_1_1_12.2.2.2 n).1, ← one_div, div_lt_iff₀
          (show (0 : ℝ) < n.val by exact_mod_cast n.property)]
        have bigger := large.trans (show (N : ℝ) < n.val by exact_mod_cast later)
        simpa [mul_comm] using (div_lt_iff₀ positive).mp bigger
      have pos : 1 ≤ n.val := n.property
      exact ⟨n.val - 1, (Nat.sub_lt n.property Nat.one_pos).trans_le upper,
        congrArg some (Subtype.ext (Nat.sub_add_cancel pos))⟩
    exact Or.inl includes
  rintro (excludes | finite)
  · apply isOpen_iff_forall_mem_open.mpr
    rintro (_ | n) inside
    · exact (excludes inside).elim
    exact ⟨{some n}, singleton_subset_iff.mpr inside, p079_l06 n, rfl⟩
  exact isClosed_compl_iff.mp finite.isClosed
abbrev ReciprocalInfinityOpenExactlyWhenAbsentOrCofinite := example_4_3_9

end Inverse
end OSearcoid.MetricSpaces.Chapter04
