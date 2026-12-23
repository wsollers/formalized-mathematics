import Wilansky.TopologyForAnalysis.Chapter11.Connectors
import Wilansky.TopologyForAnalysis.Chapter02.NaturalSpaces
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.FinCases

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace
open scoped Uniformity SetRel
variable {X Y : Type*} {U V : SetRel X X}

theorem problem_11_1_1 (U : SetRel X X) : ConverseRelation (ConverseRelation U) = U := rfl
abbrev ReverseTwice := @problem_11_1_1 -- 226:40
theorem problem_11_1_2 (small : U ⊆ V) (x : X) : ball x U ⊆ ball x V := ball_mono small x
abbrev SectionsMonotone := @problem_11_1_2 -- 226:41 =UniformSpace.ball_mono
theorem problem_11_1_3 (small : U ⊆ V) : ConverseRelation U ⊆ ConverseRelation V :=
  preimage_mono small
abbrev ConverseMonotone := @problem_11_1_3 -- 226:42 Set.preimage_mono
theorem problem_11_1_4 (U V : SetRel X X) (x : X) : ball x (U ∩ V) = ball x U ∩ ball x V := rfl
abbrev IntersectionSection := @problem_11_1_4 -- 226:43-44
theorem problem_11_1_5_a (U V : SetRel X X) :
    ConverseRelation (U ∩ V) = ConverseRelation U ∩ ConverseRelation V := rfl
abbrev ConverseIntersection := @problem_11_1_5_a -- 226:45
theorem problem_11_1_5_b (U V : SetRel X X) :
    ConverseRelation (V ○ U) = ConverseRelation U ○ ConverseRelation V := by
  ext ⟨x,y⟩
  exact exists_congr fun _ => and_comm
abbrev ConverseReversesComposition := @problem_11_1_5_b -- 226:45-46

section Distance
variable [PseudoMetricSpace X]
theorem example_11_1_1 :
    (𝓤 X).HasBasis (fun radius : ℝ => 0 < radius) (DistanceStrip (X := X)) :=
  Metric.uniformity_basis_dist
abbrev SemimetricStripBasis := @example_11_1_1 -- 222:34-47 =Metric.uniformity_basis_dist

theorem p221_l05 (x : X) (radius : ℝ) :
    ball x (DistanceStrip radius) = Metric.ball x radius := by
  ext y
  change dist x y < radius ↔ dist y x < radius
  rw [dist_comm]
abbrev MetricSectionIsCell := @p221_l05 -- 221:4-5 dist_comm

theorem p222_l52 :
    (𝓤 ℝ).HasBasis (fun radius : ℝ => 0 < radius)
      (fun radius => {p : ℝ × ℝ | |p.1 - p.2| < radius}) := by
  have strips : DistanceStrip (X := ℝ) =
      (fun radius => {p : ℝ × ℝ | |p.1 - p.2| < radius}) := by
    funext radius
    simp only [DistanceStrip, p221_l04, Real.dist_eq]
  rw [← strips]
  exact example_11_1_1
abbrev EuclideanUniformity := p222_l52 -- 222:52-57 Real.dist_eq

theorem problem_11_1_6 (r s : ℝ) :
    (DistanceStrip s : SetRel X X) ○ DistanceStrip r ⊆ DistanceStrip (r+s) := by
  rintro ⟨x,y⟩ ⟨z,first,second⟩
  rw [add_comm]
  exact (dist_triangle x z y).trans_lt (add_lt_add first second)
abbrev StripCompositionBound := @problem_11_1_6 -- 226:47-49 dist_triangle

theorem problem_11_1_13 (A : Set X) :
    closure A = ⋂ r > (0 : ℝ), ⋃ x ∈ A, Metric.ball x r := by
  rw [theorem_11_1_3 example_11_1_1 A]
  simp only [Expansion,p221_l21,p221_l05]
abbrev ClosureByMetricTubes := @problem_11_1_13 -- 227:28

theorem problem_11_1_101 (r s : ℝ) :
    (DistanceStrip r : SetRel X X) ∩ DistanceStrip s = DistanceStrip (min r s) := by
  ext pair
  change dist pair.1 pair.2 < r ∧ dist pair.1 pair.2 < s ↔ dist pair.1 pair.2 < min r s
  exact lt_min_iff.symm
abbrev StripIntersection := @problem_11_1_101 -- 227:47-48 lt_min_iff
end Distance

def p222_l48 (u : UniformSpace X) := ∃ d : PseudoMetricSpace X, d.toUniformSpace = u
abbrev SemimetrizableUniformity := @p222_l48 -- 222:48-49

theorem problem_11_1_8 {u v : UniformSpace X} {B : Set (SetRel X X)}
    (first : IsUniformBasis u B) (second : IsUniformBasis v B) : u = v :=
  UniformSpace.ext (first.eq_of_same_basis second)
abbrev CommonBasisEquality := @problem_11_1_8 -- 226:52-53 Filter.HasBasis.eq_of_same_basis

theorem problem_11_1_9 (d e : PseudoMetricSpace X)
    (dominates : ∀ x y, @dist X e.toDist x y ≤ @dist X d.toDist x y) :
    d.toUniformSpace ≤ e.toUniformSpace := by
  apply UniformSpace.le_def.mpr
  apply (@Metric.uniformity_basis_dist X e).ge_iff.mpr
  intro radius positive
  exact mem_of_superset ((@Metric.uniformity_basis_dist X d).mem_of_mem positive)
    fun ⦃pair⦄ near => (dominates pair.1 pair.2).trans_lt near
abbrev LargerDistanceFinerUniformity := @problem_11_1_9 -- 226:54-57 Metric.uniformity_basis_dist

theorem problem_11_1_11_a (X : Type*) :
    𝓤[(⊥ : UniformSpace X)] = 𝓟 (diagonal X) ∧
    (⊥ : UniformSpace X).toTopologicalSpace = ⊥ := ⟨rfl,rfl⟩
abbrev DiscreteUniformity := problem_11_1_11_a -- 227:13-20
theorem problem_11_1_11_b (X : Type*) :
    𝓤[(⊤ : UniformSpace X)] = ⊤ ∧ (⊤ : UniformSpace X).toTopologicalSpace = ⊤ :=
  ⟨rfl,rfl⟩
abbrev IndiscreteUniformity := problem_11_1_11_b -- 227:13-20
theorem problem_11_1_11_c (X : Type*) : IsUniformBasis (⊥ : UniformSpace X) {diagonal X} := by
  constructor
  intro U
  change diagonal X ⊆ U ↔ ∃ V ∈ ({diagonal X} : Set (SetRel X X)), V ⊆ U
  simp
abbrev DiagonalBasis := problem_11_1_11_c -- 227:20

theorem problem_11_1_15 : ∃ u : UniformSpace ℕ, u.toTopologicalSpace = ⊥ ∧ u ≠ ⊥ := by
  letI d := PseudoMetricSpace.induced Chapter02.reciprocal (inferInstance : PseudoMetricSpace ℝ)
  refine ⟨d.toUniformSpace,Chapter02.p035_l32.symm.trans Chapter02.reciprocalDiscrete,?_⟩
  intro discrete
  have member : diagonal ℕ ∈ 𝓤[d.toUniformSpace] := by
    rw [discrete]
    exact Subset.rfl
  obtain ⟨radius,positive,inside⟩ := (@Metric.uniformity_basis_dist ℕ d).mem_iff.mp member
  obtain ⟨m,n,different,close⟩ := Chapter02.problem_2_3_107.2.2 radius positive
  exact different (inside (show (m,n) ∈ @DistanceStrip ℕ d radius from close))
abbrev ReciprocalTopologyWithoutUniformDiscreteness := problem_11_1_15 -- 227:36-37 PseudoMetricSpace.induced

theorem problem_11_1_102 :
    let linePair := ({0,1} : Set ℝ)
    (DistanceStrip 1 : SetRel linePair linePair) ○ DistanceStrip 1 ≠ DistanceStrip (1+1) := by
  intro linePair equal
  let a : linePair := ⟨0,by simp [linePair]⟩
  let b : linePair := ⟨1,by simp [linePair]⟩
  have hit : (a,b) ∈ DistanceStrip (1+1) := by
    change dist (0:ℝ) 1 < 1 + 1
    norm_num [Real.dist_eq]
  rw [← equal] at hit
  obtain ⟨⟨x,member⟩,left,right⟩ := hit
  change dist (0:ℝ) x < 1 at left
  change dist x (1:ℝ) < 1 at right
  change x = 0 ∨ x = 1 at member
  rcases member with atZero | atOne
  · norm_num [atZero, Real.dist_eq] at right
  · norm_num [atOne, Real.dist_eq] at left
abbrev TwoPointStripStrictness := problem_11_1_102 -- 227:49-50

theorem problem_11_1_103 :
    letI : UniformSpace (Fin 3) := ⊥
    ∃ U ∈ 𝓤 (Fin 3), ∃ V ∈ 𝓤 (Fin 3),
      SetRel.IsSymm U ∧ SetRel.IsSymm V ∧ ¬ SetRel.IsSymm (V ○ U) := by
  letI : UniformSpace (Fin 3) := ⊥
  let V : SetRel (Fin 3) (Fin 3) := {p | (p.1 = 2 ↔ p.2 = 2)}
  let U : SetRel (Fin 3) (Fin 3) := {p | (p.1 = 0 ↔ p.2 = 0)}
  have diag : diagonal (Fin 3) ∈ 𝓤 (Fin 3) := Subset.rfl
  refine ⟨U,mem_of_superset diag (fun ⦃p⦄ same => by change p.1 = p.2 at same; simp [U,same]),
    V,mem_of_superset diag (fun ⦃p⦄ same => by change p.1 = p.2 at same; simp [V,same]),
    ⟨fun _ _ hit => Iff.symm hit⟩,⟨fun _ _ hit => Iff.symm hit⟩,?_⟩
  intro symmetric
  have path : (0,2) ∈ V ○ U := by
    refine ⟨1, ?_, ?_⟩
    · change (0 : Fin 3) = 2 ↔ (1 : Fin 3) = 2
      decide
    · change (1 : Fin 3) = 0 ↔ (2 : Fin 3) = 0
      decide
  letI := symmetric
  obtain ⟨i,first,last⟩ := SetRel.symm (V ○ U) path
  change (2 : Fin 3) = 2 ↔ i = 2 at first
  change i = 0 ↔ (0 : Fin 3) = 0 at last
  have : i = 2 := first.mp rfl
  subst i
  exact (by decide : (2:Fin 3) ≠ 0) (last.mpr rfl)
abbrev SymmetricFactorsAsymmetricProduct := problem_11_1_103 -- 227:51-53

variable [UniformSpace X]

theorem problem_11_1_7 (member : V ∈ 𝓤 X) : U ⊆ V ○ U ∧ U ⊆ U ○ V :=
  ⟨fun ⦃pair⦄ hit => ⟨pair.1,refl_mem_uniformity member,hit⟩,
   fun ⦃pair⦄ hit => ⟨pair.2,hit,refl_mem_uniformity member⟩⟩
abbrev InsertionOnEitherSide := @problem_11_1_7 -- 226:50-51

theorem problem_11_1_10 (member : U ∈ 𝓤 X) :
    ∃ V ∈ 𝓤 X, IsClosed V ∧ SetRel.IsSymm V ∧ V ○ (V ○ V) ⊆ U := by
  obtain ⟨W,known,small⟩ := comp3_mem_uniformity member
  obtain ⟨V,⟨entourage,closed,symmetric⟩,inside⟩ := theorem_11_1_6.mem_iff.mp known
  exact ⟨V,entourage,closed,symmetric,
    (SetRel.comp_subset_comp inside (SetRel.comp_subset_comp inside inside)).trans small⟩
abbrev ClosedSymmetricCubeRoot := @problem_11_1_10 -- 226:58-62 comp3_mem_uniformity

theorem problem_11_1_12 (S : Set X) :
    (𝓤 S).sets = (fun U => Prod.map ((↑) : S → X) ((↑) : S → X) ⁻¹' U) '' (𝓤 X).sets ∧
    (inferInstance : UniformSpace S).toTopologicalSpace =
      TopologicalSpace.induced ((↑) : S → X) inferInstance := by
  refine ⟨?_,rfl⟩
  let includePairs := Prod.map ((↑) : S → X) ((↑) : S → X)
  ext V
  constructor
  · intro member
    obtain ⟨U,known,small⟩ := mem_comap.mp (show V ∈ (𝓤 X).comap includePairs from member)
    refine ⟨U ∪ includePairs '' V,mem_of_superset known subset_union_left,?_⟩
    have injective : Function.Injective includePairs :=
      fun _ _ same => Prod.ext (Subtype.ext (congrArg Prod.fst same)) (Subtype.ext (congrArg Prod.snd same))
    exact Subset.antisymm (fun ⦃pair⦄ hit => hit.elim (fun close => small close)
      (fun ⟨_,inside,same⟩ => injective same ▸ inside)) (fun _ hit => Or.inr ⟨_,hit,rfl⟩)
  · rintro ⟨U,known,rfl⟩
    exact preimage_mem_comap known
abbrev RelativeUniformityAndTopology := @problem_11_1_12 -- 227:21-27 uniformity_setCoe

def p227_l29 {ι : Type*} [Preorder ι] (F : ι → Y → X) (f : Y → X) :=
  ∀ U ∈ 𝓤 X, ∃ start, ∀ i ≥ start, ∀ y, (F i y,f y) ∈ U
abbrev EntourageUniformNetLimit := @p227_l29 -- 227:29-32

theorem problem_11_1_14 [TopologicalSpace Y] {ι : Type*} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {F : ι → Y → X} {f : Y → X}
    (limit : EntourageUniformNetLimit F f) (continuous : ∀ i, Continuous (F i)) : Continuous f := by
  have uniform : TendstoUniformly F f atTop := by
    intro U member
    obtain ⟨start,tail⟩ := limit (ConverseRelation U) (symm_le_uniformity member)
    exact (eventually_ge_atTop start).mono fun i later y => tail i later y
  exact uniform.continuous (Eventually.of_forall continuous).frequently
abbrev UniformNetLimitContinuous := @problem_11_1_14 -- 227:33-35 TendstoUniformly.continuous

end Wilansky.TopologyForAnalysis.Chapter11
