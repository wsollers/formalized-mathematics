import Wilansky.TopologyForAnalysis.Chapter11.Expansions
import Mathlib.Topology.UnitInterval

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace
open scoped Uniformity SetRel
variable {X : Type*} {U V : SetRel X X}

theorem example_11_1_3_sections (U : SetRel X X) :
    U = ⋃ x : X, {x} ×ˢ ball x U := by
  ext ⟨x,y⟩
  simp [ball]
abbrev VerticalSectionsDecompose := @example_11_1_3_sections -- 224:49-58

section
variable [UniformSpace X] {ι : Type*} {p : ι → Prop} {E : ι → SetRel X X}
def p228_l58 (U : SetRel X X) : SetRel X X := {pair | pair.2 ∈ closure (ball pair.1 U)}
abbrev VerticalClosure := @p228_l58 -- 228:58-59
def p228_l59 (U : SetRel X X) := VerticalClosure U = U
abbrev VerticallyClosed := @p228_l59 -- 228:59

theorem problem_11_1_113_a (closed : IsClosed U) : VerticallyClosed U := by
  unfold VerticallyClosed p228_l59
  ext ⟨x,y⟩
  have sectionClosed : IsClosed (ball x U) :=
    closed.preimage (continuous_const.prodMk continuous_id)
  change y ∈ closure (ball x U) ↔ y ∈ ball x U
  rw [sectionClosed.closure_eq]
abbrev ClosedImpliesVerticallyClosed := @problem_11_1_113_a -- 228:59-61

theorem problem_11_1_114 (basis : (𝓤 X).HasBasis p E) (U : SetRel X X) :
    VerticalClosure U = ⋂ i, ⋂ (_ : p i), U ○ E i := by
  ext ⟨x,y⟩
  change y ∈ closure (ball x U) ↔ _
  rw [theorem_11_1_3 basis]
  simp only [mem_iInter,expanded]
  rfl
abbrev VerticalClosureByRightFactors := @problem_11_1_114 -- 228:62-64

theorem problem_11_1_114_bounds (U : SetRel X X) (member : V ∈ 𝓤 X) :
    U ⊆ VerticalClosure U ∧ VerticalClosure U ⊆ U ○ V := by
  refine ⟨fun _ hit => subset_closure hit,?_⟩
  rw [problem_11_1_114 (𝓤 X).basis_sets]
  exact iInter₂_subset V member
abbrev VerticalClosureSandwich := @problem_11_1_114_bounds -- 228:65

theorem problem_11_1_115 :
    (𝓤 X).HasBasis (fun U => U ∈ 𝓤 X ∧ SetRel.IsSymm U ∧ VerticallyClosed U) id :=
  theorem_11_1_6.to_hasBasis' (fun U known =>
    ⟨U,⟨known.1,known.2.2,problem_11_1_113_a known.2.1⟩,Subset.rfl⟩) fun _ known => known.1
abbrev SymmetricVerticallyClosedBasis := @problem_11_1_115 -- 228:66-69

theorem problem_11_1_118_a (basis : (𝓤 X).HasBasis p E) (U : SetRel X X) :
    ConverseRelation (VerticalClosure U) = ⋂ i, ⋂ (_ : p i), E i ○ ConverseRelation U := by
  have reversed : (𝓤 X).HasBasis p (fun i => ConverseRelation (E i)) := by
    simpa only [comap_swap_uniformity] using basis.comap Prod.swap
  rw [problem_11_1_114 reversed]
  ext ⟨x,y⟩
  change (y,x) ∈ (⋂ i, ⋂ (_ : p i), U ○ ConverseRelation (E i)) ↔ _
  simp only [mem_iInter]
  change (∀ i, p i → ∃ z, (y,z) ∈ U ∧ (x,z) ∈ E i) ↔
    ∀ i, p i → ∃ z, (x,z) ∈ E i ∧ (y,z) ∈ U
  exact forall_congr' fun i => forall_congr' fun _ => exists_congr fun _ => and_comm
abbrev ReverseVerticalClosure := @problem_11_1_118_a -- 229:6-7
theorem problem_11_1_118_b (basis : (𝓤 X).HasBasis p E) (U : SetRel X X) :
    VerticalClosure (ConverseRelation U) = ⋂ i, ⋂ (_ : p i), ConverseRelation U ○ E i :=
  problem_11_1_114 basis _
abbrev VerticalClosureOfReverse := @problem_11_1_118_b -- 229:7-8
theorem problem_11_1_118_c (basis : (𝓤 X).HasBasis p E) (U : SetRel X X) :
    (⋂ i, ⋂ (_ : p i), E i ○ U) = ConverseRelation (VerticalClosure (ConverseRelation U)) :=
  (problem_11_1_118_a basis (ConverseRelation U)).symm
abbrev HorizontalClosureFormula := @problem_11_1_118_c -- 229:9-11
theorem problem_11_1_118_d (U : SetRel X X) (member : V ∈ 𝓤 X) :
    U ⊆ ConverseRelation (VerticalClosure (ConverseRelation U)) ∧
    ConverseRelation (VerticalClosure (ConverseRelation U)) ⊆ V ○ U := by
  rw [← problem_11_1_118_c (𝓤 X).basis_sets]
  exact ⟨subset_iInter₂ fun W known => (problem_11_1_7 known).1,iInter₂_subset V member⟩
abbrev HorizontalClosureSandwich := @problem_11_1_118_d -- 229:11-13
theorem problem_11_1_119_a {S : Set X} (small : S ×ˢ S ⊆ U) :
    S ×ˢ closure S ⊆ VerticalClosure U :=
  fun ⦃pair⦄ hit => closure_mono (show S ⊆ ball pair.1 U from
    fun _ member => small ⟨hit.1,member⟩) hit.2
abbrev SmallRectangleVerticalClosure := @problem_11_1_119_a -- 229:14
end

private abbrev I := unitInterval
private def half : I := ⟨1/2,by constructor <;> norm_num⟩
private def upper : I := ⟨3/4,by constructor <;> norm_num⟩
private def edge : I := ⟨5/8,by constructor <;> norm_num⟩
private def positivePart : Set I := Ioc 0 1

def example_11_1_3 : SetRel I I :=
  {p | (p.1 = 0 → p.2 ≤ half) ∧ (p.2 = 0 → p.1 ≤ half)}
abbrev SlitSquare := example_11_1_3 -- 224:59-62
private theorem slitMember : SlitSquare ∈ 𝓤 I := by
  apply Metric.uniformity_basis_dist.mem_iff.mpr
  refine ⟨1/2,by norm_num,?_⟩
  rintro ⟨x,y⟩ near
  change dist x.val y.val < 1/2 at near
  rw [Real.dist_eq,abs_lt] at near
  constructor
  · rintro rfl
    change (y:ℝ) ≤ 1/2
    change -(1/2:ℝ) < 0 - y.val ∧ _ at near
    linarith
  · rintro rfl
    exact le_of_lt (show x.val < 1/2 by simpa using near.2)

private theorem densePositive : Dense positivePart := by
  intro x
  unfold positivePart
  rw [closure_Ioc zero_ne_one]
  exact ⟨x.property.1,x.property.2⟩

private theorem positiveSquare : positivePart ×ˢ positivePart ⊆ SlitSquare :=
  fun ⦃pair⦄ hit => ⟨fun zero => (hit.1.1.ne' zero).elim,fun zero => (hit.2.1.ne' zero).elim⟩

theorem example_11_1_3_dense : SlitSquare ∈ 𝓤 I ∧ Dense SlitSquare :=
  ⟨slitMember,(densePositive.prod densePositive).mono positiveSquare⟩
abbrev SlitEntourageDense := example_11_1_3_dense -- 224:62-63

-- The height 5/8 is excluded as well because of Errata Wilansky-072.
theorem example_11_1_3_corrected :
    SlitSquare ○ DistanceStrip (1/8) = {p : I × I | p.1 = 0 → p.2 < edge} := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨z,joined,near⟩ rfl
    have low : z.val ≤ 1/2 := joined.1 rfl
    change dist z.val y.val < 1/8 at near
    rw [Real.dist_eq,abs_lt] at near
    change y.val < 5/8
    linarith
  · intro condition
    by_cases axis : x = 0
    · subst x
      have low : y.val < 5/8 := condition rfl
      refine ⟨min y half,⟨fun _ => min_le_right _ _,fun _ => (show (0:I) ≤ half from half.property.1)⟩,?_⟩
      change dist (min y.val (1/2)) y.val < 1/8
      rw [Real.dist_eq,abs_lt]
      cases le_total y.val (1/2) with
      | inl below => rw [min_eq_left below]; constructor <;> linarith
      | inr above => rw [min_eq_right above]; constructor <;> linarith
    · obtain ⟨z,close,positive⟩ := mem_closure_iff_nhds.mp (densePositive y) _
        (Metric.ball_mem_nhds y (by norm_num : (0:ℝ) < 1/8))
      exact ⟨z,⟨fun eq => (axis eq).elim,fun eq => (positive.1.ne' eq).elim⟩,close⟩
abbrev StrictEndpointAfterExpansion := example_11_1_3_corrected -- 225:6-10

theorem example_11_1_3_counterexample :
    (0,edge) ∉ SlitSquare ○ DistanceStrip (1/8) ∧
    (0,edge) ∈ {p : I × I | p.1 = 0 → p.2 ≤ edge} := by
  rw [example_11_1_3_corrected]
  exact ⟨fun hit => lt_irrefl _ (hit rfl),fun _ => le_rfl⟩
abbrev MissingBoundaryPair := example_11_1_3_counterexample -- 225:8-10

theorem example_11_1_3_point : (DistanceStrip (1/8) : SetRel I I) ∈ 𝓤 I ∧
    (0,upper) ∉ SlitSquare ○ DistanceStrip (1/8) := by
  rw [example_11_1_3_corrected]
  exact ⟨Metric.uniformity_basis_dist.mem_of_mem (by norm_num : (0:ℝ) < 1/8),
    fun hit => (by norm_num : ¬ (3/4:ℝ) < 5/8) (hit rfl)⟩
abbrev MissingThreeQuarters := example_11_1_3_point -- 224:63-225:7

private def slitColumn : SetRel I I := {p | p.1 = 0 → p.2 ≤ half}
private theorem columnClosed : VerticallyClosed slitColumn := by
  ext ⟨x,y⟩
  change y ∈ closure (ball x slitColumn) ↔ y ∈ ball x slitColumn
  have closed : IsClosed (ball x slitColumn) := by
    by_cases zero : x = 0
    · convert (isClosed_Iic : IsClosed (Iic half)) using 1
      ext z; simp [ball,slitColumn,zero]
    · simp [ball,slitColumn,zero]
  rw [closed.closure_eq]

theorem problem_11_1_113_hint : VerticalClosure SlitSquare = slitColumn := by
  ext ⟨x,y⟩
  change y ∈ closure (ball x SlitSquare) ↔ (x,y) ∈ slitColumn
  constructor
  · intro hit
    rw [← (show VerticalClosure slitColumn = slitColumn from columnClosed)]
    exact closure_mono (show ball x SlitSquare ⊆ ball x slitColumn from fun _ joined => joined.1) hit
  · intro hit
    by_cases axis : x = 0
    · subst x
      exact subset_closure (show (0,y) ∈ SlitSquare from ⟨hit,fun _ => half.property.1⟩)
    · exact closure_mono (show positivePart ⊆ ball x SlitSquare from fun _ positive =>
        ⟨fun eq => (axis eq).elim,fun eq => (positive.1.ne' eq).elim⟩) (densePositive y)
abbrev SlitsLeaveOneColumn := problem_11_1_113_hint -- 228:61

private theorem missesTop : (0,1) ∉ slitColumn :=
  fun hit => (by norm_num : ¬ (1:ℝ) ≤ 1/2) (hit rfl)
private theorem columnMember : slitColumn ∈ 𝓤 I :=
  mem_of_superset slitMember fun _ joined => joined.1

theorem problem_11_1_113_b : ∃ U ∈ 𝓤 I, VerticallyClosed U ∧ ¬ IsClosed U := by
  refine ⟨_,columnMember,columnClosed,fun closed => missesTop ?_⟩
  rw [← closed.closure_eq]
  exact closure_mono (show SlitSquare ⊆ slitColumn from fun _ hit => hit.1)
    (example_11_1_3_dense.2 _)
abbrev OneColumnNotProductClosed := problem_11_1_113_b -- 228:60-61
theorem problem_11_1_116 : ∃ U ∈ 𝓤 I, SetRel.IsSymm U ∧ ¬ SetRel.IsSymm (VerticalClosure U) := by
  refine ⟨_,slitMember,⟨fun _ _ hit => ⟨hit.2,hit.1⟩⟩,?_⟩
  rw [problem_11_1_113_hint]
  intro symmetric
  letI := symmetric
  exact missesTop (slitColumn.symm (show (1,0) ∈ slitColumn from fun eq => (one_ne_zero eq).elim))
abbrev VerticalClosureBreaksSymmetry := problem_11_1_116 -- 228:70-71
theorem problem_11_1_117 :
    ∃ U ∈ 𝓤 I, VerticallyClosed U ∧ ¬ VerticallyClosed (ConverseRelation U) := by
  refine ⟨_,columnMember,columnClosed,fun closed => missesTop ?_⟩
  change (1,0) ∈ ConverseRelation slitColumn
  rw [← (show VerticalClosure (ConverseRelation slitColumn) = _ from closed)]
  exact closure_mono (show positivePart ⊆ ball 1 (ConverseRelation slitColumn) from
    fun _ positive eq => (positive.1.ne' eq).elim) (densePositive 0)
abbrev ReverseLosesVerticalClosedness := problem_11_1_117 -- 229:4-5
theorem problem_11_1_119_b : ∃ U ∈ 𝓤 I, ∃ S : Set I, S ×ˢ S ⊆ U ∧
    ¬ closure S ×ˢ closure S ⊆ VerticalClosure U := by
  refine ⟨_,slitMember,positivePart,positiveSquare,?_⟩
  rw [problem_11_1_113_hint]
  exact fun sub => missesTop (sub ⟨densePositive 0,densePositive 1⟩)
abbrev TwoSidedClosureTooLarge := problem_11_1_119_b -- 229:14-16

end Wilansky.TopologyForAnalysis.Chapter11
