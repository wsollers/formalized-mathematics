import Bartle.RealAnalysis.Chapter04.Clusters
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.Real.Lemmas

/-! §11.1. Neighborhoods need not be symmetric or open. -/
namespace Bartle.RealAnalysis.Chapter11
noncomputable section
open Set Filter Topology Chapter03 Chapter04

variable {A F G V : Set ℝ} {x y a b : ℝ}

theorem definition_11_1_1 : V ∈ 𝓝 x ↔ ∃ ε > 0, Ioo (x-ε) (x+ε) ⊆ V := by
  simp only [Metric.mem_nhds_iff, Real.ball_eq_Ioo]

theorem p325_l03 (x : ℝ) : Ico (x-1) (x+2) ∈ 𝓝 x ∧
    x-1 ∈ Ico (x-1) (x+2) ∧ x+1 ∈ Ico (x-1) (x+2) ∧
    x+3/2 ∈ Ico (x-1) (x+2) ∧ x-3/2 ∉ Ico (x-1) (x+2) ∧
    ¬ IsOpen (Ico (x-1) (x+2)) := by
  refine ⟨definition_11_1_1.mpr ⟨1,one_pos,fun z hz => ⟨hz.1.le,by linarith [hz.2]⟩⟩,
    ⟨le_rfl,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    fun h => by linarith [h.1],fun o => ?_⟩
  have e := o.interior_eq
  rw [interior_Ico] at e
  have m : x-1 ∈ Ioo (x-1) (x+2) := by rw [e]; exact ⟨le_rfl,by linarith⟩
  exact lt_irrefl _ m.1

theorem definition_11_1_2_i : IsOpen G ↔ ∀ x ∈ G, ∃ V ∈ 𝓝 x, V ⊆ G :=
  ⟨fun h _ hx => ⟨G,h.mem_nhds hx,Subset.rfl⟩, fun h => isOpen_iff_mem_nhds.mpr
    fun x hx => by obtain ⟨_,hv,s⟩ := h x hx; exact mem_of_superset hv s⟩

theorem definition_11_1_2_ii : IsClosed F ↔ IsOpen Fᶜ := isOpen_compl_iff.symm

theorem p325_l12 : IsOpen G ↔ ∀ x ∈ G, ∃ ε > 0, Ioo (x-ε) (x+ε) ⊆ G := by
  simp only [isOpen_iff_mem_nhds, definition_11_1_1]

theorem p325_l16 : IsClosed F ↔
    ∀ y ∉ F, ∃ ε > 0, F ∩ Ioo (y-ε) (y+ε) = ∅ := by
  simp only [definition_11_1_2_ii, p325_l12, mem_compl_iff,
    subset_compl_iff_disjoint_left, disjoint_iff_inter_eq_empty]

theorem example_11_1_3_a : IsOpen (univ : Set ℝ) ∧
    ∀ x : ℝ, Ioo (x-1) (x+1) ⊆ univ := ⟨isOpen_univ, fun _ => subset_univ _⟩

theorem exercise_11_1_1 (hx : x ∈ Ioo (0 : ℝ) 1) (h : |y-x| < min x (1-x)) :
    y ∈ Ioo (0 : ℝ) 1 := by
  rcases lt_min_iff.mp h with ⟨l,r⟩
  exact ⟨by linarith [(abs_lt.mp l).1],by linarith [(abs_lt.mp r).2]⟩

theorem example_11_1_3_b : IsOpen (Ioo (0 : ℝ) 1) := by
  apply p325_l12.mpr
  exact fun x h => ⟨min x (1-x), lt_min h.1 (sub_pos.mpr h.2),
    fun _ hy => exercise_11_1_1 h (strip.mp hy)⟩

theorem example_11_1_3_c (a b : ℝ) : IsOpen (Ioo a b) ∧ IsOpen (Iio b) ∧
    IsOpen (Ioi a) ∧ ∀ x ∈ Ioo a b, let r := min (x-a) (b-x)
      0 < r ∧ Ioo (x-r) (x+r) ⊆ Ioo a b := by
  refine ⟨isOpen_Ioo,isOpen_Iio,isOpen_Ioi,fun x h =>
    ⟨lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2),fun y hy => ?_⟩⟩
  dsimp at hy
  exact ⟨by linarith [hy.1,min_le_left (x-a) (b-x)],by linarith [hy.2,min_le_right (x-a) (b-x)]⟩

theorem example_11_1_3_d : ¬ IsOpen (Icc (0 : ℝ) 1) ∧
    ∀ V ∈ 𝓝 (0 : ℝ), ∃ y ∈ V, y ∉ Icc (0 : ℝ) 1 := by
  have E (V : Set ℝ) (h : V ∈ 𝓝 (0 : ℝ)) : ∃ y ∈ V, y ∉ Icc (0 : ℝ) 1 := by
    obtain ⟨ε,hε,s⟩ := definition_11_1_1.mp h
    exact ⟨-ε/2,s ⟨by linarith,by linarith⟩,fun h => by linarith [h.1]⟩
  refine ⟨fun h => ?_,E⟩
  obtain ⟨_,h₁,h₂⟩ := E _ (h.mem_nhds (left_mem_Icc.mpr zero_le_one))
  exact h₂ h₁

theorem example_11_1_3_e : IsClosed (Icc (0 : ℝ) 1) ∧
    ∀ y ∉ Icc (0 : ℝ) 1, let r := if y < 0 then |y| else y-1
      0 < r ∧ Disjoint (Icc (0 : ℝ) 1) (Ioo (y-r) (y+r)) := by
  refine ⟨isClosed_Icc,fun y h => ?_⟩
  dsimp
  split
  · rename_i hy
    rw [abs_of_neg hy]
    exact ⟨by linarith,disjoint_left.mpr fun z hz h' => by linarith [hz.1,h'.2]⟩
  · rename_i hy
    have p := lt_of_not_ge fun e => h ⟨le_of_not_gt hy,e⟩
    exact ⟨by linarith,disjoint_left.mpr fun z hz h' => by linarith [hz.2,h'.1]⟩

theorem example_11_1_3_f : ¬ IsOpen (Ico (0 : ℝ) 1) ∧ ¬ IsClosed (Ico (0 : ℝ) 1) := by
  constructor
  · intro h
    have m := h.mem_nhds (left_mem_Ico.mpr zero_lt_one)
    obtain ⟨_,hx,hn⟩ := example_11_1_3_d.2 _ m
    exact hn ⟨hx.1,hx.2.le⟩
  · intro h
    have e := h.closure_eq
    rw [closure_Ico zero_ne_one] at e
    have := congrArg (fun S => (1 : ℝ) ∈ S) e
    simp at this

theorem example_11_1_3_g : IsOpen (∅ : Set ℝ) ∧ IsClosed (∅ : Set ℝ) :=
  ⟨isOpen_empty,isClosed_empty⟩

theorem p325_l53 : IsClopen A ↔ A = ∅ ∨ A = univ := isClopen_iff

variable {ι : Type*} {U : ι → Set ℝ}

theorem theorem_11_1_4_a (h : ∀ i, IsOpen (U i)) : IsOpen (⋃ i, U i) := isOpen_iUnion h

theorem exercise_11_1_3 (h : ∀ i, IsOpen (U i)) (s : Finset ι) :
    IsOpen (⋂ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih => simpa using (h i).inter ih

theorem theorem_11_1_4_b [Finite ι] (h : ∀ i, IsOpen (U i)) :
    IsOpen (⋂ i, U i) := by
  letI := Fintype.ofFinite ι
  simpa using exercise_11_1_3 h Finset.univ

theorem theorem_11_1_5_a (h : ∀ i, IsClosed (U i)) : IsClosed (⋂ i, U i) := isClosed_iInter h

theorem theorem_11_1_5_b [Finite ι] (h : ∀ i, IsClosed (U i)) :
    IsClosed (⋃ i, U i) := isClosed_iUnion_of_finite h

theorem smallRecip (h : 0 < x) : ∃ n : ℕ, 1 ≤ n ∧ reciprocal n < x :=
  ((eventually_ge_atTop 1).and (reciprocalPath.1.eventually (gt_mem_nhds h))).exists

theorem exercise_11_1_4 : Ioc (0 : ℝ) 1 = ⋂ n ≥ 1, Ioo 0 (1 + reciprocal n) := by
  ext x
  simp only [mem_iInter,mem_Ioo,mem_Ioc]
  constructor
  · exact fun h n hn => ⟨h.1,by linarith [h.2,show 0 < reciprocal n from (reciprocalPath.2 n hn).1]⟩
  · intro h
    refine ⟨(h 1 le_rfl).1,le_of_not_gt fun e => ?_⟩
    obtain ⟨n,hn,p⟩ := smallRecip (sub_pos.mpr e)
    linarith [(h n hn).2]

theorem example_11_1_6_a : (∀ n ≥ 1, IsOpen (Ioo 0 (1+reciprocal n))) ∧
    ¬ IsOpen (⋂ n ≥ 1, Ioo 0 (1+reciprocal n)) := by
  rw [← exercise_11_1_4]
  refine ⟨fun _ _ => isOpen_Ioo,fun h => ?_⟩
  have e := h.interior_eq
  rw [interior_Ioc] at e
  have := congrArg (fun S => (1 : ℝ) ∈ S) e
  simp at this

theorem example_11_1_6_b : (∀ n ≥ 1, IsClosed (Icc (reciprocal n) 1)) ∧
    (⋃ n ≥ 1, Icc (reciprocal n) 1) = Ioc 0 1 ∧ ¬ IsClosed (Ioc (0 : ℝ) 1) := by
  refine ⟨fun _ _ => isClosed_Icc,?_,fun h => ?_⟩
  · ext x
    simp only [mem_iUnion,exists_prop,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨n,hn,p,q⟩
      exact ⟨lt_of_lt_of_le (reciprocalPath.2 n hn).1 p,q⟩
    · rintro ⟨p,q⟩
      obtain ⟨n,hn,e⟩ := smallRecip p
      exact ⟨n,hn,e.le,q⟩
  · have e := h.closure_eq
    rw [closure_Ioc zero_ne_one] at e
    have := congrArg (fun S => (0 : ℝ) ∈ S) e
    simp at this

theorem theorem_11_1_7 : IsClosed F ↔
    ∀ u : SeqR, (∀ n ≥ 1, u n ∈ F) → ∀ x, Lim u x → x ∈ F := by
  constructor
  · exact fun h _ e _ l => h.mem_of_tendsto l (eventually_atTop.mpr ⟨1,e⟩)
  · intro h
    apply isClosed_iff_accPt.mpr
    intro x hx
    obtain ⟨u,l,p⟩ := theorem_4_1_2.mp hx
    exact h u (fun n hn => (p n hn).1) x l

theorem theorem_11_1_8 : IsClosed F ↔ ∀ x, Accum F x → x ∈ F := isClosed_iff_accPt

abbrev CenteredIntervalNeighborhood := @definition_11_1_1
abbrev AsymmetricNeighborhood := @p325_l03
abbrev OpenNeighborhoodTest := @definition_11_1_2_i
abbrev ClosedComplementTest := @definition_11_1_2_ii
abbrev OpenSymmetricTest := @p325_l12
abbrev ClosedAvoidanceTest := @p325_l16
abbrev WholeLineOpen := @example_11_1_3_a
abbrev UnitRadiusWorks := @exercise_11_1_1
abbrev OpenUnitInterval := @example_11_1_3_b
abbrev IntervalRadii := @example_11_1_3_c
abbrev SegmentNotOpen := @example_11_1_3_d
abbrev SegmentExteriorRadii := @example_11_1_3_e
abbrev HalfOpenNeither := @example_11_1_3_f
abbrev EmptyBoth := @example_11_1_3_g
abbrev ClopenLine := @p325_l53
abbrev OpenUnion := @theorem_11_1_4_a
abbrev IntersectionInduction := @exercise_11_1_3
abbrev FiniteOpenIntersection := @theorem_11_1_4_b
abbrev ClosedIntersection := @theorem_11_1_5_a
abbrev FiniteClosedUnion := @theorem_11_1_5_b
abbrev ShrinkingOpenExtensions := @exercise_11_1_4
abbrev InfiniteIntersectionFailure := @example_11_1_6_a
abbrev InfiniteUnionFailure := @example_11_1_6_b
abbrev SequentialClosureTest := @theorem_11_1_7
abbrev AccumulationClosureTest := @theorem_11_1_8

end
end Bartle.RealAnalysis.Chapter11
