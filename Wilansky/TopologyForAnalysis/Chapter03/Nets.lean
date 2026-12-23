import Wilansky.TopologyForAnalysis.Chapter03.Preorders
import Wilansky.TopologyForAnalysis.Chapter03.FilterConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Real.Cardinality

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology Chapter02
universe u v
variable {X : Type u} {D : Type v} [Preorder D] [IsDirectedOrder D] [Nonempty D]

abbrev p059_l16 (D : Type*) [Preorder D] [IsDirectedOrder D] [Nonempty D] (X : Type*) := D → X
abbrev Net := p059_l16

abbrev p059_l17 (sequence : Sequence X) : Net ℕ X := sequence
abbrev SequenceAsNet := @p059_l17

abbrev UnitIndices := Ioo (0 : ℝ) 1

def example_3_4_1 (δ : UnitIndices) (x : ℝ) := Real.cos (δ.val * x)
abbrev CosineFunctionNet := example_3_4_1

theorem p059_l30 : ¬ Countable UnitIndices := by
  intro small
  exact (zero_lt_one : (0 : ℝ) < 1).not_ge
    (Cardinal.Real.Ioo_countable_iff.1 (countable_coe_iff.1 small))
abbrev CosineIndexUncountable := p059_l30

theorem p059_l31 (u : Net D X) (S : Set X) :
    (∀ᶠ i in atTop, u i ∈ S) ↔ ∃ i, ∀ j ≥ i, u j ∈ S := eventually_atTop
abbrev NetEventually := @p059_l31

theorem p059_l32 (u : Net D X) (S : Set X) :
    (∃ᶠ i in atTop, u i ∈ S) ↔ ∀ i, ∃ j ≥ i, u j ∈ S := frequently_atTop
abbrev NetFrequently := @p059_l32

theorem p059_l33 (u : Sequence X) (S : Set X) :
    (∃ i, ∀ j ≥ i, u j ∈ S) ↔ ∃ r : ℝ, ∀ n : ℕ, r ≤ n + (1 : ℝ) → u n ∈ S :=
  (p059_l31 u S).symm.trans (p046_l09 _)
abbrev SequenceNetThresholdsAgree := @p059_l33

theorem p059_l35 (u : Sequence X) (S : Set X) :
    (∃ᶠ n in atTop, u n ∈ S) ↔ {n | u n ∈ S}.Infinite := Nat.frequently_atTop_iff_infinite
abbrev FrequentlyInfinitelyManyIndices := @p059_l35

theorem lemma_3_4_1 {ι : Type*} [Finite ι] (u : Net D X) (family : ι → Set X)
    (each : ∀ k, ∀ᶠ i in atTop, u i ∈ family k) : ∀ᶠ i in atTop, u i ∈ ⋂ k, family k := by
  simp only [mem_iInter,eventually_all]
  exact each
abbrev FiniteEventualIntersection := @lemma_3_4_1

abbrev p059_l45 [TopologicalSpace X] (u : Net D X) (x : X) := Tendsto u atTop (𝓝 x)
abbrev NetLimit := @p059_l45
def p059_l47 [TopologicalSpace X] (u : Net D X) (x : X) :=
  NetLimit u x ∧ ∀ y, NetLimit u y → y = x
abbrev UniqueNetLimit := @p059_l47

theorem example_3_4_2 [TopologicalSpace X] (u : ℝ → X) (x : X) :
    Tendsto (fun i : UnitIndices => u i.val) atTop (𝓝 x) ↔ Tendsto u (𝓝[<] 1) (𝓝 x) := by
  haveI : Nonempty UnitIndices := ⟨⟨1/2,by norm_num⟩⟩
  rw [tendsto_atTop']
  constructor
  · intro limit N near
    obtain ⟨i,tail⟩ := limit N near
    apply mem_map.mpr
    exact mem_of_superset (Ico_mem_nhdsLT i.property.2) fun t h =>
      tail ⟨t,i.property.1.trans_le h.1,h.2⟩ h.1
  · intro limit N near
    obtain ⟨a,below,inside⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 (limit near)
    obtain ⟨b,larger,smaller⟩ := exists_between (max_lt (show (0:ℝ) < 1 by norm_num) below)
    exact ⟨⟨b,(max_lt_iff.1 larger).1,smaller⟩,
      fun j late => inside ⟨(max_lt_iff.1 larger).2.le.trans late,j.property.2⟩⟩
abbrev UnitNetLeftLimit := @example_3_4_2

def p060_l05 := {z : ℂ // 0 < ‖z‖ ∧ ‖z‖ ≤ 1}
abbrev PuncturedDisc := p060_l05
instance : Preorder PuncturedDisc := Preorder.lift fun z => OrderDual.toDual ‖z.val‖
instance : Nonempty PuncturedDisc := ⟨⟨1,by simp⟩⟩
instance : IsDirectedOrder PuncturedDisc := by
  constructor
  intro z w
  rcases le_total ‖z.val‖ ‖w.val‖ with left | right
  · exact ⟨z,le_rfl,left⟩
  · exact ⟨w,right,le_rfl⟩

theorem example_3_4_3 [TopologicalSpace X] (u : ℂ → X) (x : X) :
    Tendsto (fun z : PuncturedDisc => u z.val) atTop (𝓝 x) ↔ Tendsto u (𝓝[≠] 0) (𝓝 x) := by
  rw [tendsto_atTop']
  constructor
  · intro limit N near
    obtain ⟨z,tail⟩ := limit N near
    apply Metric.mem_nhdsWithin_iff.2
    refine ⟨_,z.property.1,fun w h => ?_⟩
    have smaller : ‖w‖ < ‖z.val‖ := by simpa [Metric.mem_ball] using h.1
    exact tail ⟨w,norm_pos_iff.mpr h.2,smaller.le.trans z.property.2⟩ smaller.le
  · intro limit N near
    obtain ⟨r,positive,inside⟩ := Metric.mem_nhdsWithin_iff.1 (limit near)
    let s := min 1 (r/2)
    have small : 0 < s := lt_min zero_lt_one (half_pos positive)
    have length : ‖(s : ℂ)‖ = s := by simp [abs_of_pos small]
    let z : PuncturedDisc := ⟨s,by rw [length]; exact ⟨small,min_le_left _ _⟩⟩
    refine ⟨z,fun w late => inside ⟨?_,norm_pos_iff.mp w.property.1⟩⟩
    have bound : ‖w.val‖ ≤ ‖(s : ℂ)‖ := late
    rw [length] at bound
    rw [Metric.mem_ball,dist_zero_right]
    exact bound.trans_lt ((min_le_right _ _).trans_lt (half_lt_self positive))
abbrev RadialNetPuncturedLimit := @example_3_4_3

theorem example_3_4_4 [PseudoMetricSpace X] (u : Net D X) (x : X) :
    NetLimit u x ↔ Tendsto (fun i => dist (u i) x) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero
abbrev NetDistanceCriterion := @example_3_4_4

variable {B : Set (Set X)}

def p060_l20 (base : IsFilterBase B) (u : Bᵒᵈ → X) := ∀ i, u i ∈ i.val
abbrev Associated := @p060_l20

theorem associatedLe (base : IsFilterBase B) {u : Bᵒᵈ → X} (select : Associated base u) :
    map u atTop ≤ BaseFilter base := by
  letI : IsDirectedOrder Bᵒᵈ := example_3_3_5 base
  letI : Nonempty Bᵒᵈ := base.inhabited.to_subtype
  rintro U ⟨A,member,inside⟩
  exact eventually_atTop.2 ⟨⟨A,member⟩,fun j later => inside ((show j.val ⊆ A from later) (select j))⟩

theorem theorem_3_4_1 [TopologicalSpace X] (base : IsFilterBase B) {x : X}
    (limit : BaseLimit base x) {u : Bᵒᵈ → X} (select : Associated base u) :
    Tendsto u atTop (𝓝 x) := (associatedLe base select).trans limit
abbrev AssociatedNetConverges := @theorem_3_4_1

theorem corollary_3_4_1 [TopologicalSpace X] (x : X) {u : (𝓝 x).setsᵒᵈ → X}
    (select : ∀ i, u i ∈ i.val) : Tendsto u atTop (𝓝 x) := by
  apply theorem_3_4_1 (p052_l50 (𝓝 x)) _ select
  exact (originalBase (𝓝 x)).le
abbrev NeighborhoodSelectionConverges := @corollary_3_4_1

theorem theorem_3_4_2 [TopologicalSpace X] (S : Set X) (x : X) :
    x ∈ closure S ↔ ∃ (D : Type u) (_ : Preorder D) (_ : IsDirectedOrder D) (_ : Nonempty D)
      (u : D → X), (∀ i, u i ∈ S) ∧ Tendsto u atTop (𝓝 x) := by
  constructor
  · intro adherent
    obtain ⟨B,base,inside,limit⟩ := theorem_3_2_1.1 adherent
    choose u selected using fun i : Bᵒᵈ => base.nonempty i.val i.property
    exact ⟨Bᵒᵈ,inferInstance,example_3_3_5 base,base.inhabited.to_subtype,u,
      fun i => inside _ i.property (selected i),theorem_3_4_1 base limit selected⟩
  · rintro ⟨I,order,directed,inhabited,u,inside,limit⟩
    exact isClosed_closure.mem_of_tendsto limit (Eventually.of_forall fun i => subset_closure (inside i))
abbrev ClosureByNet := @theorem_3_4_2

abbrev example_3_4_5_a (u : Net D X) := map u atTop
abbrev NetFilter := @example_3_4_5_a
theorem example_3_4_5_b (u : Net D X) :
    IsProperFilter {A : Set X | ∀ᶠ i in atTop, u i ∈ A} :=
  (p051_l38 _).2 ⟨NetFilter u,inferInstance,rfl⟩
abbrev EventualityIsProper := @example_3_4_5_b
theorem example_3_4_5_c [TopologicalSpace X] (u : Net D X) (x : X) :
    NetFilter u ≤ 𝓝 x ↔ NetLimit u x := Iff.rfl
abbrev NetFilterConvergence := @example_3_4_5_c

structure p061_l38 (B : Set (Set X)) where
  point : X
  member : Set X
  belongs : member ∈ B
  inside : point ∈ member
abbrev CanonicalIndex := @p061_l38

instance p061_l40 : Preorder (CanonicalIndex B) :=
  Preorder.lift fun i => OrderDual.toDual i.member
abbrev CanonicalIndexOrder := @p061_l40

theorem example_3_4_6_a (base : IsFilterBase B) :
    Nonempty (CanonicalIndex B) ∧ IsDirectedOrder (CanonicalIndex B) := by
  obtain ⟨U,member⟩ := base.inhabited
  obtain ⟨x,inside⟩ := base.nonempty _ member
  refine ⟨⟨⟨x,U,member,inside⟩⟩,⟨fun i j => ?_⟩⟩
  obtain ⟨A,belongs,smaller⟩ := base.refines _ i.belongs _ j.belongs
  obtain ⟨y,chosen⟩ := base.nonempty A belongs
  exact ⟨⟨y,A,belongs,chosen⟩,smaller.trans inter_subset_left,smaller.trans inter_subset_right⟩
abbrev CanonicalIndicesDirected := @example_3_4_6_a

abbrev p061_l45 (i : CanonicalIndex B) := i.point
abbrev CanonicalNet := @p061_l45

theorem example_3_4_6_b (base : IsFilterBase B) :
    map (CanonicalNet (B := B)) atTop = BaseFilter base := by
  obtain ⟨inhabited,directed⟩ := example_3_4_6_a base
  ext U
  rw [mem_map,mem_atTop_sets]
  constructor
  · rintro ⟨i,tail⟩
    exact ⟨_,i.belongs,fun x inside => tail ⟨x,_,i.belongs,inside⟩ (show i.member ⊆ i.member from Subset.rfl)⟩
  · rintro ⟨A,member,inside⟩
    obtain ⟨x,chosen⟩ := base.nonempty A member
    exact ⟨⟨x,A,member,chosen⟩,fun i later => inside ((show i.member ⊆ A from later) i.inside)⟩
abbrev CanonicalNetRecoversBaseFilter := @example_3_4_6_b

theorem example_3_4_6_c [TopologicalSpace X] (base : IsFilterBase B) (x : X) :
    Tendsto (CanonicalNet (B := B)) atTop (𝓝 x) ↔ BaseLimit base x := by
  rw [Tendsto,example_3_4_6_b base]; rfl
abbrev CanonicalNetReflectsLimits := @example_3_4_6_c

end Wilansky.TopologyForAnalysis.Chapter03
