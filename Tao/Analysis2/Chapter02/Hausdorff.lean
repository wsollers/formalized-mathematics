import Tao.Analysis2.Chapter02.TopologicalMaps

/-! §2.5. Hausdorff separation and the trivial topology (PDF 49–52). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set Filter Topology
open scoped Classical

variable {X : Type*}

def exercise_2_5_4_hausdorff (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ V W, OpenNeighborhood x V ∧ OpenNeighborhood y W ∧ V ∩ W = ∅
abbrev Hausdorff := exercise_2_5_4_hausdorff

theorem hausdorffBridge [TopologicalSpace X] : Hausdorff X ↔ T2Space X := by
  constructor
  · intro h
    refine ⟨fun x y hn => ?_⟩
    obtain ⟨V, W, ⟨hv,hx⟩, ⟨hw,hy⟩, hdis⟩ := h x y hn
    exact ⟨V, W, hv, hw, hx, hy, disjoint_iff_inter_eq_empty.mpr hdis⟩
  · intro h x y hn
    obtain ⟨V,W,hv,hw,hx,hy,hdis⟩ := h.t2 hn
    exact ⟨V,W,⟨hv,hx⟩,⟨hw,hy⟩,disjoint_iff_inter_eq_empty.mp hdis⟩

theorem exercise_2_5_4_metric (X : Type*) [MetricSpace X] : Hausdorff X := by
  intro x y hn
  have hp := half_pos (dist_pos.mpr hn)
  refine ⟨_, _, example_2_5_3 x hp, example_2_5_3 y hp, eq_empty_of_forall_notMem ?_⟩
  rintro z ⟨hzx,hzy⟩
  change dist z x < dist x y / 2 at hzx
  change dist z y < dist x y / 2 at hzy
  rw [dist_comm z x] at hzx
  linarith [dist_triangle x z y]

abbrev MetricHausdorff := exercise_2_5_4_metric

theorem exercise_2_5_4_unique [TopologicalSpace X] (h : Hausdorff X)
    {u : ℕ → X} {m : ℤ} {x y : X} (hx : TopologicalLimit m u x)
    (hy : TopologicalLimit m u y) : x = y := by
  by_contra hn
  obtain ⟨V, W, hv, hw, he⟩ := h x y hn
  obtain ⟨N, _, hN⟩ := hx V hv
  obtain ⟨M, _, hM⟩ := hy W hw
  exact Set.notMem_empty _ (he ▸ (show u (max N M) ∈ V ∩ W from
    ⟨hN _ (le_max_left _ _), hM _ (le_max_right _ _)⟩))

abbrev HausdorffUniqueLimits := @exercise_2_5_4_unique
abbrev p049_l23 := @exercise_2_5_4_unique
abbrev TopologicalUniqueness := @p049_l23

def ComesFromMetric (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ d : X → X → ℝ, MetricLaws d ∧ ∀ V, IsOpen V ↔ OpenIn d V

theorem metricForcesHausdorff [TopologicalSpace X] (hm : ComesFromMetric X) :
    Hausdorff X := by
  obtain ⟨d, hd, he⟩ := hm
  intro x y hn
  have hr := half_pos (hd.pos x y hn)
  have hb (a : X) : OpenNeighborhood a (OpenBall d a (d x y / 2)) :=
    ⟨(he _).mpr (proposition_1_2_15_c hd _ _ hr).1, (remark_1_2_4 hd a).2.1 _ hr⟩
  refine ⟨_, _, hb x, hb y, eq_empty_of_forall_notMem ?_⟩
  rintro z ⟨hzx, hzy⟩
  change d z x < d x y / 2 at hzx
  change d z y < d x y / 2 at hzy
  rw [hd.symm z x] at hzx
  linarith [hd.triangle x z y]

theorem exercise_2_5_1 (X : Type*) :
    TopologyLaws ({∅, univ} : Set (Set X)) := by
  have he : ({∅, univ} : Set (Set X)) = {V | IsOpen[⊤] V} := by
    ext V
    simp [TopologicalSpace.isOpen_top_iff]
  rw [he]
  exact @topologyLaws X ⊤

abbrev TrivialTopology := exercise_2_5_1

theorem trivialOpen {x : X} {V : Set X} (hv : @OpenNeighborhood X ⊤ x V) : V = univ :=
  ((TopologicalSpace.isOpen_top_iff V).mp hv.1).resolve_left (nonempty_iff_ne_empty.mp ⟨x,hv.2⟩)

theorem exercise_2_5_1_compact (X : Type*) : @CompactTopology X ⊤ := by
  intro ι V ho hcover
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨∅, fun x => isEmptyElim x⟩
  obtain ⟨x⟩ := h
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_univ x))
  exact ⟨{i}, fun y _ => mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self _,
    (trivialOpen ⟨ho i,hi⟩).symm ▸ mem_univ y⟩⟩

abbrev TrivialCompact := exercise_2_5_1_compact

theorem exercise_2_5_1_connected_corrected (X : Type*) :
    @ConnectedTopology X ⊤ ↔ Nonempty X := by
  refine ⟨fun h => h.1, fun hn => ⟨hn, ?_⟩⟩
  rintro ⟨V,W,hv,_,⟨x,hx⟩,⟨y,hy⟩,hd,_⟩
  exact disjoint_left.mp hd ((trivialOpen ⟨hv,hx⟩).symm ▸ mem_univ y) hy

abbrev TrivialConnectedCriterion := exercise_2_5_1_connected_corrected

theorem exercise_2_5_1_empty : ¬ @ConnectedTopology Empty ⊤ := by
  rintro ⟨⟨x⟩,_⟩
  exact nomatch x

abbrev EmptyTrivialSpace := exercise_2_5_1_empty

theorem exercise_2_5_4_trivial_corrected (X : Type*) : @Hausdorff X ⊤ ↔ Subsingleton X := by
  constructor
  · intro h
    refine ⟨fun x y => by_contra fun hn => ?_⟩
    obtain ⟨V, W, hv, hw, he⟩ := h x y hn
    rw [trivialOpen hv, trivialOpen hw, inter_self] at he
    exact Set.notMem_empty _ (he ▸ mem_univ x)
  · exact fun h _ _ hn => (hn (h.elim _ _)).elim

abbrev TrivialHausdorffCriterion := exercise_2_5_4_trivial_corrected

theorem exercise_2_5_4_singleton : @Hausdorff Unit ⊤ :=
  (exercise_2_5_4_trivial_corrected _).mpr inferInstance

abbrev SingletonTrivialHausdorff := exercise_2_5_4_singleton

theorem exercise_2_5_1_nonmetric (X : Type*) [Nontrivial X] : ¬ @ComesFromMetric X ⊤ := by
  intro hm
  have h := (exercise_2_5_4_trivial_corrected X).mp (@metricForcesHausdorff X ⊤ hm)
  obtain ⟨x,y,hne⟩ := exists_pair_ne X
  exact hne (h.elim x y)

abbrev NontrivialIndiscreteNonmetric := exercise_2_5_1_nonmetric

theorem exercise_2_5_4_counterexample :
    ¬ @Hausdorff Bool ⊤ ∧ ∃ u : ℕ → Bool,
      @TopologicalLimit Bool ⊤ 1 u true ∧ @TopologicalLimit Bool ⊤ 1 u false := by
  have ht (x : Bool) : @TopologicalLimit Bool ⊤ 1 (fun _ => true) x := by
    intro V hv
    rw [trivialOpen hv]
    exact ⟨1, by simp, fun _ _ => mem_univ _⟩
  exact ⟨fun h => (show true ≠ false by decide) ((exercise_2_5_4_trivial_corrected _).mp h |>.elim true false),
    _, ht true, ht false⟩

abbrev TrivialLimitsNotUnique := exercise_2_5_4_counterexample
abbrev p049_l25 := exercise_2_5_4_counterexample
abbrev TopologicalUniquenessFailure := p049_l25
abbrev p049_l06 := exercise_2_5_1_nonmetric
abbrev NonmetricTopologiesExist := p049_l06

theorem exercise_2_5_10_counterexample : ¬ @TopologicallyClosed Bool ⊤ {true} := by
  intro hc
  have he := trivialOpen (x := false) (V := ({true} : Set Bool)ᶜ) ⟨hc, by simp⟩
  have hm : true ∈ ({true} : Set Bool)ᶜ := he.symm ▸ mem_univ true
  simp at hm

abbrev TrivialSingletonNotClosed := exercise_2_5_10_counterexample

end

end Tao.Analysis2.Chapter02
