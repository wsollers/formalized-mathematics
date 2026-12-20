import Trench.IntroductionToRealAnalysis.Chapter01.SetOperations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Bounded

/-! §1.3. Neighborhood tests and boundary calculus. -/

namespace Trench.IntroductionToRealAnalysis.Chapter01

noncomputable section
open Set Filter Topology

def p030_l48 (a b : EReal) : Set ℝ := {x | a < (x : EReal) ∧ (x : EReal) < b}

abbrev ExtendedOpenInterval := p030_l48

theorem p030_l51 (a b : ℝ) :
    ExtendedOpenInterval a b = Ioo a b ∧ ExtendedOpenInterval a ⊤ = Ioi a ∧
    ExtendedOpenInterval ⊥ b = Iio b ∧ ExtendedOpenInterval ⊥ ⊤ = univ := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext x <;>
    simp [ExtendedOpenInterval,p030_l48,EReal.coe_lt_coe_iff]

abbrev RaysFromInfiniteEndpoints := p030_l51

theorem definition_1_3_2 (S : Set ℝ) (x : ℝ) :
    (S ∈ 𝓝 x ↔ ∃ ε > 0, Ioo (x-ε) (x+ε) ⊆ S) ∧
    (x ∈ interior S ↔ S ∈ 𝓝 x) ∧ (IsOpen S ↔ interior S = S) ∧
    (IsClosed S ↔ IsOpen Sᶜ) := by
  refine ⟨?_,mem_interior_iff_mem_nhds,interior_eq_iff_isOpen.symm,isOpen_compl_iff.symm⟩
  simp only [Metric.mem_nhds_iff,Real.ball_eq_Ioo]

abbrev NeighborhoodAndOpenness := definition_1_3_2

theorem p031_l16 (a b : EReal) : IsOpen (ExtendedOpenInterval a b) :=
  (isOpen_Ioo : IsOpen (Ioo a b)).preimage continuous_coe_real_ereal

abbrev OpenWithInfiniteEndpoints := p031_l16

theorem example_1_3_4 (a b x ε : ℝ) :
    IsOpen (Ioo a b) ∧
    (ε ≤ min (x-a) (b-x) → Ioo (x-ε) (x+ε) ⊆ Ioo a b) ∧
    IsClopen (univ : Set ℝ) ∧ IsClopen (∅ : Set ℝ) := by
  refine ⟨isOpen_Ioo, ?_,isClopen_univ,isClopen_empty⟩
  intro h y hy
  obtain ⟨l,u⟩ := le_min_iff.mp h
  exact ⟨by linarith [hy.1],by linarith [hy.2]⟩

abbrev InteriorRadius := example_1_3_4

theorem p031_l24 (x : ℝ) (S : Set ℝ) :
    S ∈ 𝓝[≠] x ↔ ∃ ε > 0, {y | 0 < |y-x| ∧ |y-x| < ε} ⊆ S := by
  rw [Metric.mem_nhdsWithin_iff]
  have e (ε : ℝ) : Metric.ball x ε ∩ {x}ᶜ = {y | 0 < |y-x| ∧ |y-x| < ε} := by
    ext y; simp [Real.dist_eq, abs_pos, sub_ne_zero, and_comm]
  simp only [e]

abbrev PuncturedNeighborhood := p031_l24

theorem p031_l26 (x ε : ℝ) (he : 0 < ε) :
    {y | 0 < |y-x| ∧ |y-x| < ε} ∈ 𝓝[≠] x :=
  (p031_l24 ..).mpr ⟨ε,he,Subset.rfl⟩

abbrev DeletedBall := p031_l26

theorem theorem_1_3_3_a {ι : Type*} (U : ι → Set ℝ) (h : ∀ i, IsOpen (U i)) :
    IsOpen (⋃ i, U i) := isOpen_iUnion h

abbrev OpenUnion := @theorem_1_3_3_a

theorem theorem_1_3_3_b {ι : Type*} (F : ι → Set ℝ) (h : ∀ i, IsClosed (F i)) :
    IsClosed (⋂ i, F i) := isClosed_iInter h

abbrev ClosedIntersection := @theorem_1_3_3_b

theorem example_1_3_5 (a b : ℝ) (h : a < b) :
    IsClosed (Icc a b) ∧ (Icc a b)ᶜ = Iio a ∪ Ioi b ∧
    ¬IsOpen (Ico a b) ∧ ¬IsClosed (Ico a b) ∧ ¬IsOpen (Ioc a b) ∧
    ¬IsClosed (Ioc a b) ∧ IsClosed (Ici a) ∧ IsClosed (Iic a) ∧
    (Ici a)ᶜ = Iio a ∧ (Iic a)ᶜ = Ioi a := by
  refine ⟨isClosed_Icc,?_,?_,?_,?_,?_,isClosed_Ici,isClosed_Iic,compl_Ici,compl_Iic⟩
  · ext y; simp only [mem_compl_iff,mem_Icc,mem_union,mem_Iio,mem_Ioi]; grind
  · intro o
    have ha := o.mem_nhds (show a ∈ Ico a b from ⟨le_rfl,h⟩)
    exact lt_irrefl _ (Ico_mem_nhds_iff.mp ha).1
  · intro c
    have hb : b ∈ closure (Ico a b) := by rw [closure_Ico h.ne]; exact ⟨h.le,le_rfl⟩
    rw [c.closure_eq] at hb
    exact lt_irrefl _ hb.2
  · intro o
    have hb := o.mem_nhds (show b ∈ Ioc a b from ⟨h,le_rfl⟩)
    exact lt_irrefl _ (Ioc_mem_nhds_iff.mp hb).2
  · intro c
    have ha : a ∈ closure (Ioc a b) := by rw [closure_Ioc h.ne]; exact ⟨le_rfl,h.le⟩
    rw [c.closure_eq] at ha
    exact lt_irrefl _ ha.1

abbrev IntervalClassification := example_1_3_5

theorem example_1_3_6 {ι : Type*} (a b : ι → ℝ) (S : Set ℝ) :
    IsOpen (⋃ i, Ioo (a i) (b i)) ∧ IsClosed (⋂ i, Icc (a i) (b i)) ∧
    (IsOpen S ↔ S = ⋃ p : {p : ℝ × ℝ // Ioo p.1 p.2 ⊆ S}, Ioo p.val.1 p.val.2) := by
  refine ⟨isOpen_iUnion fun _ => isOpen_Ioo,isClosed_iInter fun _ => isClosed_Icc,?_⟩
  constructor
  · intro h
    apply Subset.antisymm _ (iUnion_subset fun p => p.property)
    intro x hx
    obtain ⟨l,u,mem,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h.mem_nhds hx)
    exact mem_iUnion.mpr ⟨⟨(l,u),sub⟩,mem⟩
  · intro h
    rw [h]
    exact isOpen_iUnion fun _ => isOpen_Ioo

abbrev IntervalBasis := @example_1_3_6

theorem definition_1_3_4_a (S : Set ℝ) (x : ℝ) :
    x ∈ derivedSet S ↔ ∀ U ∈ 𝓝 x, ∃ y ∈ U ∩ S, y ≠ x :=
  accPt_iff_nhds

abbrev LimitPointTest := definition_1_3_4_a

theorem definition_1_3_4_b (S : Set ℝ) (x : ℝ) :
    (x ∈ frontier S ↔ ∀ U ∈ 𝓝 x, (U ∩ S).Nonempty ∧ (U ∩ Sᶜ).Nonempty) ∧
    closure S = S ∪ frontier S := by
  refine ⟨?_,closure_eq_self_union_frontier S⟩
  rw [frontier_eq_closure_inter_closure,mem_inter_iff,mem_closure_iff_nhds,mem_closure_iff_nhds]
  exact ⟨fun h U hu => ⟨h.1 U hu,h.2 U hu⟩, fun h =>
    ⟨fun U hu => (h U hu).1,fun U hu => (h U hu).2⟩⟩

abbrev BoundaryAndClosure := definition_1_3_4_b

def isolated (S : Set ℝ) := S \ derivedSet S

theorem definition_1_3_4_c (S : Set ℝ) (x : ℝ) :
    x ∈ isolated S ↔ x ∈ S ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U ∩ S, y = x := by
  simp only [isolated,Set.mem_sdiff,definition_1_3_4_a]
  push Not
  <;> rfl

abbrev IsolatedTest := definition_1_3_4_c

abbrev definition_1_3_4_d (S : Set ℝ) := interior Sᶜ

abbrev Exterior := definition_1_3_4_d

theorem corollary_1_3_6 (S : Set ℝ) : IsClosed S ↔ derivedSet S ⊆ S :=
  isClosed_iff_derivedSet_subset S

abbrev ClosedContainsLimits := corollary_1_3_6

theorem theorem_1_3_5 (S : Set ℝ) : IsClosed S ↔ ∀ x ∈ Sᶜ, x ∉ derivedSet S := by
  rw [corollary_1_3_6]
  exact ⟨fun h _ hx hd => hx (h hd),fun h x hd => Classical.byContradiction fun hx => h x hx hd⟩

abbrev NoOutsideLimit := theorem_1_3_5

theorem p033_l66 (S : Set ℝ) :
    (derivedSet S = ∅ → IsClosed S) ∧ (S.Finite → IsClosed S ∧ derivedSet S = ∅) :=
  ⟨fun h => (corollary_1_3_6 S).mpr (by simp [h]),fun h =>
    ⟨h.isClosed,eq_empty_of_forall_notMem fun _ hx => Set.Infinite.of_accPt hx h⟩⟩

abbrev ClosedWithoutLimits := p033_l66

theorem p033_l68 (S : Set ℝ) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x-y|) :
    derivedSet S = ∅ ∧ IsClosed S := by
  suffices e : derivedSet S = ∅ from ⟨e,(p033_l66 S).1 e⟩
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨a,⟨ha,haS⟩,hne⟩ := (definition_1_3_4_a S x).mp hx _
    (Metric.ball_mem_nhds x (half_pos hδ))
  have hn : (Metric.ball x (δ/2) ∩ {a}ᶜ) ∈ 𝓝 x :=
    inter_mem (Metric.ball_mem_nhds _ (half_pos hδ)) (isOpen_compl_singleton.mem_nhds hne.symm)
  obtain ⟨b,⟨⟨hb,ne⟩,hbS⟩,_⟩ := (definition_1_3_4_a S x).mp hx _ hn
  have d := h b hbS a haS ne
  rw [← Real.dist_eq] at d
  linarith [dist_triangle b x a,Metric.mem_ball.mp ha,Metric.mem_ball.mp hb,dist_comm x a]

abbrev UniformlySeparatedClosed := p033_l68

theorem exercise_1_3_8_a {ι : Type*} [Finite ι] (U : ι → Set ℝ) (h : ∀ i, IsOpen (U i)) :
    IsOpen (⋂ i, U i) := isOpen_iInter_of_finite h

abbrev FiniteOpenIntersection := @exercise_1_3_8_a

theorem exercise_1_3_8_b :
    ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ ¬ IsOpen (⋂ n, U n) := by
  let U (n : ℕ) := Metric.ball (0 : ℝ) (1/((n : ℝ)+1))
  have h : (⋂ n, U n) = {0} := by
    ext x
    rw [mem_iInter,mem_singleton_iff]
    constructor
    · intro hx
      by_contra e
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (dist_pos.mpr e)
      exact hn.asymm (Metric.mem_ball.mp (hx n))
    · rintro rfl n
      exact Metric.mem_ball_self (by positivity)
  exact ⟨U,fun _ => Metric.isOpen_ball,by rw [h]; exact not_isOpen_singleton _⟩

abbrev ShrinkingOpenIntersection := exercise_1_3_8_b

theorem exercise_1_3_9_a {ι : Type*} [Finite ι] (U : ι → Set ℝ) (h : ∀ i, IsClosed (U i)) :
    IsClosed (⋃ i, U i) := isClosed_iUnion_of_finite h

abbrev FiniteClosedUnion := @exercise_1_3_9_a

theorem exercise_1_3_9_b :
    ∃ U : ℕ → Set ℝ, (∀ n, IsClosed (U n)) ∧ ¬ IsClosed (⋃ n, U n) := by
  obtain ⟨U,h,bad⟩ := exercise_1_3_8_b
  refine ⟨fun n => (U n)ᶜ, fun n => (h n).isClosed_compl,fun g => bad ?_⟩
  simpa [compl_iUnion] using g.isOpen_compl

abbrev ExpandingClosedUnion := exercise_1_3_9_b

theorem exercise_1_3_10_a (x : ℝ) (U V : Set ℝ) (h : U ∈ 𝓝 x) (hu : U ⊆ V) :
    V ∈ 𝓝 x := mem_of_superset h hu

abbrev NeighborhoodUpward := exercise_1_3_10_a

theorem exercise_1_3_10_b {ι : Type*} [Finite ι] (x : ℝ) (U : ι → Set ℝ)
    (h : ∀ i, U i ∈ 𝓝 x) : (⋂ i, U i) ∈ 𝓝 x := Filter.iInter_mem.mpr h

abbrev FiniteNeighborhoodIntersection := @exercise_1_3_10_b

theorem interior_limit (S : Set ℝ) : interior S ⊆ derivedSet S := by
  intro x hx
  apply (definition_1_3_4_a ..).mpr
  intro U hu
  obtain ⟨l,u,⟨hl,hu'⟩,hs⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hu (mem_interior_iff_mem_nhds.mp hx))
  obtain ⟨y,hy,hxy⟩ := exists_between hl
  exact ⟨y,hs ⟨hy,hxy.trans hu'⟩,hxy.ne⟩

theorem open_limits {S : Set ℝ} (h : IsOpen S) : derivedSet S = closure S := by
  have hs := interior_limit S
  rw [h.interior_eq] at hs
  rw [closure_eq_self_union_derivedSet,union_eq_self_of_subset_left hs]

theorem exercise_1_3_12 (S : Set ℝ) (x : ℝ) (h : x ∈ derivedSet S) :
    x ∈ interior S ∨ x ∈ frontier S := by
  have hx := derivedSet_subset_closure S h
  rw [closure_eq_interior_union_frontier] at hx
  exact hx

abbrev LimitDichotomy := exercise_1_3_12

theorem exercise_1_3_13 (S : Set ℝ) : isolated S ⊆ frontier Sᶜ := by
  rw [frontier_compl]
  exact fun _ h => ⟨subset_closure h.1, fun hx => h.2 (interior_limit S hx)⟩

abbrev IsolatedOnOppositeBoundary := exercise_1_3_13

theorem exercise_1_3_14_a (S : Set ℝ) : frontier S ⊆ derivedSet S ∪ isolated S := by
  intro x hx
  have h := frontier_subset_closure hx
  rw [closure_eq_self_union_derivedSet] at h
  simp only [mem_union,isolated,Set.mem_sdiff] at *
  tauto

abbrev BoundaryDichotomy := exercise_1_3_14_a

theorem exercise_1_3_14_b (S : Set ℝ) : IsClosed S ↔ S = closure S :=
  closure_eq_iff_isClosed.symm.trans eq_comm

abbrev FixedByClosure := exercise_1_3_14_b

theorem exercise_1_3_16_a (S : Set ℝ) (b : ℝ) (h : IsLUB S b) : b ∈ frontier S := by
  refine ⟨h.mem_closure h.nonempty,fun hi => ?_⟩
  have m := interior_mono (show S ⊆ Iic b from fun _ hx => h.1 hx) hi
  rw [interior_Iic] at m
  exact lt_irrefl _ (show (_ : ℝ) < _ from m)

abbrev UpperBoundOnBoundary := exercise_1_3_16_a

theorem exercise_1_3_16_b (S : Set ℝ) (a : ℝ) (h : IsGLB S a) : a ∈ frontier S := by
  refine ⟨h.mem_closure h.nonempty,fun hi => ?_⟩
  have m := interior_mono (show S ⊆ Ici a from fun _ hx => h.1 hx) hi
  rw [interior_Ici] at m
  exact lt_irrefl _ (show (_ : ℝ) < _ from m)

abbrev LowerBoundOnBoundary := exercise_1_3_16_b

theorem exercise_1_3_17_counterexample :
    IsClosed (∅ : Set ℝ) ∧ BddAbove (∅ : Set ℝ) ∧ BddBelow (∅ : Set ℝ) ∧
    ¬∃ a b : ℝ, IsLeast ∅ a ∧ IsGreatest ∅ b := by
  refine ⟨isClosed_empty,⟨0,fun _ hx => False.elim hx⟩,⟨0,fun _ hx => False.elim hx⟩,?_⟩
  rintro ⟨a,b,ha,_⟩
  exact ha.1

abbrev EmptyClosedBoundedSet := exercise_1_3_17_counterexample

theorem exercise_1_3_17_corrected (S : Set ℝ) (hn : S.Nonempty) (hc : IsClosed S)
    (hl : BddBelow S) (hu : BddAbove S) : IsLeast S (sInf S) ∧ IsGreatest S (sSup S) :=
  ⟨⟨frontier_subset_iff_isClosed.mpr hc (exercise_1_3_16_b S _ (isGLB_csInf hn hl)),
      (isGLB_csInf hn hl).1⟩,
    ⟨frontier_subset_iff_isClosed.mpr hc (exercise_1_3_16_a S _ (isLUB_csSup hn hu)),
      (isLUB_csSup hn hu).1⟩⟩

abbrev CompactRealExtrema := exercise_1_3_17_corrected

theorem exercise_1_3_18 (S : Set ℝ) (hn : S.Nonempty) (h : IsClopen S) : S = univ :=
  (isClopen_iff.mp h).resolve_left hn.ne_empty

abbrev ClopenLine := exercise_1_3_18

theorem exercise_1_3_19_a (S : Set ℝ) : IsClosed (frontier S) := isClosed_frontier
abbrev ClosedBoundary := exercise_1_3_19_a

theorem exercise_1_3_19_b (S : Set ℝ) : IsOpen (interior S) := isOpen_interior
abbrev OpenInterior := exercise_1_3_19_b

theorem exercise_1_3_19_c (S : Set ℝ) : IsOpen (Exterior S) := isOpen_interior
abbrev OpenExterior := exercise_1_3_19_c

theorem exercise_1_3_19_d (S : Set ℝ) : IsClosed (derivedSet S) := isClosed_derivedSet S
abbrev ClosedLimitSet := exercise_1_3_19_d

theorem exercise_1_3_19_e (S : Set ℝ) : closure (closure S) = closure S := closure_closure
abbrev ClosureIdempotence := exercise_1_3_19_e

def p038_l09 (S T : Set ℝ) := S ⊆ T ∧ T ⊆ closure S
abbrev DenseInside := p038_l09

theorem exercise_1_3_22_a (S T : Set ℝ) (h : S ⊆ T) :
    DenseInside S T ↔ ∀ x ∈ T, ∀ U ∈ 𝓝 x, (U ∩ S).Nonempty :=
  ⟨fun hs _ hx => mem_closure_iff_nhds.mp (hs.2 hx),
    fun g => ⟨h,fun x hx => mem_closure_iff_nhds.mpr (g x hx)⟩⟩

abbrev RelativeDensityTest := exercise_1_3_22_a

theorem exercise_1_3_22_b (S : Set ℝ) :
    DenseInside S univ ↔ ∀ a b, a < b → ∃ x ∈ S, a < x ∧ x < b := by
  rw [← definition_1_1_5,dense_iff_closure_eq]
  simp [DenseInside,p038_l09]

abbrev FullLineDensity := exercise_1_3_22_b

theorem exercise_1_3_23_a (S T : Set ℝ) : interior (S ∩ T) = interior S ∩ interior T :=
  interior_inter
abbrev InteriorOfIntersection := exercise_1_3_23_a

theorem exercise_1_3_23_b (S T : Set ℝ) : interior S ∪ interior T ⊆ interior (S ∪ T) :=
  subset_interior_union
abbrev UnionInteriorInclusion := exercise_1_3_23_b

theorem exercise_1_3_24_a (S T : Set ℝ) : frontier (S ∪ T) ⊆ frontier S ∪ frontier T :=
  (frontier_union_subset S T).trans (union_subset_union inter_subset_left inter_subset_right)
abbrev BoundaryOfUnion := exercise_1_3_24_a

theorem exercise_1_3_24_b (S T : Set ℝ) : frontier (S ∩ T) ⊆ frontier S ∪ frontier T :=
  (frontier_inter_subset S T).trans (union_subset_union inter_subset_left inter_subset_right)
abbrev BoundaryOfIntersection := exercise_1_3_24_b

theorem exercise_1_3_24_c (S : Set ℝ) : frontier (closure S) ⊆ frontier S :=
  frontier_closure_subset
abbrev BoundaryOfClosure := exercise_1_3_24_c

theorem exercise_1_3_24_d (S : Set ℝ) : frontier S = frontier Sᶜ := (frontier_compl S).symm
abbrev BoundaryOfComplement := exercise_1_3_24_d

theorem exercise_1_3_24_e (S T : Set ℝ) : frontier (S \ T) ⊆ frontier S ∪ frontier T := by
  simpa only [sdiff_eq, frontier_compl] using exercise_1_3_24_b S Tᶜ
abbrev BoundaryOfDifference := exercise_1_3_24_e

end

end Trench.IntroductionToRealAnalysis.Chapter01
