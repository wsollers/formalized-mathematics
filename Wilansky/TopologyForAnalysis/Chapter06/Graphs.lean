import Wilansky.TopologyForAnalysis.Chapter06.Separation
import Wilansky.TopologyForAnalysis.Chapter05.CompactFilters
import Wilansky.TopologyForAnalysis.Chapter03.Nets

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Topology Filter Function TopologicalSpace
universe u v
variable {X : Type u} {Y : Type v} [t : TopologicalSpace X] [s : TopologicalSpace Y] {f : X → Y}

def example_6_7_1_def (I X : Type*) := {v : I → X | ∀ i j, v i = v j}
abbrev PowerDiagonal := example_6_7_1_def
theorem example_6_7_1 : IsClosed (diagonal X) ↔ T2Space X := t2_iff_isClosed_diagonal.symm
abbrev ClosedDiagonalCriterion := @example_6_7_1
def p135_l44 (f : X → Y) := {p : X × Y | p.2 = f p.1}
abbrev Graph := @p135_l44
def p135_l45 (f : X → Y) := IsClosed (Graph f)
abbrev ClosedGraph := @p135_l45
theorem p135_l47 : ClosedGraph (@id X) ↔ T2Space X := by
  have same : Graph (@id X) = diagonal X := by ext; exact eq_comm
  rw [ClosedGraph,p135_l45,same,example_6_7_1]
abbrev IdentityClosedGraphCriterion := @p135_l47
theorem example_6_7_2 : ClosedGraph f ↔
    ∀ (D : Type (max u v)) [Preorder D] [IsDirectedOrder D] [Nonempty D] (a : D → X) (x : X) (y : Y),
      Tendsto a atTop (𝓝 x) → Tendsto (f ∘ a) atTop (𝓝 y) → y = f x := by
  constructor
  · intro closed D _ _ _ a x y left right
    change (x,y) ∈ Graph f
    exact IsClosed.mem_of_tendsto closed (left.prodMk_nhds right) (Eventually.of_forall fun _ => rfl)
  intro test
  apply closure_subset_iff_isClosed.mp
  rintro ⟨x,y⟩ adherent
  obtain ⟨D,order,directed,inhabited,pair,member,limit⟩ :=
    (Chapter03.theorem_3_4_2 _ _).mp adherent
  apply test D (Prod.fst ∘ pair) x y limit.fst_nhds
  exact limit.snd_nhds.congr' (Eventually.of_forall fun i => member i)
abbrev ClosedGraphByNets := @example_6_7_2

theorem problem_6_7_2 (A B : Set X) : Disjoint A B ↔ Disjoint (A ×ˢ B) (diagonal X) := by
  simp only [Set.disjoint_left]
  constructor
  · rintro apart ⟨x,y⟩ ⟨first,second⟩ (rfl : x = y)
    exact apart first second
  exact fun apart x first second => apart (a := (x,x)) ⟨first,second⟩ rfl
abbrev DisjointByDiagonal := @problem_6_7_2
theorem problem_6_7_4 : ClosedGraph (fun x : ℝ => if x = 0 then 2 else x⁻¹) := by
  have same : Graph (fun x : ℝ => if x = 0 then 2 else x⁻¹) = {(0,2)} ∪ hyperbola := by
    ext ⟨x,y⟩
    by_cases zero : x = 0
    · simp [Graph,p135_l44,hyperbola,zero]
    simp [Graph,p135_l44,hyperbola,zero]
    constructor
    · rintro rfl
      exact mul_inv_cancel₀ zero
    exact fun h => mul_left_cancel₀ zero (h.trans (mul_inv_cancel₀ zero).symm)
  rw [ClosedGraph,p135_l45,same]
  exact isClosed_singleton.union p121_l13.1
abbrev ReciprocalWithExceptionalValueClosedGraph := problem_6_7_4
theorem problem_6_7_5 (regular : Continuous f) : Chapter04.Retract (Graph f) :=
  ⟨fun p => ⟨(p.1,f p.1),rfl⟩,(continuous_fst.prodMk (regular.comp continuous_fst)).subtype_mk _,
    fun p => Subtype.ext (Prod.ext rfl (Eq.symm p.property))⟩
abbrev ContinuousGraphRetract := @problem_6_7_5
theorem problem_6_7_6 [T2Space Y] (regular : Continuous f) : ClosedGraph f :=
  isClosed_eq continuous_snd (regular.comp continuous_fst)
abbrev HausdorffTargetClosedGraph := @problem_6_7_6
theorem problem_6_7_7 (e : X ≃ Y) (closed : ClosedGraph e) : ClosedGraph e.symm := by
  have same : Graph e.symm = Prod.swap ⁻¹' Graph e := by
    ext p
    exact e.eq_symm_apply.trans eq_comm
  rw [ClosedGraph,p135_l45,same]
  exact IsClosed.preimage continuous_swap closed
abbrev InverseClosedGraph := @problem_6_7_7
theorem problem_6_7_8 [T2Space X] : IsClosed (diagonal X) := isClosed_diagonal
abbrev HausdorffDiagonalClosed := @problem_6_7_8
theorem problem_6_7_9 {x y : X} (limit : y ∈ closure {x}) {V : Set (X × X)}
    (near : V ∈ 𝓝ˢ (diagonal X)) : (x,y) ∈ V := by
  have pulled : (fun a => (a,y)) ⁻¹' V ∈ 𝓝 y :=
    (continuous_id.prodMk continuous_const).continuousAt
      (mem_nhdsSet_iff_forall.mp near (y,y) rfl)
  exact specializes_iff_pure.mp (specializes_iff_mem_closure.mpr limit) pulled
abbrev DiagonalNeighborhoodContainsSpecializations := @problem_6_7_9
theorem problem_6_7_10 : Chapter04.UniqueSequences X ↔ IsSeqClosed (diagonal X) := by
  constructor
  · intro unique pairs point inside limit
    exact unique (Prod.fst ∘ pairs) point.1 point.2 limit.fst_nhds
      (limit.snd_nhds.congr' (Eventually.of_forall fun n => Eq.symm (inside n)))
  intro closed sequence x y first second
  exact closed (fun _ => rfl) (first.prodMk_nhds second)
abbrev UniqueLimitsBySequentialDiagonal := @problem_6_7_10

def problem_6_7_103_def (f : X → Y) := ∀ S : Set X, IsCompact S → IsClosed (f '' S)
abbrev KCFunction := @problem_6_7_103_def
theorem problem_6_7_103_a (closed : ClosedGraph f) : KCFunction f := by
  intro S compact
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp compact
  let includePair : S × Y → X × Y := fun p => (p.1.val,p.2)
  have same : f '' S = Prod.snd '' (includePair ⁻¹' Graph f) := by
    ext y
    constructor
    · rintro ⟨x,inside,rfl⟩; exact ⟨(⟨x,inside⟩,f x),rfl,rfl⟩
    rintro ⟨⟨x,y⟩,member,rfl⟩
    exact ⟨x.val,x.property,Eq.symm member⟩
  rw [same]
  change IsClosed (Graph f) at closed
  exact isClosedMap_snd_of_compactSpace _ (closed.preimage (by unfold includePair; fun_prop))
abbrev ClosedGraphMapsCompactSetsToClosedSets := @problem_6_7_103_a
theorem problem_6_7_103_b [T2Space Y] (regular : Continuous f) : KCFunction f :=
  problem_6_7_103_a (problem_6_7_6 regular)
abbrev ContinuousKCForHausdorffTarget := @problem_6_7_103_b
theorem problem_6_7_103_c [T2Space X] : Chapter05.CompactSetsClosed X := by
  intro S compact
  simpa using problem_6_7_103_b continuous_id S compact
abbrev IdentityKCInHausdorffSpace := @problem_6_7_103_c
theorem problem_6_7_104 (kc : Chapter05.CompactSetsClosed X) (failure : ¬ T2Space X) :
    KCFunction (@id X) ∧ ¬ ClosedGraph (@id X) :=
  ⟨fun S compact => by simpa using kc S compact,mt p135_l47.mp failure⟩
abbrev KCWithoutClosedGraph := @problem_6_7_104

theorem problem_6_7_112_a {t' : TopologicalSpace X} {s' : TopologicalSpace Y}
    (first : t' ≤ t) (second : s' ≤ s) (closed : @ClosedGraph X Y t s f) :
    @ClosedGraph X Y t' s' f := by
  change IsClosed[@instTopologicalSpaceProd X Y t s] (Graph f) at closed
  exact closed.mono (problem_6_4_2 first second)
abbrev RefinementPreservesClosedGraph := @problem_6_7_112_a
theorem problem_6_7_112_b [sep : T2Space Y] {t' : TopologicalSpace X} {s' : TopologicalSpace Y}
    (first : t' ≤ t) (second : s' ≤ s) (regular : Continuous[t,s] f) :
    @ClosedGraph X Y t' s' f :=
  @problem_6_7_112_a X Y t s f t' s' first second (@problem_6_7_6 X Y t s f sep regular)
abbrev CoarserContinuitySufficesForClosedGraph := @problem_6_7_112_b
theorem problem_6_7_113_a (a b : TopologicalSpace X) (separates : @T2Space X (a ⊔ b)) :
    @ClosedGraph X X a b id :=
  @problem_6_7_112_a X X (a ⊔ b) (a ⊔ b) id a b le_sup_left le_sup_right
    ((@p135_l47 X (a ⊔ b)).mpr separates)
abbrev HausdorffInfImpliesClosedIdentityGraph := @problem_6_7_113_a
theorem problem_6_7_113_b (a b : TopologicalSpace X) (closed : @ClosedGraph X X a b id) :
    @T2Space X (a ⊓ b) :=
  (@p135_l47 X (a ⊓ b)).mp
    (@problem_6_7_112_a X X a b id (a ⊓ b) (a ⊓ b) inf_le_left inf_le_right closed)
abbrev ClosedIdentityGraphImpliesHausdorffSup := @problem_6_7_113_b
theorem problem_6_7_116 [T2Space Y] {g : X → Y} (first : Continuous f) (second : Continuous g) :
    IsClosed {x | f x = g x} := isClosed_diagonal.preimage (first.prodMk second)
abbrev EqualizerByDiagonalPullback := @problem_6_7_116

def graphEquiv (f : X → Y) : X ≃ Graph f where
  toFun x := ⟨(x,f x),rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (Eq.symm p.property))
theorem problem_6_7_119 [T2Space X] (compact : IsCompact (Graph f)) : Continuous f := by
  haveI : CompactSpace (Graph f) := isCompact_iff_compactSpace.mp compact
  have projection : Continuous (graphEquiv f).symm := continuous_fst.comp continuous_subtype_val
  let e := (problem_6_5_5 (theorem_6_5_3 projection (graphEquiv f).symm.surjective)
    (graphEquiv f).symm.injective).homeomorph (graphEquiv f).symm
  have same : f = Prod.snd ∘ Subtype.val ∘ e.symm := by
    funext x
    have first : (e.symm x).val.1 = x := e.apply_symm_apply x
    exact (congrArg f first).symm.trans (Eq.symm (e.symm x).property)
  rw [same]
  exact continuous_snd.comp (continuous_subtype_val.comp e.symm.continuous)
abbrev CompactGraphForcesContinuity := @problem_6_7_119
def problem_6_7_120 (f : X → Y) :
    @Homeomorph X (Graph f) (t ⊓ WeakBy f) inferInstance := by
  refine @Homeomorph.mk X (Graph f) (t ⊓ WeakBy f) _ (graphEquiv f) ?_ ?_
  · apply continuous_induced_rng.mpr
    exact (@continuous_prodMk X X Y (t ⊓ WeakBy f) t s id f).mpr
      ⟨continuous_id_of_le inf_le_left,continuous_iff_le_induced.mpr inf_le_right⟩
  apply continuous_inf_rng.mpr
  refine ⟨continuous_fst.comp continuous_subtype_val,?_⟩
  apply continuous_induced_rng.mpr
  have same : f ∘ (graphEquiv f).invFun = Prod.snd ∘ Subtype.val := funext fun p => Eq.symm p.property
  rw [same]
  exact continuous_snd.comp continuous_subtype_val
abbrev GraphAsSupOfSourceAndWeakTopology := @problem_6_7_120
theorem problem_6_7_208 (regular : Continuous f) : IsOpenMap (fun p : Graph f => p.val.1) := by
  let e : X ≃ₜ Graph f := { graphEquiv f with
    continuous_toFun := (continuous_id.prodMk regular).subtype_mk _
    continuous_invFun := continuous_fst.comp continuous_subtype_val }
  exact e.symm.isOpenMap
abbrev ContinuousGraphProjectionOpen := @problem_6_7_208

end Wilansky.TopologyForAnalysis.Chapter06
