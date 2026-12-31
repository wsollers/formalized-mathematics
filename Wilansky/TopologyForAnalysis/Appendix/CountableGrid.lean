import Wilansky.TopologyForAnalysis.Appendix.RealcompactTraces

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter08
open scoped Function

namespace CountableGrid

-- Use a one-point Lindelöf extension in both directions. Unlike compact
-- levels, these levels allow unbounded tests on any countable selection.
inductive Axis (I : Type)
  | far
  | atIndex (i : I)

open Axis
variable {I : Type}

instance : TopologicalSpace (Axis I) where
  IsOpen U := far ∈ U → {i | atIndex i ∉ U}.Countable
  isOpen_univ _ := by simp
  isOpen_inter _ _ a b hit := ((a hit.1).union (b hit.2)).mono fun _ miss =>
    or_iff_not_imp_left.mpr fun left right => miss ⟨not_not.mp left,right⟩
  isOpen_sUnion _ opened := by
    rintro ⟨U,member,hit⟩
    exact (opened U member hit).mono fun _ miss inside => miss (subset_sUnion_of_mem member inside)

instance : T1Space (Axis I) := by
  constructor
  intro x
  apply isOpen_compl_iff.mp
  intro outside
  cases x with
  | far => exact (outside rfl).elim
  | atIndex i =>
    exact (countable_singleton i).mono fun _ h => atIndex.inj (not_not.mp h)

private theorem isolated (i : I) : IsOpen ({atIndex i} : Set (Axis I)) := by
  intro hit
  cases hit

instance : CompletelyRegularSpace (Axis I) := by
  apply CompletelyRegularSpace.of_isTopologicalBasis_clopens
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ both => both.2)
  rintro (_ | i) U hit opened
  · have closed : IsClosed U := isOpen_compl_iff.mp (fun miss => (miss hit).elim)
    exact ⟨U,⟨closed,opened⟩,hit,Subset.rfl⟩
  exact ⟨_,⟨isClosed_singleton,isolated i⟩,rfl,singleton_subset_iff.mpr hit⟩

instance : T35Space (Axis I) := ⟨⟩

private theorem exceptions (f : C(Axis I,ℝ)) : {i | f (atIndex i) ≠ f far}.Countable := by
  obtain ⟨U,opened,equal⟩ := isGδ_iff_eq_iInter_nat.mp (IsGδ.singleton (f far))
  have all : f far ∈ ⋂ n, U n := by rw [← equal]; exact rfl
  have small (n) : {i | f (atIndex i) ∉ U n}.Countable :=
    ((opened n).preimage f.continuous) (mem_iInter.mp all n)
  apply (countable_iUnion small).mono
  intro i different
  by_contra miss
  exact different (equal.ge (mem_iInter.mpr fun n =>
    Classical.byContradiction fun absent => miss (mem_iUnion.mpr ⟨n,absent⟩)))

private theorem finiteProjection {X : Type} [TopologicalSpace X] [T35Space X]
    {A : Set X} (bounded : Pseudobounded A) {f : X → Axis I} (cont : Continuous f) :
    (f '' A).Finite := by
  let B := {i | atIndex i ∈ f '' A}
  suffices small : B.Finite by
    apply ((small.image atIndex).insert far).subset
    rintro (_ | i) hit
    · exact .inl rfl
    exact .inr ⟨i,hit,rfl⟩
  by_contra infinite
  let select := Set.Infinite.natEmbedding B infinite
  let d (n : ℕ) := (select n).val
  have distinct : Function.Injective d := Subtype.val_injective.comp select.injective
  choose x inside value using fun n => (show atIndex (d n) ∈ f '' A from (select n).property)
  let V (n : ℕ) := ({atIndex (d n)} : Set (Axis I))
  have limited : LocallyFinite V := by
    rintro (_ | i)
    · let U := {y : Axis I | ∀ n, y ≠ atIndex (d n)}
      have opened : IsOpen U := by
        intro _
        apply (countable_range d).mono
        intro i miss
        exact Classical.byContradiction fun outside => miss fun n eq =>
          outside ⟨n,(atIndex.inj eq).symm⟩
      refine ⟨U,opened.mem_nhds (fun _ eq => by cases eq),finite_empty.subset ?_⟩
      rintro n ⟨y,eq,hit⟩
      exact (hit n eq).elim
    refine ⟨_,(isolated i).mem_nhds rfl,((finite_singleton i).preimage distinct.injOn).subset ?_⟩
    rintro n ⟨y,eq,hit⟩
    exact atIndex.inj ((show y = atIndex (d n) from eq).symm.trans hit)
  exact noBoundedPatches bounded (limited.preimage_continuous cont)
    (fun n => (isolated (d n)).preimage cont)
    (fun i j ne => disjoint_left.mpr fun y a b =>
      ne (distinct (atIndex.inj ((show f y = atIndex (d i) from a).symm.trans b)))) value inside

abbrev Index := ℝ → ℝ
def space := ({(far,far)} : Set (Axis ℝ × Axis Index))ᶜ

theorem ns : NSSpace (↥space) := by
  refine ⟨inferInstance,fun A _ bounded => Set.Finite.isCompact ?_⟩
  have first := finiteProjection bounded (continuous_fst.comp continuous_subtype_val)
  have second := finiteProjection bounded (continuous_snd.comp continuous_subtype_val)
  apply ((first.prod second).preimage Subtype.val_injective.injOn).subset
  exact fun x hit => ⟨mem_image_of_mem _ hit,mem_image_of_mem _ hit⟩

def vertical (i : ℝ) (j : Axis Index) : space :=
  ⟨(atIndex i,j),fun eq => by
    have h : atIndex i = far := congrArg Prod.fst
      (show (atIndex i,j) = (far,far) from eq)
    cases h⟩

def horizontal (j : Index) (i : Axis ℝ) : space :=
  ⟨(i,atIndex j),fun eq => by
    have h : atIndex j = far := congrArg Prod.snd
      (show (i,atIndex j) = (far,far) from eq)
    cases h⟩

def edge (i : ℝ) := vertical i far

-- Choose one column avoiding every row's exceptions: its i-th coordinate
-- avoids the countably many i-th coordinates forbidden by row i.
private theorem stable (f : C(↥space,ℝ)) : ∃ b, {i | f (edge i) ≠ b}.Countable := by
  let row (i : ℝ) : C(Axis Index,ℝ) :=
    f.comp ⟨vertical i,(continuous_const.prodMk continuous_id).subtype_mk _⟩
  have avoid (i : ℝ) : ∃ x : ℝ, x ∉ (fun j : Index => j i) '' {j | row i (atIndex j) ≠ row i far} :=
    (ne_univ_iff_exists_notMem _).mp fun eq =>
      (show ¬ (univ : Set ℝ).Countable from not_countable_univ)
        (eq ▸ (exceptions (row i)).image (fun j => j i))
  choose j good using avoid
  let column : C(Axis ℝ,ℝ) :=
    f.comp ⟨horizontal j,(continuous_id.prodMk continuous_const).subtype_mk _⟩
  refine ⟨column far,(exceptions column).mono ?_⟩
  intro i different
  change column (atIndex i) ≠ column far
  intro same
  exact good i ⟨j,fun equal => different (equal.symm.trans same),rfl⟩

theorem notReal : ¬ Realcompact (↥space) := by
  intro real
  obtain ⟨z,near,outside⟩ := newEdgePoint edge (fun i =>
    ⟨_,(isolated i).preimage (continuous_fst.comp continuous_subtype_val),rfl,
      fun _ h => atIndex.inj h⟩) stable
  have closed : IsClosed (range edge) := by
    have same : range edge = {p : space | p.val.2 = far} := by
      ext p
      constructor
      · rintro ⟨i,rfl⟩; rfl
      intro second
      rcases p with ⟨⟨_ | i,t⟩,valid⟩
      · exact (valid (Prod.ext rfl second)).elim
      exact ⟨i,Subtype.ext (Prod.ext rfl (Eq.symm second))⟩
    rw [same]
    exact isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
  obtain ⟨x,eq⟩ := (show Upsilon (↥space) = range eta from real).le z.property
  have equal : upsilonMap x = z := Subtype.ext eq
  rw [← equal,range_comp] at near
  have hit : x ∈ closure (range edge) := by
    rw [upsilonEmbedding.closure_eq_preimage_closure_image]
    exact near
  obtain ⟨i,rfl⟩ := closed.closure_subset hit
  exact outside ⟨i,equal⟩

end CountableGrid

theorem p374_l76 : ∃ (X : Type) (_ : TopologicalSpace X), NSSpace X ∧ ¬ Realcompact X :=
  ⟨↥CountableGrid.space,inferInstance,CountableGrid.ns,CountableGrid.notReal⟩
abbrev ClosedPseudoboundedSetsCompactWithoutRealcompactness := p374_l76

end Wilansky.TopologyForAnalysis.Appendix
