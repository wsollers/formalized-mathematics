import Wilansky.TopologyForAnalysis.Appendix.RealcompactTraces
import Wilansky.TopologyForAnalysis.Chapter08.LocalProperties
import Wilansky.TopologyForAnalysis.Chapter08.OnePoint
import Wilansky.TopologyForAnalysis.Chapter14.PlankEdges

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace OnePoint Chapter04 Chapter07 Chapter08 Chapter14
open scoped Function

namespace PlankSequences
local instance : LocallyCompactSpace CountableOrdinals := p339_l50.1
local instance : LocallyCompactSpace Plank := p342_l34.2.2

-- Attach one convergent sequence at each point of the closed discrete short edge.
def space : Set (Plank × OnePoint ℕ) := {p | p.2 = ∞ ∨ p.1 ∈ shortEdge}

theorem closed : IsClosed space :=
  (isClosed_singleton.preimage continuous_snd).union (problem_14_6_2.1.preimage continuous_fst)

theorem tychonoff : T35Space (↥space) := by
  haveI : LocallyCompactSpace (↥space) := closed.locallyCompactSpace
  exact @T35Space.mk _ _ inferInstance p157_l11.2

attribute [local instance] tychonoff

def base (p : Plank) : space := ⟨(p,∞),.inl rfl⟩
def ray (n : ℕ) (t : OnePoint ℕ) : space := ⟨(rim n,t),.inr rfl⟩
theorem baseContinuous : Continuous base := (continuous_id.prodMk continuous_const).subtype_mk _
theorem rayContinuous (n : ℕ) : Continuous (ray n) :=
  (continuous_const.prodMk continuous_id).subtype_mk _

def pieces : Option (ℕ × ℕ) → Set (↥space)
  | none => range base
  | Option.some (n,m) => {ray n ↑m}

theorem covered : (∀ i, Pseudocompact (pieces i)) ∧ ⋃ i, pieces i = univ := by
  constructor
  · rintro (_ | ⟨n,m⟩)
    · change Pseudocompact (range base)
      exact problem_4_2_104 (f := Set.rangeFactorization base) p342_l57
        baseContinuous.rangeFactorization rangeFactorization_surjective
    · change Pseudocompact ({ray n ↑m} : Set (↥space))
      exact problem_4_2_103_a
  apply eq_univ_of_forall
  rintro ⟨⟨p,t⟩,valid⟩
  by_cases last : t = ∞
  · exact mem_iUnion.mpr ⟨none,p,Subtype.ext (Prod.ext rfl last.symm)⟩
  have hit : p ∈ shortEdge := Or.resolve_left valid last
  obtain ⟨n,eq⟩ := shortEdgeRange.le hit
  obtain ⟨m,same⟩ := ne_infty_iff_exists.mp last
  subst p
  subst t
  exact mem_iUnion.mpr ⟨Option.some (n,m),rfl⟩

private theorem isolated (n : ℕ) : IsOpen ({(↑n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
  simpa only [image_singleton] using OnePoint.isOpenMap_coe _ (isOpen_discrete {n})

private def index (x : space) := x.val.1.val.1
private theorem indexContinuous : Continuous index :=
  continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))

private theorem escapes {G : Set (↥space)} (opened : IsOpen G) (inside : range base ⊆ G) :
    ¬ Pseudobounded G := by
  intro bounded
  have pick (n : ℕ) : ∃ m : ℕ, ray n ↑m ∈ G :=
    ((((rayContinuous n).tendsto ∞).comp naturalEndpoint).eventually
      (opened.mem_nhds (show ray n ∞ ∈ G from inside (mem_range_self (f := base) (rim n))))).exists
  choose m hit using pick
  let V (n : ℕ) := {x : space | index x = ↑n ∧ x.val.2 = ↑(m n)}
  have openV (n) : IsOpen (V n) :=
    ((isolated n).preimage indexContinuous).inter
      ((isolated (m n)).preimage (continuous_snd.comp continuous_subtype_val))
  have apart : Pairwise (Disjoint on V) := fun _ _ ne => disjoint_left.mpr fun _ a b =>
    ne (OnePoint.coe_injective (a.1.symm.trans b.1))
  have limited : LocallyFinite V := by
    intro x
    by_cases member : x.val.1 ∈ shortEdge
    · obtain ⟨k,eq⟩ := shortEdgeRange.le member
      have same : index x = ↑k := congrArg (fun p : Plank => p.val.1) eq.symm
      refine ⟨_,((isolated k).preimage indexContinuous).mem_nhds (x := x) same,
        (finite_singleton k).subset ?_⟩
      rintro n ⟨y,a,b⟩
      exact OnePoint.coe_injective (a.1.symm.trans (show index y = ↑k from b))
    refine ⟨_,(problem_14_6_2.1.isOpen_compl.preimage
      (continuous_fst.comp continuous_subtype_val)).mem_nhds (x := x) member,
      finite_empty.subset ?_⟩
    rintro n ⟨y,a,b⟩
    have last : y.val.2 = ∞ := Or.resolve_right y.property b
    exact (coe_ne_infty (m n) (a.2.symm.trans last)).elim
  exact noBoundedPatches bounded limited openV apart (x := fun n => ray n ↑(m n))
    (fun _ => ⟨rfl,rfl⟩) hit

theorem fails : ¬ LocallyCompactSpace (↥(Upsilon (↥space))) := by
  intro localCompact
  have bounded : Pseudobounded (range base) := by
    intro f
    rw [← range_comp]
    exact p342_l57 (f.comp ⟨base,baseContinuous⟩)
  let C := closure (eta '' range base)
  have finite : C ⊆ Upsilon (↥space) := (problem_8_6_114 _).mp bounded
  have compact : IsCompact ((Subtype.val : Upsilon (↥space) → Beta (↥space)) ⁻¹' C) := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [image_preimage_eq_inter_range,Subtype.range_coe,inter_eq_self_of_subset_left finite]
    exact isClosed_closure.isCompact
  obtain ⟨K,small,around⟩ := exists_compact_superset compact
  apply escapes (isOpen_interior.preimage (upsilonContinuous (X := ↥space)))
    (fun _ h => around (subset_closure (mem_image_of_mem eta h)))
  exact compactTraceBounded small (fun x h => interior_subset (show upsilonMap x ∈ interior K from h))

end PlankSequences

open PlankSequences in
theorem p367_l71 : ∃ (X : Type 1) (_ : TopologicalSpace X), T35Space X ∧ LocallyCompactSpace X ∧
    (∃ A : Option (ℕ × ℕ) → Set X, (∀ i, Pseudocompact (A i)) ∧ ⋃ i, A i = univ) ∧
    ¬ LocallyCompactSpace (↥(Upsilon X)) := by
  haveI : LocallyCompactSpace CountableOrdinals := p339_l50.1
  haveI : LocallyCompactSpace Plank := p342_l34.2.2
  exact ⟨↥space,inferInstance,PlankSequences.tychonoff,closed.locallyCompactSpace,⟨pieces,covered⟩,fails⟩
abbrev LocallyCompactCountablePseudocompactUnionLosesLocalCompactness := p367_l71

end Wilansky.TopologyForAnalysis.Appendix
