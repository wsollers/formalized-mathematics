import Wilansky.TopologyForAnalysis.Appendix.RealcompactTraces
import Wilansky.TopologyForAnalysis.Chapter14.Plank

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace OnePoint Cardinal Chapter08 Chapter14
open scoped Cardinal Function

namespace DeletedGrid
variable {D : Type} [TopologicalSpace D] [DiscreteTopology D]

def space (D : Type) := ({(∞,∞)} : Set (OnePoint D × OnePoint ℕ))ᶜ

def vertical (d : D) (t : OnePoint ℕ) : space D :=
  ⟨(↑d,t),fun same => coe_ne_infty d (congrArg Prod.fst
    (show ((↑d,t) : OnePoint D × OnePoint ℕ) = (∞,∞) from same))⟩

def level (n : ℕ) (d : OnePoint D) : space D :=
  ⟨(d,↑n),fun same => coe_ne_infty n (congrArg Prod.snd
    (show ((d,↑n) : OnePoint D × OnePoint ℕ) = (∞,∞) from same))⟩

def edge (d : D) := vertical d ∞

private theorem isolated (d : D) : IsOpen ({(↑d : OnePoint D)} : Set (OnePoint D)) := by
  simpa only [image_singleton] using OnePoint.isOpenMap_coe _ (isOpen_discrete {d})

private theorem exceptions (g : C(OnePoint D,ℝ)) : {d : D | g ↑d ≠ g ∞}.Countable := by
  obtain ⟨U,opened,equal⟩ := isGδ_iff_eq_iInter_nat.mp (IsGδ.singleton (g ∞))
  have all : g ∞ ∈ ⋂ n, U n := by rw [← equal]; exact rfl
  have small (n) : {d : D | g ↑d ∉ U n}.Finite :=
    (((p158_l09 _).mp ((opened n).preimage g.continuous)).2
      (mem_iInter.mp all n)).finite_of_discrete
  apply (countable_iUnion fun n => (small n).countable).mono
  intro d different
  by_contra miss
  exact different (equal.ge (mem_iInter.mpr fun n =>
    Classical.byContradiction fun absent => miss (mem_iUnion.mpr ⟨n,absent⟩)))

-- The exceptional sets on the compact levels have countable union.
-- Elsewhere the vertical sequences have exactly the same values.
private theorem stable [Uncountable D] (f : C(↥(space D),ℝ)) :
    ∃ b, {d : D | f (edge d) ≠ b}.Countable := by
  let test (n : ℕ) : C(OnePoint D,ℝ) :=
    f.comp ⟨level n,(continuous_id.prodMk continuous_const).subtype_mk _⟩
  let bad := ⋃ n, {d : D | test n ↑d ≠ test n ∞}
  have small : bad.Countable := countable_iUnion fun n => exceptions (test n)
  obtain ⟨a,good⟩ := (ne_univ_iff_exists_notMem bad).mp
    (fun eq => not_countable_univ (eq ▸ small))
  have converges (d : D) (outside : d ∉ bad) :
      Tendsto (fun n => test n ∞) atTop (𝓝 (f (edge d))) := by
    have cont : Continuous (vertical d) := (continuous_const.prodMk continuous_id).subtype_mk _
    apply (((f.continuous.comp cont).tendsto ∞).comp naturalEndpoint).congr
    intro n
    exact Classical.byContradiction fun different => outside (mem_iUnion.mpr ⟨n,different⟩)
  refine ⟨f (edge a),small.mono fun d different => ?_⟩
  by_contra outside
  exact different (tendsto_nhds_unique (converges d outside) (converges a good))

-- The deleted corner is the only possible accumulation point of
-- successively shorter tails in distinct columns.
private theorem thin {A : Set D} (bounded : Pseudobounded (edge '' A)) : A.Finite := by
  by_contra infinite
  let select := Set.Infinite.natEmbedding A infinite
  let d (n : ℕ) := (select n).val
  have distinct : Function.Injective d := Subtype.val_injective.comp select.injective
  let tail (n : ℕ) := (((↑) : ℕ → OnePoint ℕ) '' Iio n)ᶜ
  let V (n : ℕ) := {p : space D | p.val.1 = ↑(d n) ∧ p.val.2 ∈ tail n}
  have opened (n) : IsOpen (V n) := by
    have openTail : IsOpen (tail n) := (p158_l11 _).mpr (finite_Iio n).isCompact
    exact ((isolated (d n)).preimage (continuous_fst.comp continuous_subtype_val)).inter
      (openTail.preimage (continuous_snd.comp continuous_subtype_val))
  have apart : Pairwise (Disjoint on V) := fun _ _ ne => disjoint_left.mpr fun _ a b =>
    ne (distinct (OnePoint.coe_injective (a.1.symm.trans b.1)))
  have limited : LocallyFinite V := by
    intro p
    by_cases first : p.val.1 = ∞
    · have second : p.val.2 ≠ ∞ := fun eq => p.property (Prod.ext first eq)
      obtain ⟨m,eq⟩ := ne_infty_iff_exists.mp second
      refine ⟨_,((isolated m).preimage (continuous_snd.comp continuous_subtype_val)).mem_nhds
        (x := p) eq.symm,(finite_Iic m).subset ?_⟩
      rintro n ⟨q,hit,same⟩
      change n ≤ m
      apply le_of_not_gt
      intro lt
      exact hit.2 ⟨m,lt,(show q.val.2 = ↑m from same).symm⟩
    obtain ⟨a,eq⟩ := ne_infty_iff_exists.mp first
    refine ⟨_,((isolated a).preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds
      (x := p) eq.symm,((finite_singleton a).preimage distinct.injOn).subset ?_⟩
    rintro n ⟨q,hit,same⟩
    exact OnePoint.coe_injective (hit.1.symm.trans (show q.val.1 = ↑a from same))
  exact noBoundedPatches bounded limited opened apart (x := fun n => edge (d n))
    (fun _ => ⟨rfl,infty_notMem_image_coe⟩) (fun n => mem_image_of_mem _ (select n).property)

theorem fails [Uncountable D] : ¬ CompactlyCoherentSpace (↥(Upsilon (↥(space D)))) := by
  intro coherent
  obtain ⟨z,near,outside⟩ := newEdgePoint (edge (D := D)) (fun d =>
    ⟨_,(isolated d).preimage (continuous_fst.comp continuous_subtype_val),rfl,
      fun _ h => OnePoint.coe_injective h⟩) stable
  apply outside
  refine (closedRangeOfCompactTraces (upsilonMap ∘ (edge (D := D))) ?_).closure_subset near
  intro K compact
  let e := upsilonMap ∘ (edge (D := D))
  have few : (e ⁻¹' K).Finite := by
    apply thin
    apply compactTraceBounded compact
    rintro _ ⟨d,hit,rfl⟩
    exact hit
  exact (few.image e).isClosed

end DeletedGrid

theorem p365_l48 : ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧
    LocallyCompactSpace X ∧ NonmeasurableSize X ∧ ¬ CompactlyCoherentSpace (↥(Upsilon X)) := by
  letI : TopologicalSpace ℝ := ⊥
  haveI : DiscreteTopology ℝ := ⟨rfl⟩
  have opened : IsOpen (DeletedGrid.space ℝ) := isClosed_singleton.isOpen_compl
  refine ⟨↥(DeletedGrid.space ℝ),inferInstance,inferInstance,opened.locallyCompactSpace,
    continuumNonmeasurable ?_,DeletedGrid.fails⟩
  apply (mk_subtype_le _).trans
  change #(Option ℝ × Option ℕ) ≤ 𝔠
  rw [mk_prod,lift_id,lift_id,mk_option,mk_option,mk_add_one_eq,mk_add_one_eq,mk_real,mk_nat]
  exact (mul_aleph0_eq aleph0_le_continuum).le
abbrev LocallyCompactSmallGridRealcompactificationFailsCompactTest := p365_l48

end Wilansky.TopologyForAnalysis.Appendix
