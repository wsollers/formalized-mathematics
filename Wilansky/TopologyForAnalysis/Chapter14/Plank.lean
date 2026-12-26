import Wilansky.TopologyForAnalysis.Chapter14.OrdinalTails

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Filter Topology TopologicalSpace OnePoint Chapter04 Chapter07 Chapter08
local notation "W" => CountableOrdinals
local instance : LocallyCompactSpace W := p339_l50.1
local instance : NoncompactSpace W := not_compactSpace_iff.mp p339_l50.2.2
local instance : Nonempty W := ⟨ordinalZero⟩

abbrev p342_l29 := OnePoint ℕ × OnePoint W
abbrev ClosedPlank := p342_l29 -- 342:29-30 | Product of the two endpoint compactifications.
def p342_l30 : ClosedPlank := (∞,∞)
abbrev MissingCorner := p342_l30 -- 342:29-31 | Pair of the added endpoints.
def p342_l31 : Set ClosedPlank := {MissingCorner}ᶜ
abbrev Plank := p342_l31 -- 342:31-33 | The Tychonoff plank as a deleted product.
theorem p342_l33 : CompactSpace ClosedPlank ∧ T2Space ClosedPlank := ⟨inferInstance,inferInstance⟩
abbrev CompactHausdorffClosedPlank := p342_l33 -- 342:33-34 | Compactness and separation pass to the product.
def rim (n : ℕ) : Plank :=
  ⟨(n,∞),fun same => OnePoint.coe_ne_infty n (congrArg Prod.fst (show (_,_) = MissingCorner from same))⟩
def atHeight (a : W) (p : OnePoint ℕ) : Plank :=
  ⟨(p,a),fun same => OnePoint.coe_ne_infty a (congrArg Prod.snd (show (_,_) = MissingCorner from same))⟩
theorem heightContinuous (a : W) : Continuous (atHeight a) :=
  (continuous_id.prodMk continuous_const).subtype_mk _
def column (n : ℕ) (p : OnePoint W) : Plank :=
  ⟨(n,p),fun same => OnePoint.coe_ne_infty n (congrArg Prod.fst (show (_,_) = MissingCorner from same))⟩
theorem columnContinuous (n : ℕ) : Continuous (column n) :=
  (continuous_const.prodMk continuous_id).subtype_mk _

theorem naturalEndpoint : Tendsto ((↑) : ℕ → OnePoint ℕ) atTop (𝓝 ∞) := by
  apply OnePoint.tendsto_coe_infty.mono_left
  intro S near
  obtain ⟨K,⟨_,compact⟩,inside⟩ := hasBasis_coclosedCompact.mem_iff.mp near
  obtain ⟨N,upper⟩ := compact.finite_of_discrete.bddAbove
  exact mem_of_superset (Ioi_mem_atTop N) fun n later => inside fun hit => later.not_ge (upper hit)

theorem problem_14_6_1 :
    (∀ n, (rim n).val ∈ Plank) ∧ Tendsto (Subtype.val ∘ rim) atTop (𝓝 MissingCorner) :=
  ⟨fun n => (rim n).property,naturalEndpoint.prodMk_nhds tendsto_const_nhds⟩
abbrev PlankSequenceApproachesCorner := problem_14_6_1 -- 343:7 | The finite first coordinates escape to the missing corner at constant second coordinate.
theorem p342_l34 : IsOpen Plank ∧ Dense Plank ∧ LocallyCompactSpace Plank := by
  have opened : IsOpen Plank := isClosed_singleton.isOpen_compl
  refine ⟨opened,fun p => ?_,opened.locallyCompactSpace⟩
  by_cases member : p = MissingCorner
  · rw [member]
    exact mem_closure_of_tendsto problem_14_6_1.2 (Eventually.of_forall problem_14_6_1.1)
  exact subset_closure member
abbrev PlankOpenDenseLocallyCompact := p342_l34 -- 342:34-35 | The only omitted point is a sequential limit.
theorem p342_l35 : ∃ e : OnePoint Plank ≃ₜ ClosedPlank,
    e ∞ = MissingCorner ∧ ∀ p : Plank, e p = p.val :=
  ⟨equivOfIsEmbeddingOfRangeEq MissingCorner Subtype.val IsEmbedding.subtypeVal
    Subtype.range_coe,rfl,fun _ => rfl⟩
abbrev PlankOnePointIdentification := p342_l35 -- 342:35 | Restoring the missing corner gives the compact product.
theorem p342_l36 : ¬ CountablyCompactSpace Plank := by
  intro compact
  obtain ⟨point,cluster⟩ := theorem_7_1_2_ii.mp compact rim
  have ambient : MapClusterPt point.val atTop (Subtype.val ∘ rim) :=
    cluster.continuousAt_comp continuous_subtype_val.continuousAt
  exact ambient.neBot.ne ((disjoint_nhds_nhds.mpr
    (show point.val ≠ MissingCorner from point.property)).mono_right problem_14_6_1.2).eq_bot
abbrev PlankNotCountablyCompact := p342_l36 -- 342:35-37 | No cluster point in the deleted space can coexist with the unique ambient limit.

private theorem columnStable (f : C(Plank,ℝ)) (n : ℕ) :
    ∃ a : W, ∀ x ≥ a, f (atHeight x n) = f (rim n) := by
  let g := f.comp (⟨column n,columnContinuous n⟩ : C(OnePoint W,Plank))
  obtain ⟨a,stable⟩ := p340_l51 (g.comp ⟨(↑),OnePoint.continuous_coe⟩)
  have same : g ∞ = g a := by
    haveI : (coclosedCompact W).NeBot := by infer_instance
    have far := (compactInitial a).compl_mem_coclosedCompact_of_isClosed isClosed_Iic
    exact tendsto_nhds_unique ((g.continuous.tendsto ∞).comp OnePoint.tendsto_coe_infty)
      (tendsto_const_nhds.congr' (by
        filter_upwards [far] with x outside
        change ¬ x ≤ a at outside
        exact (stable x (not_le.mp outside).le).symm))
  exact ⟨a,fun x above => (stable x above).trans same.symm⟩

theorem p342_l38 : CEmbedded (Subtype.val : Plank → ClosedPlank) := by
  classical
  intro f
  choose bound stable using columnStable f
  obtain ⟨a,upper,_⟩ := lemma_14_5_1 bound
  obtain ⟨b,topStable⟩ := p340_l51
    (⟨fun x => f (atHeight x ∞),f.continuous.comp
      ((continuous_const.prodMk OnePoint.continuous_coe).subtype_mk _)⟩ : C(W,ℝ))
  let cut := max a b
  let value (p : ClosedPlank) := f (atHeight cut p.1)
  let extend (p : ClosedPlank) := if member : p ∈ Plank then f ⟨p,member⟩ else value p
  have agrees (p : Plank) : extend p = f p := by simp [extend,p.property]
  refine ⟨⟨extend,continuous_iff_continuousAt.mpr ?_⟩,funext agrees⟩
  intro point
  by_cases hit : point ∈ Plank
  · apply (p342_l34.1.isOpenEmbedding_subtypeVal.continuousAt_iff
      (x := ⟨point,hit⟩) (g := extend)).mp
    rw [show extend ∘ (Subtype.val : Plank → ClosedPlank) = f from funext agrees]
    exact f.continuous.continuousAt
  have pointEq : point = MissingCorner := by_contradiction fun different => hit different
  subst point
  have regular : Continuous value := f.continuous.comp ((heightContinuous cut).comp continuous_fst)
  apply regular.continuousAt.congr
  have far : (((↑) : W → OnePoint W) '' Iic cut)ᶜ ∈ 𝓝 (∞ : OnePoint W) :=
    ((compactInitial cut).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds
      OnePoint.infty_notMem_image_coe
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (show _ ∈ 𝓝 MissingCorner.2 from far)] with p outside
  rcases p with ⟨s,t⟩
  induction t using OnePoint.rec with
  | infty =>
    induction s using OnePoint.rec with
    | infty => simp [extend,Plank,p342_l31,MissingCorner,p342_l30]
    | coe n =>
      exact (stable n cut ((upper (mem_range_self n)).trans (le_max_left _ _))).trans
        (agrees (rim n)).symm
  | coe x =>
    have above : cut ≤ x := (lt_of_not_ge fun h =>
      outside (mem_image_of_mem ((↑) : W → OnePoint W) (mem_Iic.mpr h))).le
    refine Eq.trans ?_ (agrees (atHeight x s)).symm
    induction s using OnePoint.rec with
    | infty =>
      exact (topStable cut (le_max_right _ _)).trans
        (topStable x ((le_max_right _ _).trans above)).symm
    | coe n =>
      have large : bound n ≤ cut := (upper (mem_range_self n)).trans (le_max_left _ _)
      exact (stable n cut large).trans (stable n x (large.trans above)).symm
abbrev PlankRealExtension := p342_l38 -- 342:38-56 | A common countable bound makes the extension locally a function of the first coordinate alone.
theorem p342_l57 : Pseudocompact Plank := by
  intro f
  obtain ⟨F,agrees⟩ := p342_l38 f
  have small : range f ⊆ range F := by rw [← agrees]; exact range_comp_subset_range _ _
  exact ⟨(compactBounds F).1.mono small,(compactBounds F).2.mono small⟩
abbrev PlankPseudocompact := p342_l57 -- 342:57-58 | All real tests are restrictions of bounded functions on the closed product.
theorem p342_l58 : EquivalentOver (eta (X := Plank)) (Subtype.val : Plank → ClosedPlank) := by
  obtain ⟨h,agrees⟩ := theorem_8_5_2 ⟨p172_l05 p342_l34.2.1,inferInstance⟩
    (example_8_5_2_a p342_l38)
  exact ⟨h.symm,funext fun x => h.symm_apply_eq.mpr (congrFun agrees x).symm⟩
abbrev PlankBetaIdentification := p342_l58 -- 342:57-58 | The compact product represents beta over the plank.

end Wilansky.TopologyForAnalysis.Chapter14
