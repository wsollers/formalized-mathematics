import Laures.ABasicCourseInTopology.Chapter02.Pullback
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Set Topology Chapter02

variable {X B T F : Type*} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace T] {p : X → B}

abbrev definition_8_1_1 (p : X → B) := IsCoveringMap p
abbrev Covering := @definition_8_1_1
abbrev p162_l22 (p : X → B) (b : B) := ↥(p ⁻¹' {b})
abbrev Fiber := @p162_l22

theorem p162_l23 (coveringMap : Covering p) (b : B) :
    Continuous p ∧ DiscreteTopology (Fiber p b) ∧ ∃ U : Set B, b ∈ U ∧ IsOpen U ∧
      ∃ chart : ↥(p ⁻¹' U) ≃ₜ U × Fiber p b, ∀ x, (chart x).1.val = p x.val := by
  obtain ⟨discreteFiber,U,centerInDomain,openDomain,_,chart,overBase⟩ := coveringMap b
  exact ⟨coveringMap.continuous,discreteFiber,U,centerInDomain,openDomain,chart,overBase⟩
abbrev TrivializingChart := @p162_l23

def figure_8_1 (U : Set B) (F : Type*) [TopologicalSpace F] [DiscreteTopology F] :
    (U × F) ≃ₜ (Σ _ : F, ↥U) where
  toFun z := ⟨z.2,z.1⟩
  invFun z := (z.2,z.1)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_prod_of_discrete_right.mpr fun i =>
    continuous_sigmaMk (σ := fun _ : F => ↥U) (i := i)
  continuous_invFun := continuous_sigma_iff.mpr fun _ => continuous_id.prodMk continuous_const
abbrev SheetsAsSum := @figure_8_1

theorem remark_8_1_2 (coveringMap : Covering p) : IsLocalHomeomorph p := coveringMap.isLocalHomeomorph
abbrev CoveringLocalHomeomorphism := @remark_8_1_2

-- Index without a topology: each branch only needs continuity in its base variable.
structure Sheets (p : X → B) (U : Set B) (F : Type*) where
  branch : F → U → X
  continuousBranch : ∀ i, Continuous (branch i)
  openBranch : ∀ i, IsOpenMap (branch i)
  over : ∀ i u, p (branch i u) = u.val
  unique : ∀ (x : X) (u : U), p x = u.val → ∃! i, branch i u = x

def Sheets.chart {U : Set B} (sheets : Sheets p U F) (openDomain : IsOpen U) (continuousProjection : Continuous p)
    [TopologicalSpace F] [DiscreteTopology F] : (U × F) ≃ₜ ↥(p ⁻¹' U) := by
  let assemble : U × F → ↥(p ⁻¹' U) := fun z => ⟨sheets.branch z.2 z.1,by
    rw [mem_preimage,sheets.over]; exact z.1.property⟩
  have bijectiveAssembly : Function.Bijective assemble := by
    constructor
    · rintro ⟨u,i⟩ ⟨v,j⟩ samePoint
      have equalBranches : sheets.branch i u = sheets.branch j v := congrArg Subtype.val samePoint
      have equalBases : u = v := Subtype.ext <| (sheets.over i u).symm.trans
        ((congrArg p equalBranches).trans (sheets.over j v))
      subst v
      exact Prod.ext rfl ((sheets.unique _ u (sheets.over j u)).unique equalBranches rfl)
    · intro x
      obtain ⟨i,branchValue,_⟩ := sheets.unique x.val ⟨p x.val,x.property⟩ rfl
      exact ⟨(⟨_,x.property⟩,i),Subtype.ext branchValue⟩
  exact (Equiv.ofBijective assemble bijectiveAssembly).toHomeomorphOfContinuousOpen
    (continuous_prod_of_discrete_right.mpr fun i => (sheets.continuousBranch i).subtype_mk _)
    ((openDomain.preimage continuousProjection).isOpenEmbedding_subtypeVal.isOpenMap_iff.mpr
      (isOpenMap_prod_of_discrete_right.mpr sheets.openBranch))

theorem Sheets.even {U : Set B} (sheets : Sheets p U F) (openDomain : IsOpen U) (continuousProjection : Continuous p)
    {b : B} (baseInDomain : b ∈ U) : IsEvenlyCovered p b (Fiber p b) := by
  letI : TopologicalSpace F := ⊥
  letI : DiscreteTopology F := ⟨rfl⟩
  let trivialization := sheets.chart openDomain continuousProjection
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := F)
    ⟨inferInstance,U,baseInDomain,openDomain,openDomain.preimage continuousProjection,trivialization.symm,?_⟩
  intro x
  obtain ⟨⟨u,i⟩,rfl⟩ := trivialization.surjective x
  rw [trivialization.symm_apply_apply]
  exact (sheets.over i u).symm

theorem sheetsAt (coveringMap : Covering p) (b : B) :
    ∃ U : Set B, b ∈ U ∧ IsOpen U ∧ Nonempty (Sheets p U (Fiber p b)) := by
  obtain ⟨_,_,U,baseInDomain,openDomain,chart,chartOverBase⟩ := p162_l23 coveringMap b
  let localSection (i : Fiber p b) (u : U) := (chart.symm (u,i)).val
  have continuousSection (i) : Continuous (localSection i) :=
    continuous_subtype_val.comp (chart.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have projects (i u) : p (localSection i u) = u.val := by
    rw [show localSection i u = (chart.symm (u,i)).val from rfl,← chartOverBase,chart.apply_symm_apply]
  refine ⟨U,baseInDomain,openDomain,⟨⟨localSection,continuousSection,fun i => (coveringMap.isLocalHomeomorph.isOpenEmbedding_of_comp
    (show IsOpenEmbedding (p ∘ localSection i) by
      rw [show p ∘ localSection i = Subtype.val from funext (projects i)]
      exact openDomain.isOpenEmbedding_subtypeVal) (continuousSection i)).isOpenMap,projects,?_⟩⟩⟩
  intro x u overPoint
  let y : ↥(p ⁻¹' U) := ⟨x,by rw [mem_preimage,overPoint]; exact u.property⟩
  refine ⟨(chart y).2,?_,?_⟩
  · have coordinates : (u,(chart y).2) = chart y := Prod.ext (Subtype.ext ((chartOverBase y).trans overPoint).symm) rfl
    exact congrArg Subtype.val ((congrArg chart.symm coordinates).trans (chart.symm_apply_apply y))
  · intro i branchValue
    have coordinates : chart.symm (u,i) = y := Subtype.ext branchValue
    exact congrArg Prod.snd ((chart.apply_symm_apply (u,i)).symm.trans (congrArg chart coordinates))

theorem example_8_1_3_homeo (e : X ≃ₜ B) : Covering e := by
  let sheets : Sheets e univ Unit := {
    branch := fun _ u => e.symm u.val
    continuousBranch := fun _ => e.symm.continuous.comp continuous_subtype_val
    openBranch := fun _ => e.symm.isOpenMap.comp isOpen_univ.isOpenMap_subtype_val
    over := fun _ _ => e.apply_symm_apply _
    unique := fun x u overBase => ⟨(),e.symm_apply_eq.mpr overBase.symm,fun _ _ => rfl⟩ }
  exact fun b => sheets.even isOpen_univ e.continuous (mem_univ b)
abbrev OneSheet := @example_8_1_3_homeo

theorem example_8_1_3_product (B F : Type*) [TopologicalSpace B] [TopologicalSpace F]
    [DiscreteTopology F] : Covering (Prod.fst : B × F → B) := by
  let sheets : Sheets (Prod.fst : B × F → B) univ F := {
    branch := fun i u => (u.val,i)
    continuousBranch := fun _ => continuous_subtype_val.prodMk continuous_const
    openBranch := fun i => (isOpenMap_prod_of_discrete_right.mp (IsOpenMap.id (X := B × F)) i).comp
      isOpen_univ.isOpenMap_subtype_val
    over := fun _ _ => rfl
    unique := fun x u overBase => ⟨x.2,Prod.ext overBase.symm rfl,fun _ samePoint => congrArg Prod.snd samePoint⟩ }
  exact fun b => sheets.even isOpen_univ continuous_fst (mem_univ b)
abbrev TrivialProjection := example_8_1_3_product

theorem example_8_1_3_empty (B : Type*) [TopologicalSpace B] [Nonempty B] :
    Covering (Empty.elim : Empty → B) ∧ ¬ Function.Surjective (Empty.elim : Empty → B) :=
  ⟨IsCoveringMap.of_isEmpty _,fun surjective => by
    obtain ⟨x,_⟩ := surjective (Classical.arbitrary B); exact x.elim⟩
abbrev EmptyCovering := example_8_1_3_empty

theorem p164_l15 [ConnectedSpace X] [Nonempty B] [TopologicalSpace F] [DiscreteTopology F]
    [Nontrivial F] : IsEmpty (X ≃ₜ B × F) := by
  refine ⟨fun e => ?_⟩
  have ontoLabels : Function.Surjective (Prod.snd ∘ e) := fun i => by
    obtain ⟨x,preimageEquation⟩ := e.surjective (Classical.arbitrary B,i)
    exact ⟨x,congrArg Prod.snd preimageEquation⟩
  obtain ⟨i,j,distinctLabels⟩ := exists_pair_ne F
  obtain ⟨x,rfl⟩ := ontoLabels i
  obtain ⟨y,rfl⟩ := ontoLabels j
  exact distinctLabels (((IsLocallyConstant.iff_continuous _).mpr
    (continuous_snd.comp e.continuous)).apply_eq_of_preconnectedSpace x y)
abbrev ConnectedNotManyCopies := @p164_l15

end Laures.ABasicCourseInTopology.Chapter08
