import Laures.ABasicCourseInTopology.Chapter09.BundleMaps
import Laures.ABasicCourseInTopology.Chapter08.Universal
import Mathlib.Topology.Covering.Quotient
import Mathlib.Tactic.TFAE

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Set Topology Bundle Chapter05 Chapter08
open scoped Classical

variable {G X B : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace X] [TopologicalSpace B] [MulAction G X] {p : X → B}

theorem example_9_2_3_covering (bundle : Principal G p) [ContinuousSMul G X] :
    IsQuotientCoveringMap p G := by
  refine (isQuotientCoveringMap_iff_isCoveringMap_and p G).mpr
    ⟨IsFiberBundle.isCoveringMap bundle.localProducts,bundle.surjective,inferInstance,
      isCancelSMul_iff_eq_one_of_smul_eq.mpr (fun g point fixes =>
        bundle.cancel (fixes.trans (one_smul G point).symm)),?_⟩
  intro x y
  exact ⟨fun same => bundle.transitive same.symm,by rintro ⟨g,rfl⟩; exact bundle.over _ _⟩
abbrev DiscretePrincipalCovering := @example_9_2_3_covering

theorem principalOfQuotientCover (cover : IsQuotientCoveringMap p G) : Principal G p := by
  letI := cover.toContinuousConstSMul
  refine ⟨fun g point => cover.map_smul g,fun base => ?_⟩
  obtain ⟨point,rfl⟩ := cover.surjective base
  obtain ⟨region,inside,openRegion,⟨sheets⟩⟩ := sheetsAt cover.isCoveringMap (p point)
  let sectionMap := sheets.branch ⟨point,rfl⟩
  have projects (u) : p (sectionMap u) = u.val := sheets.over _ _
  let branch (g : G) (u : region) := g⁻¹ • sectionMap u
  have branchOver (g : G) (u) : p (branch g u) = u.val := (cover.map_smul _).trans (projects u)
  have unique (x : X) (u : region) (same : p x = u.val) : ∃! g, branch g u = x := by
    obtain ⟨g,formula⟩ := cover.apply_eq_iff_mem_orbit.mp (same.trans (projects u).symm)
    refine ⟨g⁻¹,by simp [branch,formula],fun h equation => ?_⟩
    exact inv_eq_iff_eq_inv.mp (cover.isCancelSMul.right_cancel _ _ _ (equation.trans formula.symm))
  let orbitSheets : Sheets p region G := {
    branch := branch
    continuousBranch := fun g => (continuous_const_smul g⁻¹).comp (sheets.continuousBranch _)
    openBranch := fun g => (Homeomorph.smul g⁻¹).isOpenMap.comp (sheets.openBranch _)
    over := branchOver
    unique := unique }
  let assemble := orbitSheets.chart openRegion cover.continuous
  let read (x : X) := if member : p x ∈ region then (assemble.symm ⟨x,member⟩).2 else 1
  let sectionAt (b : B) := sectionMap (if member : b ∈ region then ⟨b,member⟩ else ⟨p point,inside⟩)
  have sectionOver {b} (member : b ∈ region) : p (sectionAt b) = b := by
    unfold sectionAt; rw [dif_pos member,projects]
  have readBranch (g : G) (u : region) : read (branch g u) = g := by
    have member : p (branch g u) ∈ region := (branchOver g u).symm ▸ u.property
    unfold read; rw [dif_pos member]
    exact congrArg Prod.snd (assemble.symm_apply_apply (u,g))
  have recover (x : X) (member : p x ∈ region) : (read x)⁻¹ • sectionAt (p x) = x := by
    obtain ⟨g,equation,_⟩ := unique x ⟨p x,member⟩ rfl
    have label : read x = g := equation ▸ readBranch g _
    unfold sectionAt; rw [label,dif_pos member]; exact equation
  have openSource := openRegion.preimage cover.continuous
  have continuousRead : ContinuousOn read (p ⁻¹' region) := by
    rw [continuousOn_iff_continuous_restrict]
    exact assemble.symm.continuous.snd.congr fun x => by
      simp [read,Set.restrict,show p x.val ∈ region from x.property]
  have continuousSection : ContinuousOn sectionAt region := by
    rw [continuousOn_iff_continuous_restrict]
    exact (sheets.continuousBranch ⟨point,rfl⟩).congr fun u => by
      simp [Set.restrict,sectionAt,sectionMap,u.property]
  let chart : Trivialization G p := {
    toFun x := (p x,read x)
    invFun pair := pair.2⁻¹ • sectionAt pair.1
    source := p ⁻¹' region
    target := region ×ˢ univ
    baseSet := region
    open_baseSet := openRegion
    open_source := openSource
    open_target := openRegion.prod isOpen_univ
    source_eq := rfl
    target_eq := rfl
    proj_toFun _ _ := rfl
    map_source' _ member := ⟨member,trivial⟩
    map_target' := by
      intro pair member
      rw [mem_preimage,cover.map_smul,sectionOver member.1]; exact member.1
    left_inv' := recover
    right_inv' := by
      rintro ⟨base,g⟩ ⟨member,_⟩
      refine Prod.ext ((cover.map_smul _).trans (sectionOver member)) ?_
      unfold sectionAt; dsimp only; rw [dif_pos member]; exact readBranch g ⟨base,member⟩
    continuousOn_toFun := cover.continuous.continuousOn.prodMk continuousRead
    continuousOn_invFun := continuousOn_prod_of_discrete_right.mpr fun g => by
      simp only [prodMk_mem_set_prod_eq,mem_univ,and_true]
      exact (continuous_const_smul g⁻¹).comp_continuousOn continuousSection }
  refine ⟨chart,inside,fun g x member => ?_⟩
  change read (g • x) = read x * g⁻¹
  apply inv_injective
  apply cover.isCancelSMul.right_cancel _ _ (sectionAt (p x))
  have translated := recover (g • x) (by rw [cover.map_smul]; exact member)
  rw [cover.map_smul] at translated
  rw [translated,mul_inv_rev,inv_inv,mul_smul,recover x member]

theorem p200_l11 [ConnectedSpace B] [LocallyPathConnectedSpace B] (universal : Universal p) :
    letI : TopologicalSpace (Deck p) := ⊥
    Principal (Deck p) p := by
  letI : TopologicalSpace (Deck p) := ⊥
  letI : DiscreteTopology (Deck p) := ⟨rfl⟩
  exact principalOfQuotientCover (deckQuotient universal)
abbrev UniversalDeckBundle := @p200_l11

variable [ContinuousSMul G X]

abbrev p200_l25 := @Chapter05.p104_l26
abbrev ActionRelationImage := @p200_l25
abbrev p200_l27 := @Chapter05.p106_l07
abbrev FreeActionRelationEquivalence := @p200_l27
abbrev p200_l28 := @Chapter05.p106_l11
abbrev ContinuousBijectionAndInverseFormula := @p200_l28

theorem p201_l05 (freeAction : Free G X) :
    ProperSMul G X ↔ IsClosed (range (Transport G X)) ∧ Continuous (Transporter G X freeAction) :=
  (theorem_5_3_5_ab G X freeAction).trans (theorem_5_3_5_bc G X freeAction)
abbrev ProperExactlyClosedWithContinuousTransport := @p201_l05

abbrev p202_l04 := @Chapter05.theorem_5_3_2
abbrev ClosedRelationAndSeparatedQuotient := @p202_l04
abbrev p202_l11 := @Chapter05.theorem_5_3_4
abbrev CompactHausdorffActionProper := @p202_l11

def Slices (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] :=
  ∀ x : X, ∃ region ∈ 𝓝 x, ∀ g : G, ((g • ·) '' region ∩ region).Nonempty → g = 1

theorem theorem_9_3_1 (freeAction : Free G X) : List.TFAE [
    Continuous (Transporter G X freeAction),
    IsOpen (Transporter G X freeAction ⁻¹' {1}),
    Slices G X, Principal G (project G (X := X))] := by
  tfae_have 1 → 2 := fun continuousTransport => (isOpen_discrete _).preimage continuousTransport
  tfae_have 2 → 3 := by
    intro openIdentity x
    obtain ⟨window,openWindow,preimage⟩ := isOpen_induced_iff.mp openIdentity
    let diagonal : range (Transport G X) := ⟨(x,x),⟨(1,x),Prod.ext rfl (one_smul G x)⟩⟩
    have center : (x,x) ∈ window := by
      change diagonal ∈ Subtype.val ⁻¹' window
      rw [preimage]
      exact ((p106_l11 G X freeAction diagonal).2.2 1 |>.mp (one_smul G x)).symm
    obtain ⟨left,right,openLeft,openRight,inLeft,inRight,rectangle⟩ :=
      isOpen_prod_iff.mp openWindow x x center
    refine ⟨left ∩ right,(openLeft.inter openRight).mem_nhds ⟨inLeft,inRight⟩,?_⟩
    rintro g ⟨_,⟨point,inside,rfl⟩,translated⟩
    let pair : range (Transport G X) := ⟨(point,g • point),⟨(g,point),rfl⟩⟩
    have member : pair ∈ Subtype.val ⁻¹' window := rectangle ⟨inside.1,translated.2⟩
    rw [preimage] at member
    exact ((p106_l11 G X freeAction pair).2.2 g |>.mp rfl).trans member
  tfae_have 3 → 4 := fun slices =>
    principalOfQuotientCover { toIsQuotientMap := p096_l26 G
                               toContinuousConstSMul := inferInstance
                               apply_eq_iff_mem_orbit := Quotient.eq''
                               disjoint := slices }
  tfae_have 4 → 1 := by
    intro bundle
    let first : range (Transport G X) → X := fun pair => pair.val.1
    let second : range (Transport G X) → X := fun pair => pair.val.2
    have same (pair : range (Transport G X)) : project G (first pair) = project G (second pair) := by
      have member := pair.property
      rw [(p104_l26 G X).2] at member
      exact member
    have continuousDivision : Continuous (fun pair => bundle.division (first pair) (second pair)) :=
      continuous_iff_continuousAt.mpr fun _ =>
        bundle.divisionContinuousAt continuous_subtype_val.fst.continuousAt
          continuous_subtype_val.snd.continuousAt (Filter.Eventually.of_forall same)
    exact continuousDivision.congr fun pair =>
      ((p106_l11 G X freeAction pair).2.2 _).mp (bundle.divide (same pair))
  tfae_finish
abbrev DiscretePrincipalCriteria := @theorem_9_3_1

theorem corollary_9_3_2 [ProperSMul G X] (freeAction : Free G X) :
    Principal G (project G (X := X)) ∧ T2Space (OrbitSpace G X) := by
  have closedChart := (theorem_5_3_5_ab G X freeAction).mp inferInstance
  exact ⟨((theorem_9_3_1 freeAction).out 0 3).mp
    ((theorem_5_3_5_bc G X freeAction).mp closedChart).2,inferInstance⟩
abbrev ProperDiscreteOrbitBundle := @corollary_9_3_2

theorem corollary_9_3_3 [Finite G] [T2Space X] (freeAction : Free G X) :
    Principal G (project G (X := X)) ∧ T2Space (OrbitSpace G X) := by
  letI := theorem_5_3_4 G X
  exact corollary_9_3_2 freeAction
abbrev FreeFiniteOrbitBundle := @corollary_9_3_3

end Laures.ABasicCourseInTopology.Chapter09
