import Laures.ABasicCourseInTopology.Chapter05.Homogeneous

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Set Topology MulAction

variable (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]

def p104_l25 (p : G × X) : X × X := (p.2,p.1 • p.2)
abbrev Transport := p104_l25

theorem p104_l26 [ContinuousSMul G X] :
    Continuous (Transport G X) ∧
      range (Transport G X) = {p : X × X | project G p.1 = project G p.2} := by
  refine ⟨continuous_snd.prodMk continuous_smul, Set.ext fun ⟨x,y⟩ => ?_⟩
  change (∃ p : G × X, (p.2,p.1 • p.2) = (x,y)) ↔ project G x = project G y
  rw [eq_comm (a := project G x), Quotient.eq, orbitRel_apply, mem_orbit_iff]
  simp [Prod.exists]
abbrev OrbitRelationImage := p104_l26

theorem p104_l27 :
    let a := fun g x : ℤ => g+x
    let b := fun g x : ℤ => -g+x
    (∀ x y, (∃ g, a g x = y) ↔ (∃ g, b g x = y)) ∧
      (fun p : ℤ × ℤ => (p.2,a p.1 p.2)) ≠ (fun p => (p.2,b p.1 p.2)) := by
  refine ⟨fun x y => ⟨fun _ => ⟨x-y,by dsimp; omega⟩,fun _ => ⟨y-x,by dsimp; omega⟩⟩,?_⟩
  intro h
  have e : ((0 : ℤ),(1 : ℤ)+0) = (0,-1+0) := congrFun h (1,0)
  norm_num at e
abbrev OppositeTranslationsSameRelation := p104_l27

def definition_5_3_1 := IsProperMap (Transport G X)
abbrev ProperAction := definition_5_3_1

theorem properAction_iff : ProperAction G X ↔ ProperSMul G X :=
  ⟨fun h => ⟨(Homeomorph.prodComm X X).isProperMap.comp h⟩,
    fun h => (Homeomorph.prodComm X X).isProperMap.comp h.isProperMap_smul_pair⟩

theorem theorem_5_3_2 [ProperSMul G X] :
    IsClosed (range (Transport G X)) ∧ T2Space (OrbitSpace G X) :=
  ⟨((properAction_iff G X).mpr inferInstance).isClosed_range, inferInstance⟩
abbrev ProperOrbitSeparation := theorem_5_3_2

variable {X}

theorem theorem_5_3_3_map [ProperSMul G X] (x : X) :
    IsProperMap (fun g : G => g • x) := by
  let i : G ≃ₜ G × ({x} : Set X) :=
    { toFun := fun g => (g,⟨x,rfl⟩)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := continuous_id.prodMk continuous_const
      continuous_invFun := continuous_fst }
  exact isProperMap_fst_of_compactSpace.comp
    ((ProperSMul.isProperMap_smul_pair_set (G := G) (t := {x})).comp i.isProperMap)
abbrev ProperOrbitMap := @theorem_5_3_3_map

theorem theorem_5_3_3_stabilizer [ProperSMul G X] (x : X) :
    IsCompact (stabilizer G x : Set G) :=
  (theorem_5_3_3_map G x).isCompact_preimage (isCompact_singleton (x := x))
abbrev CompactStabilizer := @theorem_5_3_3_stabilizer

theorem theorem_5_3_3_closed [ProperSMul G X] (x : X) : IsClosed (orbit G x) :=
  (theorem_5_3_3_map G x).isClosed_range
abbrev ClosedOrbit := @theorem_5_3_3_closed

variable [IsTopologicalGroup G]

theorem theorem_5_3_3_chart [ProperSMul G X] (x : X) :
    IsHomeomorph (orbitParam G x) ∧
    ∀ (g : G) q, orbitParam G x (g • q) = g • orbitParam G x q := by
  obtain ⟨hc,hb,he⟩ := p100_l08 G x
  have h : IsProperMap (orbitParam G x) := by
    have hp := QuotientGroup.isQuotientMap_mk (stabilizer G x)
    refine isProperMap_of_comp_of_surj hp.continuous hc ?_ hp.surjective
    exact isProperMap_of_comp_of_inj (hc.comp hp.continuous) continuous_subtype_val
      (theorem_5_3_3_map G x) Subtype.val_injective
  exact ⟨isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨hc,h.isClosedMap,hb⟩,he⟩
abbrev ProperOrbitChart := @theorem_5_3_3_chart

variable (X)

def p105_l25 [ContinuousSMul G X] : G × X ≃ₜ G × X where
  toFun p := (p.1,p.1 • p.2)
  invFun p := (p.1,p.1⁻¹ • p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk continuous_smul
  continuous_invFun := continuous_fst.prodMk (continuous_fst.inv.smul continuous_snd)
abbrev Shear := p105_l25

theorem p105_l22 [ContinuousSMul G X] [CompactSpace G] :
    IsProperMap (fun p : G × X => p.1 • p.2) :=
  isProperMap_snd_of_compactSpace.comp (p105_l25 G X).isProperMap
abbrev CompactGroupActionMap := p105_l22

theorem p105_l29 (Y : Type*) [TopologicalSpace Y] :
    IsProperMap (fun y : Y => (y,y)) ↔ T2Space Y := by
  have hi : IsEmbedding (fun y : Y => (y,y)) :=
    (show Function.LeftInverse Prod.fst (fun y : Y => (y,y)) from fun _ => rfl).isEmbedding
      continuous_fst (continuous_id.prodMk continuous_id)
  have he : range (fun y : Y => (y,y)) = diagonal Y := by
    ext ⟨a,b⟩
    simp [mem_diagonal_iff]
  rw [t2_iff_isClosed_diagonal, ← he]
  exact ⟨fun h => h.isClosed_range,fun h => (show IsClosedEmbedding _ from ⟨hi,h⟩).isProperMap⟩
abbrev ProperDiagonal := p105_l29

theorem theorem_5_3_4 [ContinuousSMul G X] [CompactSpace G] [T2Space G] [T2Space X] :
    ProperSMul G X :=
  ⟨((p105_l22 G X).prodMap isProperMap_snd_of_compactSpace).comp
    ((p105_l29 (G × X)).mpr inferInstance)⟩
abbrev CompactGroupActsProperly := theorem_5_3_4

def p106_l07 [ContinuousSMul G X] (h : Free G X) :
    G × X ≃ range (Transport G X) :=
  Equiv.ofInjective (Transport G X) (by
    rintro ⟨a,x⟩ ⟨b,y⟩ e
    obtain ⟨rfl,hxy⟩ := Prod.mk.inj (show (x,a • x) = (y,b • y) from e)
    exact Prod.ext ((p096_l22 G h x).2.1 (mem_univ a) (mem_univ b) hxy) rfl)
abbrev FreeTransportBijection := p106_l07

def p106_l09 [ContinuousSMul G X] (h : Free G X) (p : range (Transport G X)) :=
  ((p106_l07 G X h).symm p).1
abbrev Transporter := p106_l09

theorem p106_l11 [ContinuousSMul G X] (h : Free G X) (p : range (Transport G X)) :
    Continuous (p106_l07 G X h) ∧
    (p106_l07 G X h).symm p = (Transporter G X h p,p.val.1) ∧
    ∀ g : G, g • p.val.1 = p.val.2 ↔ g = Transporter G X h p := by
  obtain ⟨⟨g,x⟩,rfl⟩ := (p106_l07 G X h).surjective p
  unfold Transporter p106_l09
  rw [Equiv.symm_apply_apply]
  exact ⟨(p104_l26 G X).1.subtype_mk _,rfl, fun a =>
    ⟨fun e => (p096_l22 G h x).2.1 (mem_univ a) (mem_univ g) e,by rintro rfl; rfl⟩⟩
abbrev UniqueTransporter := p106_l11

theorem theorem_5_3_5_ab [ContinuousSMul G X] (h : Free G X) :
    ProperSMul G X ↔ IsClosed (range (Transport G X)) ∧ IsHomeomorph (p106_l07 G X h) := by
  rw [← properAction_iff]
  have hc : Continuous (p106_l07 G X h) := (p104_l26 G X).1.subtype_mk _
  constructor
  · intro hp
    have he : IsProperMap (p106_l07 G X h) :=
      isProperMap_of_comp_of_inj hc continuous_subtype_val hp Subtype.val_injective
    exact ⟨hp.isClosed_range,isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨hc,he.isClosedMap,(p106_l07 G X h).bijective⟩⟩
  · rintro ⟨hr,he⟩
    exact hr.isProperMap_subtypeVal.comp he.isProperMap
abbrev ProperIffRelationChart := theorem_5_3_5_ab

theorem theorem_5_3_5_bc [ContinuousSMul G X] (h : Free G X) :
    (IsClosed (range (Transport G X)) ∧ IsHomeomorph (p106_l07 G X h)) ↔
      IsClosed (range (Transport G X)) ∧ Continuous (Transporter G X h) := by
  apply and_congr_right
  intro _
  let e := p106_l07 G X h
  constructor
  · intro he
    have hi : Continuous e.symm := by
      have eq : ⇑e.symm = ⇑(he.homeomorph _).symm := by
        funext p
        apply e.injective
        exact (e.apply_symm_apply p).trans ((he.homeomorph _).apply_symm_apply p).symm
      rw [eq]
      exact (he.homeomorph _).symm.continuous
    exact continuous_fst.comp hi
  · intro hc
    have hi : Continuous e.symm := by
      rw [show ⇑e.symm = (fun p => (Transporter G X h p,p.val.1)) from
        funext fun p => (p106_l11 G X h p).2.1]
      exact hc.prodMk continuous_subtype_val.fst
    exact (show G × X ≃ₜ range (Transport G X) from
      ⟨e,(p104_l26 G X).1.subtype_mk _,hi⟩).isHomeomorph
abbrev RelationChartIffContinuousTransporter := theorem_5_3_5_bc

variable {X}

theorem exercise_5_3_97 [ProperSMul G X] (H : Subgroup G) (hc : IsClosed (H : Set G)) :
    ProperSMul H X := by infer_instance
abbrev ClosedSubgroupRestriction := @exercise_5_3_97

theorem exercise_5_3_98 {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [ProperSMul G X] (f : GMaps G X Y) (hp : IsProperMap f.val) (hs : Function.Surjective f.val) :
    ProperSMul G Y := by
  constructor
  refine isProperMap_of_comp_of_surj (continuous_id.prodMap hp.continuous)
    (continuous_smul.prodMk continuous_snd) ?_ (Function.surjective_id.prodMap hs)
  have equivariant (g : G) (x : X) : f.val (g • x) = g • f.val x := f.property g x
  change IsProperMap (fun p : G × X => (p.1 • f.val p.2, f.val p.2))
  simp_rw [← equivariant]
  exact (hp.prodMap hp).comp (ProperSMul.isProperMap_smul_pair (G := G) (X := X))
abbrev ProperEquivariantDescent := @exercise_5_3_98

theorem p106_l27 : ProperSMul G G ∧ range (Transport G G) = univ ∧
    ∀ x y : G, ∃! g : G, g*x = y ∧ g = y*x⁻¹ := by
  refine ⟨inferInstance,eq_univ_of_forall fun ⟨x,y⟩ => ⟨(y*x⁻¹,x),?_⟩,fun x y =>
    ⟨y*x⁻¹,⟨inv_mul_cancel_right _ _,rfl⟩,fun g hg => hg.2⟩⟩
  exact Prod.ext rfl (inv_mul_cancel_right y x)
abbrev RegularTransport := p106_l27

theorem theorem_5_3_6 (H : Subgroup G) :
    ProperSMul G (G ⧸ H) ↔ IsCompact (H : Set G) := by
  have eq : (fun g : G => g • coset H 1) = coset H :=
    funext fun g => congrArg (coset H) (mul_one g)
  rw [← theorem_5_2_2, ← eq]
  exact ⟨fun h => theorem_5_3_3_map G _, fun h => properSMul_of_proper_orbitMap h⟩
abbrev ProperHomogeneousCriterion := theorem_5_3_6

theorem p107_l07 (H : Subgroup G) (h : IsCompact (H : Set G)) :
    IsProperMap (Prod.map (id : G → G) (coset H)) ∧
    IsProperMap (Prod.map (coset H) (coset H)) ∧
    Transport G (G ⧸ H) ∘ Prod.map id (coset H) =
      Prod.map (coset H) (coset H) ∘ Transport G G := by
  have hp := (theorem_5_2_2 H).mpr h
  exact ⟨isProperMap_id.prodMap hp,hp.prodMap hp,rfl⟩
abbrev ProperCosetSquare := p107_l07

def p107_l44 (p : ℤ × ℝ) := (p.1 : ℝ) + p.2
abbrev IntegerTranslation := p107_l44

theorem exercise_5_3_95_free :
    Continuous IntegerTranslation ∧ (∀ x, IntegerTranslation (0,x) = x) ∧
    (∀ m n x, IntegerTranslation (m+n,x) = IntegerTranslation (m,IntegerTranslation (n,x))) ∧
    ∀ (n : ℤ) x, IntegerTranslation (n,x) = x → n = 0 := by
  refine ⟨(continuous_of_discreteTopology.comp continuous_fst).add continuous_snd,
    by simp [IntegerTranslation,p107_l44],by simp [IntegerTranslation,p107_l44,add_assoc],?_⟩
  intro n x h
  have : (n : ℝ) = 0 := add_right_cancel (h.trans (zero_add x).symm)
  exact_mod_cast this
abbrev FreeIntegerTranslation := exercise_5_3_95_free

theorem exercise_5_3_95_proper : IsProperMap (fun p : ℤ × ℝ => (p.2,IntegerTranslation p)) :=
  (Homeomorph.prodComm ℝ ℝ).isProperMap.comp
    ((ProperVAdd.isProperMap_vadd_pair (G := ℝ) (X := ℝ)).comp
      (Real.isClosedEmbedding_intCast.isProperMap.prodMap isProperMap_id))
abbrev ProperIntegerTranslation := exercise_5_3_95_proper

end Laures.ABasicCourseInTopology.Chapter05
