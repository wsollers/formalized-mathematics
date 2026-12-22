import Laures.ABasicCourseInTopology.Chapter05.Orbits
import Laures.ABasicCourseInTopology.Chapter04.RationalFactor
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Rat

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Set Topology MulAction
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G)

abbrev coset (g : G) : G ⧸ H := QuotientGroup.mk g

theorem p098_l13 : definition_5_1_4_right (fun g : G => fun h : H => g*h.val) :=
  ⟨continuous_fst.mul (continuous_subtype_val.comp continuous_snd),
    fun g => mul_one _, fun g h k => mul_assoc _ _ _⟩
abbrev RightSubgroupTranslation := @p098_l13

theorem p098_l15 (g : G) :
    coset H ⁻¹' {coset H g} = (g * ·) '' (H : Set G) := by
  ext x
  change coset H x = coset H g ↔ _
  rw [eq_comm, QuotientGroup.eq]
  exact ⟨fun h => ⟨_,h,mul_inv_cancel_left g x⟩, by rintro ⟨h,hh,rfl⟩; simpa⟩
abbrev CosetFiber := @p098_l15

def p098_l16 (g : G) : H ≃ₜ (coset H ⁻¹' {coset H g}) :=
  ((Homeomorph.mulLeft g).image H).trans (.setCongr (p098_l15 H g).symm)
abbrev AllCosetsLookAlike := @p098_l16

theorem p098_l19 :
    let Z : AddSubgroup ℝ := (Int.castRingHom ℝ).toAddMonoidHom.range
    (QuotientAddGroup.mk (1/2 : ℝ) : ℝ ⧸ Z) = QuotientAddGroup.mk (3/2 : ℝ) ∧
      Chapter02.collapseMap Chapter04.integersInLine (1/2) ≠
        Chapter02.collapseMap Chapter04.integersInLine (3/2) := by
  refine ⟨QuotientAddGroup.eq.mpr ⟨1,?_⟩,?_⟩
  · change ((1 : ℤ) : ℝ) = -(1/2 : ℝ) + 3/2
    norm_num
  · rw [Ne,Chapter02.example_2_4_16_kernel]
    rintro (h|⟨⟨z,hz⟩,_⟩)
    · norm_num at h
    · have h : 0 < z := by exact_mod_cast (show (0 : ℝ) < z by rw [hz]; norm_num)
      have h' : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by rw [hz]; norm_num)
      omega
abbrev CosetsDifferFromCollapse := p098_l19

theorem theorem_5_2_1 : T2Space (G ⧸ H) ↔ IsClosed (H : Set G) := by
  constructor
  · intro h
    exact (QuotientGroup.t1Space_iff (N := H)).mp inferInstance
  · intro h
    letI := h
    infer_instance
abbrev HausdorffCosets := @theorem_5_2_1

theorem p098_l24 : {p : G × G | coset H p.1 = coset H p.2} =
    (fun p : G × G => p.1⁻¹ * p.2) ⁻¹' H :=
  Set.ext fun _ => QuotientGroup.eq
abbrev CosetRelation := @p098_l24

theorem theorem_5_2_2 : IsProperMap (coset H) ↔ IsCompact (H : Set G) := by
  constructor
  · intro h
    rw [← QuotientGroup.preimage_mk_one H]
    exact h.isCompact_preimage isCompact_singleton
  · intro h
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨QuotientGroup.continuous_mk, QuotientGroup.isClosedMap_coe h, fun q => ?_⟩
    obtain ⟨g,rfl⟩ := (QuotientGroup.isQuotientMap_mk H).surjective q
    rw [p098_l15 H g]
    exact h.image (continuous_const.mul continuous_id)
abbrev ProperCosetProjection := @theorem_5_2_2

theorem p099_l04 (A : Set G) :
    coset H ⁻¹' (coset H '' A) = A * (H : Set G) := QuotientGroup.preimage_image_mk_eq_mul H A
abbrev CosetSaturation := @p099_l04

theorem p099_l23 : ContinuousSMul G (G ⧸ H) ∧
    IsOpenQuotientMap (Prod.map (id : G → G) (coset H)) ∧
    ∀ g k, g • coset H k = coset H (g*k) :=
  ⟨inferInstance, IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk,
    fun _ _ => rfl⟩
abbrev LeftActionOnCosets := @p099_l23

variable (G) {X : Type*} [TopologicalSpace X] [MulAction G X]

def definition_5_2_3 (X : Type*) [TopologicalSpace X] [MulAction G X] :=
  ∃ (H : Subgroup G) (e : X ≃ₜ (G ⧸ H)), ∀ g : G, ∀ x, e (g • x) = g • e x
abbrev Homogeneous := definition_5_2_3

abbrev p099_l31 (X : Type*) [MulAction G X] := Nonempty X ∧ IsPretransitive G X
abbrev Transitive := p099_l31

theorem p099_l31_homogeneous (h : Homogeneous G X) : Transitive G X := by
  obtain ⟨H,e,he⟩ := h
  refine ⟨⟨e.symm (coset H 1)⟩, ⟨fun x y => ?_⟩⟩
  obtain ⟨g,hg⟩ := exists_smul_eq G (e x) (e y)
  exact ⟨g, e.injective ((he g x).trans hg)⟩
abbrev HomogeneousIsTransitive := @p099_l31_homogeneous

variable {G}

theorem p099_l32 : H.Normal ↔ ∀ g : G, g • (H : Set G) = MulOpposite.op g • (H : Set G) :=
  normal_iff_eq_cosets H
abbrev NormalityByCosets := @p099_l32

theorem p100_l04 [H.Normal] : IsTopologicalGroup (G ⧸ H) ∧
    ∀ g k, coset H g * coset H k = coset H (g*k) :=
  ⟨inferInstance, fun _ _ => rfl⟩
abbrev NormalQuotientGroup := @p100_l04

variable (G) [ContinuousSMul G X]

abbrev orbitParam (x : X) := (orbitEquivQuotientStabilizer G x).symm

theorem p100_l08 (x : X) :
    Continuous (orbitParam G x) ∧ Function.Bijective (orbitParam G x) ∧
    ∀ (g : G) q, orbitParam G x (g • q) = g • orbitParam G x q := by
  refine ⟨(QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr ?_,
    (orbitParam G x).bijective, fun g q => Subtype.ext (ofQuotientStabilizer_smul G x g q)⟩
  exact (continuous_id.smul continuous_const).subtype_mk _
abbrev StabilizerParametrization := @p100_l08

theorem p100_l19 [CompactSpace G] [T2Space X] (x : X) :
    IsHomeomorph (orbitParam G x) :=
  isHomeomorph_iff_continuous_bijective.mpr ⟨(p100_l08 G x).1,(p100_l08 G x).2.1⟩
abbrev CompactOrbitChart := @p100_l19

variable {G}

theorem exercise_5_2_87 (K : Subgroup G) (f : G ⧸ H → G ⧸ K)
    (hf : ∀ (g : G) q, f (g • q) = g • f q) : Continuous f := by
  apply (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
  have e : f ∘ coset H = (fun g : G => g • f (coset H 1)) := by
    funext g
    rw [← hf]
    change f (coset H g) = f (coset H (g*1))
    rw [mul_one]
  rw [show (QuotientGroup.mk : G → G ⧸ H) = coset H from rfl, e]
  exact continuous_id.smul continuous_const
abbrev AutomaticCosetContinuity := @exercise_5_2_87

abbrev rationals : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range

theorem exercise_5_2_88 : IndiscreteTopology (ℝ ⧸ rationals) := by
  let π := (QuotientAddGroup.mk : ℝ → ℝ ⧸ rationals)
  have all (S : Set (ℝ ⧸ rationals)) (h : IsClosed S) (hs : S.Nonempty) : S = univ := by
    obtain ⟨q,hq⟩ := hs
    obtain ⟨x,rfl⟩ := (QuotientAddGroup.isQuotientMap_mk rationals).surjective q
    have hd : DenseRange (fun t : ℚ => x + (t : ℝ)) :=
      (Homeomorph.addLeft x).surjective.denseRange.comp Rat.denseRange_cast
        (Homeomorph.addLeft x).continuous
    apply eq_univ_of_forall
    intro y
    obtain ⟨z,rfl⟩ := (QuotientAddGroup.isQuotientMap_mk rationals).surjective y
    apply (show closure (range (fun t : ℚ => x + (t : ℝ))) ⊆ π ⁻¹' S from
      closure_minimal ?_ (h.preimage QuotientAddGroup.continuous_mk)) (hd z)
    rintro _ ⟨t,rfl⟩
    have he : π x = π (x + (t : ℝ)) :=
      QuotientAddGroup.eq.mpr (by rw [neg_add_cancel_left]; exact ⟨t,rfl⟩)
    change π (x + (t : ℝ)) ∈ S
    rw [← he]
    exact hq
  refine ⟨top_unique (TopologicalSpace.le_def.mpr fun U hu =>
    (TopologicalSpace.isOpen_top_iff U).mpr ?_)⟩
  rcases Uᶜ.eq_empty_or_nonempty with he|he
  · right; exact Set.compl_empty_iff.mp he
  · left; exact Set.compl_univ_iff.mp (all _ hu.isClosed_compl he)
abbrev RationalQuotientIndiscrete := exercise_5_2_88

theorem exercise_5_2_89 [ConnectedSpace H] : ConnectedSpace G ↔ ConnectedSpace (G ⧸ H) := by
  have hp := QuotientGroup.isQuotientMap_mk H
  refine ⟨fun _ => hp.surjective.connectedSpace hp.continuous, fun _ => ?_⟩
  have hf (q : G ⧸ H) : IsConnected (coset H ⁻¹' {q}) := by
    obtain ⟨g,rfl⟩ := hp.surjective q
    exact isConnected_iff_connectedSpace.mpr ((p098_l16 H g).connectedSpace_iff.mp inferInstance)
  exact connectedSpace_iff_univ.mpr
    (hp.isCoinducing.isConnected_preimage_of_isClosed hf isClosed_univ isConnected_univ)
abbrev ConnectedCosetCriterion := @exercise_5_2_89

theorem exercise_5_2_90_normal (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (⊥ : Subgroup G).topologicalClosure.Normal ∧
    ((⊥ : Subgroup G).topologicalClosure : Set G) = closure {1} :=
  ⟨Subgroup.is_normal_topologicalClosure _,rfl⟩
abbrev NormalIdentityClosure := exercise_5_2_90_normal

theorem exercise_5_2_90_stabilizers [T2Space X] (x : X) :
    (⊥ : Subgroup G).topologicalClosure ≤ stabilizer G x := by
  have hc : IsClosed (stabilizer G x : Set G) :=
    isClosed_eq (continuous_id.smul continuous_const) continuous_const
  exact closure_minimal (show ((⊥ : Subgroup G) : Set G) ⊆ stabilizer G x from
    SetLike.coe_subset_coe.mpr bot_le) hc
abbrev IdentityClosureActsTrivially := @exercise_5_2_90_stabilizers

end Laures.ABasicCourseInTopology.Chapter05
