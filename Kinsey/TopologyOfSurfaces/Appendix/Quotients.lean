import Kinsey.TopologyOfSurfaces.Appendix.Rank
import Kinsey.TopologyOfSurfaces.Appendix.Subgroups
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Algebra.Ring.Int.Parity

namespace Kinsey.TopologyOfSurfaces.Appendix
noncomputable section

variable {G : Type} [AddCommGroup G]

def definition_a_9 (H : AddSubgroup G) (x y : G) : Prop := x-y ∈ H
abbrev CongruentModulo := @definition_a_9

theorem p257_l33 (H : AddSubgroup G) : Equivalence (CongruentModulo H) := by
  refine ⟨fun x => by simp [CongruentModulo, definition_a_9], ?_, ?_⟩
  · intro x y h
    simpa [CongruentModulo, definition_a_9] using H.neg_mem (show x-y ∈ H from h)
  · intro x y z h k
    simpa [CongruentModulo, definition_a_9, sub_add_sub_cancel] using
      H.add_mem (show x-y ∈ H from h) (show y-z ∈ H from k)
abbrev ModuloEquivalence := @p257_l33

abbrev definition_a_9_quotient (H : AddSubgroup G) := G ⧸ H
abbrev FactorGroup := @definition_a_9_quotient

theorem p258_l03 (H : AddSubgroup G) (x : G) :
    {y : G | (x : G ⧸ H) = (y : G ⧸ H)} = {y : G | CongruentModulo H x y} := by
  ext y
  exact QuotientAddGroup.eq_iff_sub_mem
abbrev ClassAsFiber := @p258_l03

theorem p258_l06 :
    Nonempty ((ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ)) ≃+ ZMod 2) ∧
    (∀ x : ℤ, x ∈ AddSubgroup.zmultiples (2 : ℤ) ↔ Even x) ∧
    ∀ x y : ℤ, CongruentModulo (AddSubgroup.zmultiples (2 : ℤ)) x y ↔ Even (x-y) :=
  ⟨⟨Int.quotientZMultiplesNatEquivZMod 2⟩, fun _ => Int.mem_zmultiples_iff.trans even_iff_two_dvd.symm,
    fun _ _ => Int.mem_zmultiples_iff.trans even_iff_two_dvd.symm⟩
abbrev EvenIntegerQuotient := p258_l06

theorem p258_l09 (x : ℤ) :
    (x : ZMod 2) = (if Even x then 0 else 1) := by
  have he : (x : ZMod 2) = 0 ↔ Even x := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]; norm_num
  split
  · exact he.mpr ‹_›
  · exact (p254_l12.2.2.2 _).resolve_left (mt he.mp ‹_›)
abbrev TwoParityClasses := p258_l09

theorem theorem_a_10 [Module.Finite ℤ G] (H : AddSubgroup G) :
    IntegralRank (G ⧸ H) = IntegralRank G - IntegralRank H :=
  Submodule.finrank_quotient (R := ℤ) H.toIntSubmodule
abbrev RankAfterTakingQuotient := @theorem_a_10

open Submodule in
theorem p258_l14 (H : Submodule ℤ G) {s : Set H} (hs : IsRankBasis s) :
    ∃ t : Set G, Disjoint (H.subtype '' s) t ∧ IsRankBasis (H.subtype '' s ∪ t) ∧
      Set.InjOn H.mkQ t ∧ IsRankBasis (H.mkQ '' t) := by
  obtain ⟨t, hi, ht⟩ := maximalSpans H.mkQ H.mkQ_surjective
  have hin : H.subtype '' s ⊆ (H : Set G) := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have independent : LinearIndepOn ℤ id s := hs.2
  have hi' : LinearIndepOn ℤ id (H.subtype '' s) :=
    (independent.map_injOn H.subtype (fun _ _ _ _ he => Subtype.ext he)).id_image
  refine ⟨t, Set.disjoint_left.mpr ?_, ⟨?_, hi'.union_id_of_quotient hin hi⟩,
    hi.injOn, ht, hi.id_image⟩
  · intro x hx hxt
    exact hi.linearIndependent_restrict.ne_zero ⟨x,hxt⟩
      ((Submodule.Quotient.mk_eq_zero H).mpr (hin hx))
  · intro x
    obtain ⟨a, ha, hm⟩ := ht (H.mkQ x)
    let q := H.mkQ.toAddMonoidHom.toIntLinearMap
    have mapped : q (a • x) ∈ (span ℤ t).map q := by
      rw [map_span, map_smul]
      exact hm
    obtain ⟨y, hy, he⟩ := mapped
    change H.mkQ y = H.mkQ (a • x) at he
    have hd : a • x - y ∈ H := by
      rw [← Submodule.Quotient.mk_eq_zero H, ← mkQ_apply, map_sub, he, sub_self]
    obtain ⟨b, hb, hu⟩ := hs.1 ⟨_, hd⟩
    have hv : b • (a • x - y) ∈ span ℤ (H.subtype '' s) := by
      let i := H.subtype.toAddMonoidHom.toIntLinearMap
      have hmem := mem_map_of_mem (f := i) hu
      rw [map_span, map_smul] at hmem
      exact hmem
    refine ⟨b*a, mul_ne_zero hb ha, ?_⟩
    rw [mul_smul, ← sub_add_cancel (a • x) y, smul_add]
    exact add_mem (span_mono Set.subset_union_left hv)
      (span_mono Set.subset_union_right ((span ℤ t).smul_mem b hy))
abbrev ExtendSubgroupBasisByQuotientLifts := @p258_l14

section Maps
variable {X Y : Type} [Group X] [Group Y]

def definition_a_11 (f : X → Y) : Prop := ∀ x y, f (x*y) = f x * f y
abbrev PreservesProduct := @definition_a_11

theorem exercise_a_6_identity {f : X → Y} (h : PreservesProduct f) : f 1 = 1 := by
  exact mul_left_cancel (show f 1 * f 1 = f 1 * 1 by rw [← h 1 1, one_mul, mul_one])
abbrev HomPreservesIdentity := @exercise_a_6_identity

theorem exercise_a_6_inverse {f : X → Y} (h : PreservesProduct f) (x : X) :
    f x⁻¹ = (f x)⁻¹ := by
  exact mul_left_cancel (show f x * f x⁻¹ = f x * (f x)⁻¹ by
    rw [← h x x⁻¹, mul_inv_cancel, exercise_a_6_identity h, mul_inv_cancel])
abbrev HomPreservesInverse := @exercise_a_6_inverse

def bundleHom {f : X → Y} (h : PreservesProduct f) : X →* Y where
  toFun := f
  map_one' := exercise_a_6_identity h
  map_mul' := h

abbrev definition_a_11_iso (X Y : Type) [Group X] [Group Y] := Nonempty (X ≃* Y)
abbrev IsomorphicGroups := definition_a_11_iso

theorem p258_l22 :
    IsomorphicGroups X Y ↔ ∃ f : X → Y, PreservesProduct f ∧ Function.Bijective f := by
  constructor
  · rintro ⟨e⟩; exact ⟨e, map_mul e, e.bijective⟩
  · rintro ⟨f, hf, hb⟩; exact ⟨MulEquiv.ofBijective (bundleHom hf) hb⟩
abbrev InvertibleHomCriterion := @p258_l22

theorem p258_l24 (X : Type) [Group X] : PreservesProduct (id : X → X) :=
  fun _ _ => rfl
abbrev IdentityHom := p258_l24

theorem p258_l25 (X Y : Type) [Group X] [Group Y] :
    PreservesProduct (fun _ : X => (1 : Y)) := fun _ _ => (one_mul _).symm
abbrev ConstantIdentityHom := p258_l25

abbrev definition_a_12_kernel (f : X →* Y) := f.ker
abbrev HomKernel := @definition_a_12_kernel
abbrev definition_a_12_range (f : X →* Y) := f.range
abbrev HomImage := @definition_a_12_range

theorem exercise_a_9_kernel {f : X → Y} (hf : PreservesProduct f) :
    ∃ K : Subgroup X, ∀ x, x ∈ K ↔ f x = 1 :=
  ⟨HomKernel (bundleHom hf), fun _ => Iff.rfl⟩
abbrev KernelFormsSubgroup := @exercise_a_9_kernel

theorem exercise_a_9_range {f : X → Y} (hf : PreservesProduct f) :
    ∃ R : Subgroup Y, ∀ y, y ∈ R ↔ ∃ x, f x = y :=
  ⟨HomImage (bundleHom hf), fun _ => Iff.rfl⟩
abbrev ImageFormsSubgroup := @exercise_a_9_range
end Maps

theorem exercise_a_7 (H : AddSubgroup G) :
    ∃ f : G →+ G ⧸ H, Function.Surjective f ∧ (∀ x, f x = (x : G ⧸ H)) ∧
      ∀ x y, f x = f y ↔ CongruentModulo H x y :=
  ⟨QuotientAddGroup.mk' H, QuotientAddGroup.mk'_surjective H,
    fun _ => rfl, fun _ _ => QuotientAddGroup.eq_iff_sub_mem⟩
abbrev CanonicalProjection := @exercise_a_7

theorem exercise_a_8_zero (G : Type) [AddCommGroup G] :
    Nonempty ((G ⧸ (⊥ : AddSubgroup G)) ≃+ G) := ⟨QuotientAddGroup.quotientBot⟩
abbrev QuotientByZero := exercise_a_8_zero

theorem exercise_a_8_whole (G : Type) [AddCommGroup G] :
    Nonempty ((G ⧸ (⊤ : AddSubgroup G)) ≃+ ZMod 1) := by
  letI : Subsingleton (G ⧸ (⊤ : AddSubgroup G)) := QuotientAddGroup.subsingleton_quotient_top
  exact ⟨AddEquiv.ofBijective (0 : (G ⧸ (⊤ : AddSubgroup G)) →+ ZMod 1)
    ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩⟩
abbrev QuotientByWholeGroup := exercise_a_8_whole

variable {B : Type} [AddGroup B]

def imageComm (f : G →+ B) : AddCommGroup f.range where
  __ := (inferInstance : AddGroup f.range)
  add_comm x y := by
    obtain ⟨a, rfl⟩ := f.rangeRestrict_surjective x
    obtain ⟨b, rfl⟩ := f.rangeRestrict_surjective y
    rw [← map_add, ← map_add, add_comm]

theorem theorem_a_13 [Module.Finite ℤ G] (f : G →+ B) :
    letI := imageComm f
    IntegralRank f.ker + IntegralRank f.range = IntegralRank G := by
  letI := imageComm f
  have e := (QuotientAddGroup.quotientKerEquivRange f).toIntLinearEquiv.finrank_eq
  rw [add_comm, show IntegralRank f.range = IntegralRank (G ⧸ f.ker) from e.symm]
  exact Submodule.finrank_quotient_add_finrank f.ker.toIntSubmodule
abbrev RankNullity := @theorem_a_13

theorem exercise_a_10 [Module.Finite ℤ G] (f : G →+ B) :
    letI := imageComm f
    IntegralRank f.ker + IntegralRank f.range = IntegralRank G :=
  theorem_a_13 f
abbrev ProveRankNullity := @exercise_a_10

open scoped DirectSum in
theorem theorem_a_14 (G : Type) [AddCommGroup G] [Module.Finite ℤ G] :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (m : ι → ℕ), (∀ i, 0 < m i) ∧
      Nonempty (G ≃+ (Fin n →₀ ℤ) × ⨁ i, ZMod (m i)) ∧ IntegralRank G = n := by
  letI : AddGroup.FG G := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨n, ι, fi, p, hp, k, ⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  letI : ∀ i, NeZero (p i ^ k i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  letI : Finite (⨁ i, ZMod (p i ^ k i)) :=
    Finite.of_equiv (∀ i, ZMod (p i ^ k i)) DFinsupp.equivFunOnFintype.symm
  refine ⟨n, ι, fi, fun i => p i ^ k i, fun i => pow_pos (hp i).pos _, ⟨e⟩, ?_⟩
  refine e.toIntLinearEquiv.finrank_eq.trans ?_
  change IntegralRank ((Fin n →₀ ℤ) × ⨁ i, ZMod (p i ^ k i)) = n
  rw [theorem_a_8, finiteRankZero (⨁ i, ZMod (p i ^ k i))]
  simp [IntegralRank, definition_a_6]
abbrev AbelianStructureAndFreeRank := theorem_a_14

end
end Kinsey.TopologyOfSurfaces.Appendix
