import Mathlib.Algebra.Ring.Aut
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter32
open Polynomial IntermediateField Module
variable {F E G : Type*} [Field F] [Field E] [Algebra F E] [Group G]

abbrev p561_l06 (L : Type*) [Field L] := L ≃+* L
abbrev FieldAutomorphism := @p561_l06

abbrev p561_l08 (K L : Type*) [Field K] [Field L] [Algebra K L] := Gal(L/K)
abbrev GaloisGroup := @p561_l08

abbrev p561_l10 (H : Subgroup Gal(E/F)) := fixedField H
abbrev FixedField := @p561_l10

theorem p561_l11 (H : Subgroup Gal(E/F)) (x : E) : x ∈ p561_l10 H ↔ ∀ σ ∈ H, σ x = x :=
  mem_fixedField_iff H x
abbrev FixedFieldCriterion := @p561_l11

theorem p561_l13 (σ τ : E ≃+* E) (x : E) : (σ * τ) x = σ (τ x) := rfl
abbrev AutomorphismComposition := @p561_l13

theorem p562_l06 (σ : E ≃+* E) (x : E) (hx : x ^ 2 = 2) : σ x = x ∨ σ x = -x := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  simpa [hx] using congrArg σ hx
abbrev ImagesOfSquareRootsOfTwo := @p562_l06

theorem theorem_32_1 (f : F[X]) [IsSplittingField F E f] (hF : CharZero F ∨ Finite F) :
    Function.Bijective (fixingSubgroup : IntermediateField F E → Subgroup Gal(E/F)) := by
  letI : PerfectField F := by
    rcases hF with h | h <;> infer_instance
  letI : FiniteDimensional F E := IsSplittingField.finiteDimensional E f
  letI : Normal F E := Normal.of_isSplittingField f
  letI : IsGalois F E := ⟨⟩
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fixedField, fun K => IsGalois.fixedField_fixingSubgroup K, fun H => fixingSubgroup_fixedField H⟩
abbrev FundamentalCorrespondence := @theorem_32_1

section Correspondence
variable [FiniteDimensional F E] [IsGalois F E]

theorem theorem_32_1_1 (K : IntermediateField F E) :
    finrank K E = Nat.card K.fixingSubgroup ∧
    finrank F K = Nat.card Gal(E/F) / Nat.card K.fixingSubgroup := by
  rw [IsGalois.card_fixingSubgroup_eq_finrank K, IsGalois.card_aut_eq_finrank F E,
    ← finrank_mul_finrank F K E, Nat.mul_div_cancel _ (finrank_pos (R := K) (M := E))]
  exact ⟨rfl, rfl⟩
abbrev DegreesAndSubgroupOrders := @theorem_32_1_1

theorem theorem_32_1_2 (K : IntermediateField F E) [IsGalois F K] :
    K.fixingSubgroup.Normal ∧ Nonempty (Gal(E/F) ⧸ K.fixingSubgroup ≃* Gal(K/F)) := by
  refine ⟨inferInstance, ⟨QuotientGroup.liftEquiv _ (AlgEquiv.restrictNormalHom_surjective E) ?_⟩⟩
  exact K.restrictNormalHom_ker.symm
abbrev NormalIntermediateQuotient := @theorem_32_1_2

theorem theorem_32_1_3 (K : IntermediateField F E) : fixedField K.fixingSubgroup = K :=
  IsGalois.fixedField_fixingSubgroup K
abbrev RecoverIntermediateField := @theorem_32_1_3

theorem theorem_32_1_4 (H : Subgroup Gal(E/F)) : (fixedField H).fixingSubgroup = H :=
  fixingSubgroup_fixedField H
abbrev RecoverSubgroup := @theorem_32_1_4

end Correspondence

def p567_l29 (L : Type*) [Field L] [Algebra F L] (f : F[X]) : Prop :=
  ∃ (t : ℕ) (a : Fin t → L),
    (∀ i, ∃ m : ℕ, m ≠ 0 ∧ a i ^ m ∈ adjoin F (a '' Set.Iio i)) ∧
    (f.map (algebraMap F L)).Splits ∧
    (f ≠ 0 → ∀ x : L, aeval x f = 0 → x ∈ adjoin F (Set.range a))
abbrev RadicalTowerSplits := @p567_l29

theorem p568_l41 (A : Type*) [CommGroup A] : IsSolvable A := inferInstance
abbrev CommutativeGroupsSolvable := @p568_l41

theorem p568_l46 [IsSimpleGroup G] (hne : ¬ ∀ x y : G, x * y = y * x) : ¬ IsSolvable G :=
  fun h => hne (IsSimpleGroup.comm_iff_isSolvable.mpr h)
abbrev NoncommutativeSimpleGroupNotSolvable := @p568_l46

theorem theorem_32_2 [CharZero F] (a : F) (n : ℕ) : IsSolvable (X ^ n - C a).Gal :=
  gal_X_pow_sub_C_isSolvable n a
abbrev BinomialGaloisGroupSolvable := @theorem_32_2

theorem theorem_32_3 [IsSolvable G] (N : Subgroup G) [N.Normal] : IsSolvable (G ⧸ N) := inferInstance
abbrev SolvabilityUnderQuotients := @theorem_32_3

theorem theorem_32_4 (N : Subgroup G) [N.Normal] [IsSolvable N] [IsSolvable (G ⧸ N)] : IsSolvable G := by
  apply solvable_of_ker_le_range N.subtype (QuotientGroup.mk' N)
  simp only [QuotientGroup.ker_mk', Subgroup.range_subtype, le_refl]
abbrev SolvabilityUnderExtensions := @theorem_32_4

theorem theorem_32_5 [CharZero F] (L : Type*) [Field L] [Algebra F L] (f : F[X])
    (h : p567_l29 L f) : IsSolvable f.Gal := by
  obtain ⟨t, a, ha, hs, hr⟩ := h
  have hall : ∀ i, a i ∈ solvableByRad F L := fun i =>
    wellFounded_lt.induction i fun i ih => by
      obtain ⟨m, hm, hpow⟩ := ha i
      have hle : adjoin F (a '' Set.Iio i) ≤ solvableByRad F L := by
        apply adjoin_le_iff.mpr
        rintro _ ⟨j, hj, rfl⟩
        exact ih j hj
      exact solvableByRad.rad_mem hm (hle hpow)
  have hle : adjoin F (Set.range a) ≤ solvableByRad F L := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact hall i
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact gal_zero_isSolvable
  | unit u hu =>
    rw [eq_C_of_degree_eq_zero (isUnit_iff_degree_eq_zero.mp hu)]
    exact gal_C_isSolvable _
  | mul g p hg hp ih =>
    rw [Polynomial.map_mul] at hs
    obtain ⟨hsp, hsg⟩ := (splits_mul (map_ne_zero hp.ne_zero) (map_ne_zero hg)).mp hs
    obtain ⟨x, hx⟩ := hsp.exists_eval_eq_zero (by
      rw [degree_map]
      exact mt isUnit_iff_degree_eq_zero.mpr hp.not_isUnit)
    have hx' : aeval x p = 0 := by rwa [aeval_def, ← eval_map]
    have hxrad := hle (hr (mul_ne_zero hp.ne_zero hg) x (by rw [map_mul, hx', zero_mul]))
    apply gal_mul_isSolvable (isSolvable_gal_of_irreducible hxrad hp hx')
    apply ih hsg
    intro _ y hy
    exact hr (mul_ne_zero hp.ne_zero hg) y (by rw [map_mul, hy, mul_zero])
abbrev RadicalTowerGivesSolvableGroup := @theorem_32_5

theorem p572_l02  :
    let g := fun x : ℤ => 3 * x ^ 5 - 15 * x + 5
    g (-2) = -61 ∧ g (-1) = 17 ∧ g 0 = 5 ∧ g 1 = -7 ∧ g 2 = 71 := by decide
abbrev QuinticSignSamples := @p572_l02

theorem exercise_32_1 (ι : ℚ →+* E) (σ : E ≃+* E) (x : ℚ) : σ (ι x) = ι x :=
  DFunLike.congr_fun (Subsingleton.elim (σ.toRingHom.comp ι) ι) x
abbrev RationalNumbersFixed := @exercise_32_1

theorem exercise_32_3 (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Nonempty (Group Gal(L/K)) := ⟨inferInstance⟩
abbrev AutomorphismsFixingBaseFormGroup := @exercise_32_3

theorem exercise_32_5 (H : Subgroup Gal(E/F)) : Nonempty (Field (fixedField H)) := ⟨inferInstance⟩
abbrev FixedElementsFormField := @exercise_32_5

theorem exercise_32_7 (f : F[X]) :
    ∃ φ : f.Gal →* Equiv.Perm (f.rootSet f.SplittingField), Function.Injective φ := by
  letI : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨IsSplittingField.splits _ f⟩
  exact ⟨Gal.galActionHom f _, Gal.galActionHom_injective f _⟩
abbrev GaloisPermutationRepresentation := @exercise_32_7

theorem exercise_32_8 (f : F[X]) : Nat.card f.Gal ∣ f.natDegree.factorial := by
  classical
  obtain ⟨φ, hφ⟩ := exercise_32_7 f
  refine (Subgroup.card_dvd_of_injective φ hφ).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Set.fintypeCard_eq_ncard]
  exact Nat.factorial_dvd_factorial (ncard_rootSet_le _ _)
abbrev GaloisOrderDividesFactorial := @exercise_32_8

theorem exercise_32_21  : ¬ IsSolvable (Equiv.Perm (Fin 5)) := Equiv.Perm.fin_5_not_solvable
abbrev SymmetricFiveNotSolvable := @exercise_32_21

theorem exercise_32_23 [Finite G] {p n : ℕ} [Fact p.Prime] (h : Nat.card G = p ^ n) : IsSolvable G := by
  letI := (IsPGroup.of_card h).isNilpotent
  infer_instance
abbrev PrimePowerOrderSolvable := @exercise_32_23

theorem exercise_32_26 [IsSolvable G] (H : Subgroup G) : IsSolvable H := inferInstance
abbrev SubgroupsOfSolvableGroups := @exercise_32_26

theorem exercise_32_28 {p : ℕ} (ι : ZMod p →+* E) (σ : E ≃+* E) (x : ZMod p) : σ (ι x) = ι x :=
  DFunLike.congr_fun (Subsingleton.elim (σ.toRingHom.comp ι) ι) x
abbrev PrimeSubfieldFixed := @exercise_32_28

end Gallian.ContemporaryAbstractAlgebra.Chapter32
