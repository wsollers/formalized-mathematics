import Zorich.MathematicalAnalysis1.Chapter02.Notes
import Mathlib.FieldTheory.Fixed
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section
open Polynomial Equiv MulAction

namespace GeneralEquation

-- Work with independent roots, so the coefficients are the signed
-- elementary symmetric functions and all permutations preserve them.
abbrev Polynomials (n : ℕ) := MvPolynomial (Fin n) ℚ
abbrev RootField (n : ℕ) := FractionRing (Polynomials n)

variable {n : ℕ}

def variablePermutation (n : ℕ) : Perm (Fin n) →* RingAut (Polynomials n) where
  toFun σ := (MvPolynomial.renameEquiv ℚ σ).toRingEquiv
  map_one' := by
    change (MvPolynomial.renameEquiv ℚ (Equiv.refl _)).toRingEquiv = _
    rw [MvPolynomial.renameEquiv_refl]
    rfl
  map_mul' σ τ := by
    change (MvPolynomial.renameEquiv ℚ (τ.trans σ)).toRingEquiv = _
    rw [← MvPolynomial.renameEquiv_trans]
    rfl

local instance polynomialAction (n : ℕ) : MulSemiringAction (Perm (Fin n)) (Polynomials n) :=
  MulSemiringAction.compHom _ (variablePermutation n)

local instance rootAction (n : ℕ) : MulSemiringAction (Perm (Fin n)) (RootField n) :=
  IsFractionRing.mulSemiringAction _ (Polynomials n) _

def indeterminate (i : Fin n) : RootField n :=
  algebraMap (Polynomials n) (RootField n) (MvPolynomial.X i)

lemma independent (n : ℕ) : AlgebraicIndependent ℚ (indeterminate (n := n)) := by
  exact (MvPolynomial.algebraicIndependent_X (Fin n) ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ (Polynomials n) (RootField n))
    (IsFractionRing.injective _ _)

lemma permutes (σ : Perm (Fin n)) (i : Fin n) :
    σ • indeterminate i = indeterminate (σ i) := by
  unfold indeterminate
  rw [← algebraMap.coe_smul']
  change algebraMap _ _ (MvPolynomial.rename σ (MvPolynomial.X i)) = _
  rw [MvPolynomial.rename_X]

local instance faithful (n : ℕ) : FaithfulSMul (Perm (Fin n)) (RootField n) where
  eq_of_smul_eq_smul h := by
    apply Equiv.ext
    intro i
    exact (independent n).injective (by simpa only [permutes] using h (indeterminate i))

abbrev SymmetricField (n : ℕ) := FixedPoints.subfield (Perm (Fin n)) (RootField n)

def equation (i : Fin n) : Polynomial (SymmetricField n) :=
  FixedPoints.minpoly (Perm (Fin n)) (RootField n) (indeterminate i)

lemma irreducible (i : Fin n) : Irreducible (equation i) :=
  FixedPoints.minpoly.irreducible (Perm (Fin n)) (RootField n) (indeterminate i)

-- Index the orbit of one root by all n indices, with each conjugate
-- occurring exactly once. The choice of initial index disappears.
lemma orbitProduct {F : Type*} [Field F] [MulSemiringAction (Perm (Fin n)) F]
    (a : Fin n → F) (distinct : Function.Injective a)
    (action : ∀ (σ : Perm (Fin n)) (j : Fin n), σ • a j = a (σ j)) (i : Fin n) :
    (FixedPoints.minpoly (Perm (Fin n)) F (a i)).map
      (algebraMap (FixedPoints.subfield (Perm (Fin n)) F) F) =
      ∏ j : Fin n, (X - C (a j)) := by
  classical
  let G := Perm (Fin n)
  let root := a i
  let send : Fin n → G ⧸ stabilizer G root := fun j => QuotientGroup.mk (swap i j)
  have image (j : Fin n) : ofQuotientStabilizer G root (send j) = a j := by
    change swap i j • a i = a j
    rw [action,swap_apply_left]
  have bijective : Function.Bijective send := by
    constructor
    · intro j k same
      apply distinct
      rw [← image,← image,same]
    · intro coset
      refine QuotientGroup.induction_on coset fun σ => ⟨σ i,?_⟩
      apply injective_ofQuotientStabilizer G root
      rw [image,ofQuotientStabilizer_mk]
      exact (action σ i).symm
  rw [FixedPoints.minpoly,FixedPoints.coe_algebraMap,← Subfield.toSubring_subtype_eq_subtype,
    Polynomial.map_toSubring _ (FixedPoints.subfield (Perm (Fin n)) F).toSubring,
    prodXSubSMul]
  exact (Fintype.prod_bijective send bijective (fun j => X - C (a j))
    (fun t => X - C (ofQuotientStabilizer G root t)) fun j => by rw [image]).symm

lemma factorization (i : Fin n) :
    (equation i).map (algebraMap (SymmetricField n) (RootField n)) =
      ∏ j : Fin n, (X - C (indeterminate j)) :=
  orbitProduct indeterminate (independent n).injective permutes i

lemma degree (i : Fin n) : (equation i).natDegree = n := by
  rw [← natDegree_map (algebraMap (SymmetricField n) (RootField n)),factorization]
  simp

-- Check that this represents the general monic equation, by exhibiting
-- n algebraically independent parameters for its n lower coefficients.
def parameter (j : Fin n) : RootField n :=
  MvPolynomial.aeval indeterminate (MvPolynomial.esymm (Fin n) ℚ (j.val + 1))

lemma parametersIndependent (n : ℕ) :
    AlgebraicIndependent ℚ (parameter (n := n)) := by
  apply (independent n).aeval_of_algebraicIndependent
    (f := fun j : Fin n => MvPolynomial.esymm (Fin n) ℚ (j.val + 1))
  intro p q equal
  apply MvPolynomial.esymmAlgHom_fin_injective ℚ (le_refl n)
  apply Subtype.ext
  rw [MvPolynomial.esymmAlgHom_apply,MvPolynomial.esymmAlgHom_apply]
  exact equal

lemma coefficient (i j : Fin n) :
    algebraMap (SymmetricField n) (RootField n) ((equation i).coeff (n - (j.val + 1))) =
      (-1) ^ (j.val + 1) * parameter j := by
  let roots := (Finset.univ : Finset (Fin n)).val.map indeterminate
  have count : roots.card = n := by simp [roots]
  have product : (equation i).map (algebraMap (SymmetricField n) (RootField n)) =
      (roots.map fun t => X - C t).prod := by
    rw [factorization,Finset.prod]
    simp only [roots,Multiset.map_map,Function.comp_def]
  rw [← coeff_map,product,Multiset.prod_X_sub_C_coeff _ (by omega),count,
    Nat.sub_sub_self (show j.val + 1 ≤ n from j.isLt),parameter,
    MvPolynomial.aeval_esymm_eq_multiset_esymm]

-- Restrict the permutation action to the splitting field. No two
-- permutations have the same restriction, since all roots belong to it.
theorem fullGroup (i : Fin n) : Nonempty (Perm (Fin n) ≃* (equation i).Gal) := by
  let p := equation i
  let F := RootField n
  let G := Perm (Fin n)
  haveI splits : Fact ((p.map (algebraMap (SymmetricField n) F)).Splits) := by
    constructor
    rw [factorization]
    exact Splits.prod fun _ _ => Splits.X_sub_C _
  have root (j : Fin n) : indeterminate j ∈ p.rootSet F := by
    apply mem_rootSet.mpr
    refine ⟨(FixedPoints.minpoly.monic G F (indeterminate i)).ne_zero,?_⟩
    rw [aeval_def,eval₂_eq_eval_map,factorization,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  let action := MulSemiringAction.toAlgAut G (SymmetricField n) F
  let restrict := Gal.restrict p F
  have bijective : Function.Bijective (restrict.comp action) := by
    refine ⟨?_,(Gal.restrict_surjective p F).comp (FixedPoints.toAlgAut_bijective G F).surjective⟩
    intro σ τ same
    change restrict (action σ) = restrict (action τ) at same
    apply Equiv.ext
    intro j
    apply (independent n).injective
    rw [← permutes,← permutes]
    let x : p.rootSet F := ⟨indeterminate j,root j⟩
    change action σ x = action τ x
    rw [← Gal.restrict_smul (action σ) x,← Gal.restrict_smul (action τ) x]
    exact congrArg (fun g : p.Gal => (↑(g • x) : F)) same
  exact ⟨MulEquiv.ofBijective _ bijective⟩

end GeneralEquation

open GeneralEquation

-- PDF 57:32–33. Even over the full field of symmetric rational
-- functions there is no radical expression for a single root.
theorem p057_l32 {n : ℕ} (large : 5 ≤ n) (i : Fin n)
    {L : Type*} [Field L] [Algebra (SymmetricField n) L] :
    (equation i).natDegree = n ∧
    ∀ x ∈ solvableByRad (SymmetricField n) L, aeval x (equation i) ≠ 0 := by
  refine ⟨GeneralEquation.degree i,p057_l32_reduction _ (GeneralEquation.irreducible i) ?_⟩
  intro solvable
  obtain ⟨group⟩ := fullGroup i
  exact Perm.not_solvable (Fin n) (by simpa using large)
    (solvable_of_solvable_injective (f := group.toMonoidHom) group.injective)

abbrev NoGeneralRadicalSolution := @p057_l32

end
end Zorich.MathematicalAnalysis1.Chapter02
