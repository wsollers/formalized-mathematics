import Laures.ABasicCourseInTopology.Chapter07.Based
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Monoid.Coprod Subgroup
universe u
variable {W U V X T : Type u} [Group W] [Group U] [Group V] [Group X] [Group T]

theorem example_7_2_3_trivial [Subsingleton W] (toLeft : W →* U) (toRight : W →* V) :
    GroupPushout toLeft toRight (inl : U →* Monoid.Coprod U V) inr := by
  constructor
  · exact MonoidHom.ext fun w => by rw [Subsingleton.elim w 1,map_one,map_one]
  · exact fun fromLeft fromRight _ =>
      ⟨lift fromLeft fromRight, ⟨rfl, rfl⟩, fun _ restrictions =>
        lift_unique restrictions.1 restrictions.2⟩
abbrev FreeSumPushout := @example_7_2_3_trivial

abbrev p145_l18 (U V : Type*) [Group U] [Group V] := Monoid.Coprod U V
abbrev WordQuotient := p145_l18

theorem p145_l21 (a b : U) (c d : V) :
    (inl (a*b) : Monoid.Coprod U V) = inl a * inl b ∧
    (inr (c*d) : Monoid.Coprod U V) = inr c * inr d ∧
    (inl (1 : U) : Monoid.Coprod U V) = 1 ∧ (inr (1 : V) : Monoid.Coprod U V) = 1 :=
  ⟨map_mul _ _ _,map_mul _ _ _,map_one _,map_one _⟩
abbrev FactorContractions := @p145_l21

theorem p145_l25 (prefixWord suffixWord : FreeMonoid (U ⊕ V)) :
    mk (prefixWord * suffixWord) = mk prefixWord * mk suffixWord ∧
      (mk (1 : FreeMonoid (U ⊕ V)) : Monoid.Coprod U V) = 1 :=
  ⟨map_mul _ _ _,map_one _⟩
abbrev WordMultiplication := @p145_l25

theorem p145_l31 (fromLeft : U →* T) (fromRight : V →* T) (word : FreeMonoid (U ⊕ V)) :
    lift fromLeft fromRight (mk word) = FreeMonoid.lift (Sum.elim fromLeft fromRight) word :=
  lift_apply_mk fromLeft fromRight word
abbrev WordEvaluation := @p145_l31

def p145_l36 (toLeft : W →* U) (toRight : W →* V) : Set (Monoid.Coprod U V) :=
  Set.range fun w => inl (toLeft w) * (inr (toRight w))⁻¹
abbrev AmalgamationRelations (toLeft : W →* U) (toRight : W →* V) := p145_l36 toLeft toRight

theorem p146_l04 (toLeft : W →* U) (toRight : W →* V) (fromLeft : U →* T) (fromRight : V →* T)
    (agreeOnOverlap : fromLeft.comp toLeft = fromRight.comp toRight) :
    normalClosure (AmalgamationRelations toLeft toRight) ≤ (lift fromLeft fromRight).ker := by
  apply normalClosure_le_normal
  rintro _ ⟨w,rfl⟩
  rw [SetLike.mem_coe,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
  exact DFunLike.congr_fun agreeOnOverlap w
abbrev KillAmalgamationRelators := @p146_l04

abbrev p146_l08 := @Subgroup.normalClosure_eq_self
abbrev ClosureOfNormalSubgroup := @p146_l08
abbrev p146_l09 := @Subgroup.normalClosure_eq_iInf
abbrev IntersectionOfNormalOvergroups := @p146_l09

abbrev amalgam (toLeft : W →* U) (toRight : W →* V) :=
  QuotientGroup.mk' (normalClosure (AmalgamationRelations toLeft toRight))

theorem example_7_2_3 (toLeft : W →* U) (toRight : W →* V) :
    GroupPushout toLeft toRight ((amalgam toLeft toRight).comp inl)
      ((amalgam toLeft toRight).comp inr) := by
  constructor
  · apply MonoidHom.ext
    intro w
    change amalgam toLeft toRight (inl (toLeft w)) = amalgam toLeft toRight (inr (toRight w))
    rw [← mul_inv_eq_one,← map_inv,← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_range_self w))
  · intro T _ fromLeft fromRight agreeOnOverlap
    let inducedMap := QuotientGroup.lift _ (lift fromLeft fromRight)
      (p146_l04 toLeft toRight fromLeft fromRight agreeOnOverlap)
    refine ⟨inducedMap, ⟨rfl, rfl⟩, ?_⟩
    rintro candidate ⟨agreesLeft, agreesRight⟩
    apply QuotientGroup.monoidHom_ext
    exact Monoid.Coprod.hom_ext agreesLeft agreesRight
abbrev AmalgamatedSum := @example_7_2_3

def GroupPushout.iso {toLeft : W →* U} {toRight : W →* V}
    {leftToX : U →* X} {rightToX : V →* X} {leftToT : U →* T} {rightToT : V →* T}
    (pushoutX : GroupPushout toLeft toRight leftToX rightToX)
    (pushoutT : GroupPushout toLeft toRight leftToT rightToT) : X ≃* T := by
  let mapXT := (pushoutX.desc leftToT rightToT pushoutT.comm).choose
  let mapTX := (pushoutT.desc leftToX rightToX pushoutX.comm).choose
  obtain ⟨mapXTLeft, mapXTRight⟩ := (pushoutX.desc leftToT rightToT pushoutT.comm).choose_spec.1
  obtain ⟨mapTXLeft, mapTXRight⟩ := (pushoutT.desc leftToX rightToX pushoutX.comm).choose_spec.1
  change mapXT.comp leftToX = leftToT at mapXTLeft
  change mapXT.comp rightToX = rightToT at mapXTRight
  change mapTX.comp leftToT = leftToX at mapTXLeft
  change mapTX.comp rightToT = rightToX at mapTXRight
  have roundTripX : mapTX.comp mapXT = MonoidHom.id _ := pushoutX.ext
    (by rw [MonoidHom.comp_assoc, mapXTLeft, mapTXLeft]; rfl)
    (by rw [MonoidHom.comp_assoc, mapXTRight, mapTXRight]; rfl)
  have roundTripT : mapXT.comp mapTX = MonoidHom.id _ := pushoutT.ext
    (by rw [MonoidHom.comp_assoc, mapTXLeft, mapXTLeft]; rfl)
    (by rw [MonoidHom.comp_assoc, mapTXRight, mapXTRight]; rfl)
  exact { toFun := mapXT, invFun := mapTX, left_inv := DFunLike.congr_fun roundTripX,
          right_inv := DFunLike.congr_fun roundTripT, map_mul' := mapXT.map_mul }

section Reduced
open Monoid.CoprodI

theorem alternating (a : U) (b : V) (aNotOne : a ≠ 1) (bNotOne : b ≠ 1) :
    (inl a * inr b : Monoid.Coprod U V) ≠ inr b * inl a ∧
      Function.Injective (fun n : ℕ => (inl a * inr b : Monoid.Coprod U V)^n) := by
  classical
  let factors : Bool → Type u := fun i => if i then U else V
  letI : ∀ i, Group (factors i) := by intro i; cases i <;> first | exact ‹Group U› | exact ‹Group V›
  let toIndexed : Monoid.Coprod U V →* Monoid.CoprodI factors :=
    Monoid.Coprod.lift (of (M := factors) (i := true)) (of (M := factors) (i := false))
  let leftLetter : factors true := a
  let rightLetter : factors false := b
  have leftNotOne : leftLetter ≠ 1 := aNotOne
  have rightNotOne : rightLetter ≠ 1 := bNotOne
  let pairProduct := (inl a * inr b : Monoid.Coprod U V)
  have mapPair : toIndexed pairProduct = of leftLetter * of rightLetter := map_mul toIndexed _ _
  have uniqueWord : Function.Injective (Word.prod : Word factors → Monoid.CoprodI factors) :=
    (Word.equiv (M := factors)).symm.injective
  have powerWord (n : ℕ) : ∃ word : Word factors, word.fstIdx ≠ some false ∧
      word.toList.length = 2*n ∧ word.prod = toIndexed (pairProduct^n) := by
    induction n with
    | zero => exact ⟨Word.empty,by simp [Word.fstIdx],rfl,by simp⟩
    | succ n ih =>
      obtain ⟨word, notRightFirst, wordLength, wordProduct⟩ := ih
      exact ⟨Word.cons leftLetter (Word.cons rightLetter word notRightFirst rightNotOne)
        (by simp) leftNotOne, by simp, by simp [wordLength]; omega,
        by simp [wordProduct, pow_succ', mapPair, mul_assoc]⟩
  constructor
  · intro commute
    obtain ⟨word, notRightFirst, _, wordProduct⟩ := powerWord 1
    let reversedWord : Word factors := Word.cons rightLetter
      (Word.cons leftLetter Word.empty (by simp [Word.fstIdx]) leftNotOne) (by simp) rightNotOne
    have sameWord : word = reversedWord := uniqueWord (by
      rw [wordProduct, pow_one, show pairProduct = _ from commute, map_mul]
      simp [reversedWord]
      rfl)
    exact notRightFirst (by rw [sameWord]; simp [reversedWord])
  · intro m n equalPowers
    obtain ⟨wordM, _, lengthM, productM⟩ := powerWord m
    obtain ⟨wordN, _, lengthN, productN⟩ := powerWord n
    have sameWord := uniqueWord (productM.trans ((congrArg toIndexed equalPowers).trans productN.symm))
    rw [sameWord, lengthN] at lengthM
    omega

theorem exercise_7_2_118_nonabelian (U V : Type u) [Group U] [Group V]
    [Nontrivial U] [Nontrivial V] :
    ∃ a b : Monoid.Coprod U V, a * b ≠ b * a := by
  obtain ⟨a, aNotOne⟩ := exists_ne (1 : U)
  obtain ⟨b, bNotOne⟩ := exists_ne (1 : V)
  exact ⟨_, _, (alternating a b aNotOne bNotOne).1⟩
abbrev FreeSumNonabelian := exercise_7_2_118_nonabelian

theorem exercise_7_2_118_infinite (U V : Type u) [Group U] [Group V]
    [Nontrivial U] [Nontrivial V] : Infinite (Monoid.Coprod U V) := by
  obtain ⟨a, aNotOne⟩ := exists_ne (1 : U)
  obtain ⟨b, bNotOne⟩ := exists_ne (1 : V)
  exact Infinite.of_injective _ (alternating a b aNotOne bNotOne).2
abbrev FreeSumInfinite := exercise_7_2_118_infinite
end Reduced

end Laures.ABasicCourseInTopology.Chapter07
