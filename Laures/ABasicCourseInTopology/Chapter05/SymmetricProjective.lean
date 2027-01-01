import Laures.ABasicCourseInTopology.Chapter05.Weyl
import Laures.ABasicCourseInTopology.Chapter03.QuotientSeparation
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Chapter02 Chapter03 Set Topology Polynomial Projectivization
open scoped Classical

-- Families with the same values, counted with multiplicity, differ by a permutation.
lemma permutationOfCounts {n : ℕ} {L : Type*} (x y : Fin n → L)
    (same : Finset.univ.val.map x = Finset.univ.val.map y) :
    ∃ σ : Equiv.Perm (Fin n), permute x σ = y := by
  have fibers (line : L) : Nonempty ({i // y i = line} ≃ {i // x i = line}) := by
    apply Fintype.card_eq.mp
    have counts := congrArg (Multiset.count line) same
    rw [Multiset.count_map,Multiset.count_map] at counts
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa only [Finset.card_def,Finset.filter_val,eq_comm] using counts.symm
  let e (line : L) := (fibers line).some
  refine ⟨(Equiv.sigmaFiberEquiv y).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv x)),funext fun i => ?_⟩
  exact (e (y i) ⟨i,rfl⟩).property

lemma enumerate {n : ℕ} {L : Type*} (values : Multiset L) (size : values.card = n) :
    ∃ x : Fin n → L, Finset.univ.val.map x = values := by
  subst size
  refine Quotient.inductionOn values fun list => ⟨list.get,?_⟩
  change ((List.finRange list.length).map list.get : Multiset L) = list
  rw [List.map_get_finRange]

namespace SymmetricProjective

abbrev Pair := {v : EuclideanSpace ℂ (Fin 2) // v ≠ 0}

def line (v : Pair) : ComplexProjective 1 := mk ℂ v.val v.property

def factor (v : EuclideanSpace ℂ (Fin 2)) : ℂ[X] := C (v 0) * X + C (v 1)

lemma factorDegree (v : EuclideanSpace ℂ (Fin 2)) : (factor v).natDegree ≤ 1 := natDegree_linear_le

lemma factorLeading (v : EuclideanSpace ℂ (Fin 2)) : (factor v).coeff 1 = v 0 := by
  simp [factor,coeff_C]

lemma factorConstant (v : EuclideanSpace ℂ (Fin 2)) : (factor v).coeff 0 = v 1 := by
  simp [factor]

lemma factorNonzero (v : Pair) : factor v.val ≠ 0 := by
  intro zero
  apply v.property
  ext i
  fin_cases i
  · exact (factorLeading v.val).symm.trans (by rw [zero]; rfl)
  · exact (factorConstant v.val).symm.trans (by rw [zero]; rfl)

lemma factorScale (v w : Pair) (same : line v = line w) :
    ∃ a : ℂ, a ≠ 0 ∧ factor v.val = C a * factor w.val := by
  obtain ⟨a,equal⟩ := (mk_eq_mk_iff ℂ _ _ _ _).mp same
  refine ⟨a,a.ne_zero,?_⟩
  rw [← equal]
  change C ((a:ℂ) * w.val 0) * X + C ((a:ℂ) * w.val 1) = _
  simp only [factor,C_mul]
  ring

lemma lineOfCross (v w : Pair) (cross : v.val 0 * w.val 1 = v.val 1 * w.val 0) : line v = line w := by
  apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
  by_cases first : w.val 0 = 0
  · have second : w.val 1 ≠ 0 := fun zero => w.property (by ext i; fin_cases i <;> assumption)
    have vanish : v.val 0 = 0 := by
      rw [first,mul_zero] at cross
      exact (mul_eq_zero.mp cross).resolve_right second
    refine ⟨v.val 1 / w.val 1,?_⟩
    ext i
    fin_cases i
    · change v.val 1 / w.val 1 * w.val 0 = v.val 0
      rw [first,vanish,mul_zero]
    · exact div_mul_cancel₀ _ second
  · refine ⟨v.val 0 / w.val 0,?_⟩
    ext i
    fin_cases i
    · exact div_mul_cancel₀ _ first
    · change v.val 0 / w.val 0 * w.val 1 = v.val 1
      rw [div_mul_eq_mul_div,cross,mul_div_assoc,div_self first,mul_one]

-- A common zero of the two forms, possibly at infinity, gives a common line.
lemma commonLine (S T : Multiset Pair) (w : Pair) (inside : w ∈ T) (size : S.card = T.card) (c : ℂ)
    (same : (S.map fun v => factor v.val).prod = C c * (T.map fun v => factor v.val).prod) :
    ∃ v ∈ S, line v = line w := by
  by_cases first : w.val 0 = 0
  · have top (U : Multiset Pair) : (U.map fun v => factor v.val).prod.coeff U.card =
        (U.map fun v => v.val 0).prod := by
      have formula := coeff_multiset_prod_of_natDegree_le (U.map fun v => factor v.val) 1 (by
        intro p member
        obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp member
        exact factorDegree v.val)
      rw [Multiset.card_map,mul_one,Multiset.map_map] at formula
      refine formula.trans (congrArg Multiset.prod (Multiset.map_congr rfl fun v _ => ?_))
      exact factorLeading v.val
    have leading := congrArg (fun p : ℂ[X] => p.coeff S.card) same
    change _ = (C c * _).coeff S.card at leading
    rw [coeff_C_mul,top,size,top,Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨w,inside,first⟩),
      mul_zero] at leading
    obtain ⟨v,member,zero⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp leading)
    refine ⟨v,member,lineOfCross v w ?_⟩
    rw [zero,first,zero_mul,mul_zero]
  · let root := -(w.val 1 / w.val 0)
    have value (v : Pair) : (factor v.val).eval root = v.val 0 * root + v.val 1 := by simp [factor]
    have vanish : (factor w.val).eval root = 0 := by
      rw [value]
      simp only [root]
      field_simp
      ring
    have evaluated := congrArg (fun p : ℂ[X] => p.eval root) same
    change _ = (C c * _).eval root at evaluated
    rw [eval_mul,eval_multiset_prod,eval_multiset_prod,Multiset.map_map,Multiset.map_map,
      Multiset.prod_eq_zero (s := T.map _) (Multiset.mem_map.mpr ⟨w,inside,vanish⟩),mul_zero] at evaluated
    obtain ⟨v,member,zero⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp evaluated)
    refine ⟨v,member,lineOfCross v w ?_⟩
    have zero : v.val 0 * root + v.val 1 = 0 := (value v).symm.trans zero
    simp only [root] at zero
    field_simp at zero
    linear_combination -zero

lemma linesOfProduct (T : Multiset Pair) : ∀ (S : Multiset Pair) (_ : S.card = T.card) (c : ℂ) (_ : c ≠ 0)
    (_ : (S.map fun v => factor v.val).prod = C c * (T.map fun v => factor v.val).prod),
    S.map line = T.map line := by
  induction T using Multiset.induction_on with
  | empty =>
    intro S size _ _ _
    rw [Multiset.card_eq_zero.mp size]
  | cons w T earlier =>
    intro S size c nonzero same
    obtain ⟨v,member,equal⟩ := commonLine S (w ::ₘ T) w (Multiset.mem_cons_self w T) size c same
    obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem member
    obtain ⟨a,unit,scaled⟩ := factorScale v w equal
    rw [Multiset.map_cons,Multiset.map_cons,equal]
    congr 1
    refine earlier R (by simpa using size) (a⁻¹*c) (mul_ne_zero (inv_ne_zero unit) nonzero) ?_
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,scaled] at same
    apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr unit) (factorNonzero w))
    rw [same]
    have cancel : (C a * C (a⁻¹*c) : ℂ[X]) = C c := by
      rw [← C_mul,mul_inv_cancel_left₀ unit]
    calc
      _ = C c * (factor w.val * (T.map fun v => factor v.val).prod) := rfl
      _ = (C a * C (a⁻¹*c)) * (factor w.val * (T.map fun v => factor v.val).prod) := by rw [cancel]
      _ = _ := by ring

variable {n : ℕ}

def form (v : Fin n → EuclideanSpace ℂ (Fin 2)) : ℂ[X] := ∏ i, factor (v i)

lemma formDegree (v : Fin n → EuclideanSpace ℂ (Fin 2)) : (form v).natDegree ≤ n := by
  refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => factorDegree (v i)).trans ?_)
  simp

lemma formNonzero (v : Fin n → Pair) : form (fun i => (v i).val) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => factorNonzero (v i)

def coefficients (v : Fin n → EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin (n+1)) :=
  WithLp.toLp 2 fun j => (form v).coeff (n-j.val)

lemma polynomialsAgree (p q : ℂ[X]) (small : p.natDegree ≤ n) (small' : q.natDegree ≤ n)
    (same : ∀ j : Fin (n+1), p.coeff (n-j.val) = q.coeff (n-j.val)) : p = q := by
  ext m
  by_cases bounded : m ≤ n
  · have entry := same ⟨n-m,by omega⟩
    change p.coeff (n-(n-m)) = q.coeff (n-(n-m)) at entry
    rwa [Nat.sub_sub_self bounded] at entry
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

lemma coefficientsNonzero (v : Fin n → Pair) : coefficients (fun i => (v i).val) ≠ 0 := by
  intro zero
  refine formNonzero v (polynomialsAgree _ 0 (formDegree _) (by simp) fun j => ?_)
  rw [coeff_zero]
  exact congrArg (fun c : EuclideanSpace ℂ (Fin (n+1)) => c j) zero

lemma continuousCoefficients :
    Continuous (coefficients : (Fin n → EuclideanSpace ℂ (Fin 2)) → _) := by
  have partialProducts (s : Finset (Fin n)) : ∀ m, Continuous
      fun v : Fin n → EuclideanSpace ℂ (Fin 2) => (∏ i ∈ s, factor (v i)).coeff m := by
    induction s using Finset.induction_on with
    | empty => exact fun m => by simpa using continuous_const
    | insert i s outside earlier =>
      intro m
      simp only [Finset.prod_insert outside,coeff_mul]
      refine continuous_finsetSum _ fun pair _ => Continuous.mul ?_ (earlier _)
      have entry (j : Fin 2) : Continuous fun v : Fin n → EuclideanSpace ℂ (Fin 2) => v i j :=
        (EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp (continuous_apply i)
      simp only [factor,coeff_add,coeff_C_mul,coeff_X,coeff_C]
      refine ((entry 0).mul continuous_const).add ?_
      split_ifs
      · exact entry 1
      · exact continuous_const
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => partialProducts _ _)

def projectiveForm (v : Fin n → Pair) : ComplexProjective n :=
  mk ℂ (coefficients fun i => (v i).val) (coefficientsNonzero v)

lemma projectiveFormSame (v w : Fin n → Pair) (c : ℂ)
    (same : form (fun i => (v i).val) = C c * form fun i => (w i).val) :
    projectiveForm v = projectiveForm w := by
  apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨c,?_⟩
  ext j
  change c * (form _).coeff (n-j.val) = (form _).coeff (n-j.val)
  rw [same,coeff_C_mul]

lemma scaleOfProjective (v w : Fin n → Pair) (same : projectiveForm v = projectiveForm w) :
    ∃ c : ℂ, c ≠ 0 ∧ form (fun i => (v i).val) = C c * form fun i => (w i).val := by
  obtain ⟨c,equal⟩ := (mk_eq_mk_iff ℂ _ _ _ _).mp same
  refine ⟨c,c.ne_zero,polynomialsAgree _ _ (formDegree _) ((natDegree_C_mul_le _ _).trans (formDegree _))
    fun j => ?_⟩
  rw [coeff_C_mul]
  exact (congrArg (fun c : EuclideanSpace ℂ (Fin (n+1)) => c j) equal).symm

lemma formAsMultiset (v : Fin n → Pair) :
    form (fun i => (v i).val) = ((Finset.univ.val.map v).map fun v => factor v.val).prod := by
  rw [Multiset.map_map]
  rfl

def representative (l : ComplexProjective 1) : Pair := ⟨l.rep,l.rep_nonzero⟩

lemma representativeLine (l : ComplexProjective 1) : line (representative l) = l := mk_rep l

def multiply (x : Fin n → ComplexProjective 1) : ComplexProjective n :=
  projectiveForm fun i => representative (x i)

lemma multiplyLines (v : Fin n → Pair) : multiply (fun i => line (v i)) = projectiveForm v := by
  choose a _ scaled using fun i => factorScale (representative (line (v i))) (v i) (representativeLine _)
  refine projectiveFormSame _ _ (∏ i, a i) ?_
  simp only [form,scaled,Finset.prod_mul_distrib,map_prod]

lemma multiplyPermute (x : Fin n → ComplexProjective 1) (σ : Equiv.Perm (Fin n)) :
    multiply x = multiply (permute x σ) := by
  refine projectiveFormSame _ _ 1 ?_
  rw [C_1,one_mul]
  exact (Equiv.prod_comp σ fun i => factor (representative (x i)).val).symm

lemma multiplyInjective (x y : Fin n → ComplexProjective 1) (same : multiply x = multiply y) :
    ∃ σ, permute x σ = y := by
  apply permutationOfCounts
  obtain ⟨c,nonzero,equal⟩ := scaleOfProjective _ _ same
  rw [formAsMultiset,formAsMultiset] at equal
  have lines := linesOfProduct _ _ (by simp) c nonzero equal
  rw [Multiset.map_map,Multiset.map_map] at lines
  simpa only [Function.comp_def,representativeLine] using lines

-- Finite roots supply the factors with first coefficient one; the degree drop
-- supplies factors equal to the second coordinate.
lemma multiplySurjective : Function.Surjective (multiply (n := n)) := by
  intro point
  let c := point.rep
  let p : ℂ[X] := ∑ j : Fin (n+1), C (c j) * X ^ (n-j.val)
  have coefficient (j : Fin (n+1)) : p.coeff (n-j.val) = c j := by
    simp only [p,finsetSum_coeff,coeff_C_mul,coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl,mul_one]
    · intro i _ different
      rw [if_neg (fun equal => different (Fin.ext (by omega))),mul_zero]
    · exact fun missing => (missing (Finset.mem_univ j)).elim
  have small : p.natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  have nonzero : p ≠ 0 := by
    intro zero
    apply point.rep_nonzero
    ext j
    exact (coefficient j).symm.trans (by rw [zero]; rfl)
  let finitePair (r : ℂ) : Pair := ⟨WithLp.toLp 2 ![1,-r],fun zero =>
    one_ne_zero (congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) zero)⟩
  let infinitePair : Pair := ⟨WithLp.toLp 2 ![0,1],fun zero =>
    one_ne_zero (congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) zero)⟩
  have finiteFactor (r : ℂ) : factor (finitePair r).val = X - C r := by
    change C 1 * X + C (-r) = X - C r
    rw [C_1,one_mul,C_neg,sub_eq_add_neg]
  have infiniteFactor : factor infinitePair.val = 1 := by
    change C 0 * X + C 1 = 1
    rw [C_0,C_1,zero_mul,zero_add]
  have size : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨v,values⟩ := enumerate (n := n)
    (p.roots.map finitePair + Multiset.replicate (n-p.natDegree) infinitePair) (by
      rw [Multiset.card_add,Multiset.card_map,Multiset.card_replicate,size]
      omega)
  have product : p = C p.leadingCoeff * form fun i => (v i).val := by
    rw [formAsMultiset,values,Multiset.map_add,Multiset.prod_add,Multiset.map_map,
      Multiset.map_replicate,Multiset.prod_replicate,infiniteFactor,one_pow,mul_one]
    simp only [Function.comp_def,finiteFactor]
    exact (C_leadingCoeff_mul_prod_multiset_X_sub_C size).symm
  refine ⟨fun i => line (v i),(multiplyLines v).trans ?_⟩
  rw [← point.mk_rep]
  apply Eq.symm
  apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨p.leadingCoeff,?_⟩
  ext j
  change p.leadingCoeff * (form _).coeff (n-j.val) = c j
  rw [← coefficient j]
  conv_rhs => rw [product]
  rw [coeff_C_mul]

def sphereLines (v : Fin n → ↥(Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) (i : Fin n) : Pair :=
  ⟨(v i).val,fun zero => by
    have unit := mem_sphere_zero_iff_norm.mp (v i).property
    rw [zero,norm_zero] at unit
    exact zero_ne_one unit⟩

lemma continuousSphereLines : Continuous fun (v : Fin n → ↥(Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1))
    i => line (sphereLines v i) := by
  refine continuous_pi fun i => (lineProjection ℂ (EuclideanSpace ℂ (Fin 2))).continuous.comp
    (Continuous.subtype_mk ?_ _)
  change Continuous fun v : Fin n → ↥(Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) => (v i).val
  exact continuous_subtype_val.comp (continuous_apply i)

lemma sphereLinesSurjective : Function.Surjective
    fun (v : Fin n → ↥(Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) i => line (sphereLines v i) := by
  intro x
  have nonzero (i) : ‖(x i).rep‖ ≠ 0 := norm_ne_zero_iff.mpr (x i).rep_nonzero
  refine ⟨fun i => ⟨((‖(x i).rep‖⁻¹ : ℝ) : ℂ) • (x i).rep,?_⟩,funext fun i => ?_⟩
  · rw [mem_sphere_zero_iff_norm,norm_smul,Complex.norm_real,norm_inv,norm_norm,
      inv_mul_cancel₀ (nonzero i)]
  · refine Eq.trans ?_ (x i).mk_rep
    exact (mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨_,rfl⟩

instance linesCompact : CompactSpace (Fin n → ComplexProjective 1) :=
  letI : CompactSpace ↥(Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  sphereLinesSurjective.compactSpace continuousSphereLines

lemma continuousMultiply : Continuous (multiply (n := n)) := by
  letI : CompactSpace ↥(Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI := exercise_3_2_62_complex 1
  have quotient := continuousSphereLines.isClosedMap.isQuotientMap
    (continuousSphereLines (n := n)) sphereLinesSurjective
  have vectors : Continuous fun (v : Fin n → ↥(Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) i =>
      (v i).val := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  apply quotient.continuous_iff.mpr
  refine ((lineProjection ℂ (EuclideanSpace ℂ (Fin (n+1)))).continuous.comp
    (Continuous.subtype_mk (continuousCoefficients.comp vectors)
      fun v => coefficientsNonzero (sphereLines v))).congr fun v => ?_
  exact (multiplyLines (sphereLines v)).symm

end SymmetricProjective

open SymmetricProjective in
-- `n` factors, not `n + 1`, because of Errata Laures-014.
theorem p103_l17 (n : ℕ) : ∃ e : SymmetricPower n (ComplexProjective 1) ≃ₜ ComplexProjective n,
    ∀ (v : Fin n → EuclideanSpace ℂ (Fin 2)) (nonzero : ∀ i, v i ≠ 0) (c : EuclideanSpace ℂ (Fin (n+1))),
      (∀ x y : ℂ, ∏ i, (v i 0*x+v i 1*y) = ∑ j, c j*x^(n-j.val)*y^j.val) →
      ∃ product : c ≠ 0, e (Quotient.mk (symRel n (ComplexProjective 1)) fun i => mk ℂ (v i) (nonzero i)) =
        mk ℂ c product := by
  let descend : SymmetricPower n (ComplexProjective 1) → ComplexProjective n := Quotient.lift multiply (by
    rintro x _ ⟨σ,rfl⟩
    exact multiplyPermute x σ)
  have bijective : Function.Bijective descend := by
    constructor
    · rintro ⟨x⟩ ⟨y⟩ same
      exact Quotient.sound (multiplyInjective x y same)
    · intro point
      obtain ⟨x,equal⟩ := multiplySurjective point
      exact ⟨Quotient.mk _ x,equal⟩
  have continuousDescend : Continuous descend :=
    (isQuotientMap_quotient_mk' (s := symRel n (ComplexProjective 1))).continuous_iff.mpr continuousMultiply
  letI : CompactSpace (SymmetricPower n (ComplexProjective 1)) :=
    inferInstanceAs (CompactSpace (Quotient (symRel n (ComplexProjective 1))))
  letI := exercise_3_2_62_complex n
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective descend bijective) continuousDescend,
    fun v nonzero c expansion => ?_⟩
  have same : coefficients v = c := by
    have polynomial : form v = ∑ j : Fin (n+1), C (c j) * X ^ (n-j.val) := by
      apply Polynomial.funext
      intro x
      have value := expansion x 1
      simp only [form,SymmetricProjective.factor,eval_prod,eval_finsetSum,eval_add,eval_mul,eval_C,eval_X,eval_pow]
      simpa using value
    ext j
    change (form v).coeff (n-j.val) = c j
    rw [polynomial]
    simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl,mul_one]
    · intro i _ different
      rw [if_neg (fun equal => different (Fin.ext (by omega))),mul_zero]
    · exact fun missing => (missing (Finset.mem_univ j)).elim
  subst same
  exact ⟨coefficientsNonzero fun i => ⟨v i,nonzero i⟩,multiplyLines fun i => ⟨v i,nonzero i⟩⟩
abbrev SymmetricPowerOfProjectiveLine := @p103_l17

end Laures.ABasicCourseInTopology.Chapter05
