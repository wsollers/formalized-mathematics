import Laures.ABasicCourseInTopology.Chapter02.Projective
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Instances.Matrix

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Chapter02 Matrix Topology

abbrev SpecialUnitary := specialUnitaryGroup (Fin 2) ℂ
abbrev Rotation := specialOrthogonalGroup (Fin 3) ℝ

/-- The quaternion coordinates of a two by two matrix, read from its first row. -/
def quaternionOf (A : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![(A 0 0).re,(A 0 0).im,(A 0 1).re,(A 0 1).im]

def unitaryOf (q : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q 0,q 1⟩,⟨q 2,q 3⟩; ⟨-q 2,q 3⟩,⟨q 0,-q 1⟩]

/-- Conjugation by a quaternion on the imaginary quaternions. -/
def conjugation (q : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q 0^2+q 1^2-q 2^2-q 3^2, 2*(q 1*q 2-q 0*q 3), 2*(q 1*q 3+q 0*q 2);
     2*(q 1*q 2+q 0*q 3), q 0^2-q 1^2+q 2^2-q 3^2, 2*(q 2*q 3-q 0*q 1);
     2*(q 1*q 3-q 0*q 2), 2*(q 2*q 3+q 0*q 1), q 0^2-q 1^2-q 2^2+q 3^2]

def quaternionNorm (q : Fin 4 → ℝ) : ℝ := q 0^2+q 1^2+q 2^2+q 3^2

theorem unitaryOf_mem (q : Fin 4 → ℝ) (unit : quaternionNorm q = 1) :
    unitaryOf q ∈ specialUnitaryGroup (Fin 2) ℂ := by
  unfold quaternionNorm at unit
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [unitaryOf,Matrix.mul_apply,Fin.sum_univ_two,star_apply] <;> linarith
  · rw [det_fin_two]
    apply Complex.ext <;> simp [unitaryOf] <;> linarith

theorem unitary_form (A : SpecialUnitary) :
    unitaryOf (quaternionOf A.val) = A.val ∧ quaternionNorm (quaternionOf A.val) = 1 := by
  obtain ⟨A,inside⟩ := A
  obtain ⟨unitary,determinant⟩ := mem_specialUnitaryGroup_iff.mp inside
  have inverse : star A = adjugate A := by
    calc star A = star A * (A * adjugate A) := by rw [mul_adjugate,determinant,one_smul,mul_one]
      _ = adjugate A := by rw [← mul_assoc,mem_unitaryGroup_iff'.mp unitary,one_mul]
  rw [adjugate_fin_two] at inverse
  have e₀ := congrFun (congrFun inverse 0) 0
  have e₁ := congrFun (congrFun inverse 1) 0
  simp only [star_apply,of_apply,cons_val',cons_val_zero,cons_val_one,cons_val_fin_one] at e₀ e₁
  have r₀ := congrArg Complex.re e₀
  have i₀ := congrArg Complex.im e₀
  have r₁ := congrArg Complex.re e₁
  have i₁ := congrArg Complex.im e₁
  simp at r₀ i₀ r₁ i₁
  have d := congrArg Complex.re ((det_fin_two A).symm.trans determinant)
  simp at d
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [unitaryOf,quaternionOf] <;> linarith
  · simp only [quaternionNorm,quaternionOf,cons_val]
    rw [← r₀,← i₀] at d
    have s : (A 1 0).re = -(A 0 1).re := by linarith
    have t : (A 1 0).im = (A 0 1).im := by linarith
    rw [s,t] at d
    nlinarith

theorem conjugation_mul (A B : SpecialUnitary) :
    conjugation (quaternionOf (A.val * B.val)) =
      conjugation (quaternionOf A.val) * conjugation (quaternionOf B.val) := by
  have first := (unitary_form A).1
  have second := (unitary_form B).1
  generalize quaternionOf A.val = p at first ⊢
  generalize quaternionOf B.val = q at second ⊢
  rw [← first,← second]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugation,quaternionOf,unitaryOf,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three] <;> ring

theorem conjugation_mem (q : Fin 4 → ℝ) (unit : quaternionNorm q = 1) :
    conjugation q ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  have unitSquare : quaternionNorm q ^ 2 = 1 := by rw [unit,one_pow]
  have unitCube : quaternionNorm q ^ 3 = 1 := by rw [unit,one_pow]
  unfold quaternionNorm at unitSquare unitCube
  rw [mem_specialOrthogonalGroup_iff,mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [conjugation,Matrix.mul_apply,Fin.sum_univ_three] <;>
      first | ring1 | linear_combination unitSquare
  · rw [det_fin_three]
    simp only [conjugation,of_apply,cons_val]
    linear_combination unitCube

/-- Four times the products of the quaternion coordinates, recovered linearly from a rotation. -/
def recovery (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1+R 0 0+R 1 1+R 2 2, R 2 1-R 1 2, R 0 2-R 2 0, R 1 0-R 0 1;
     R 2 1-R 1 2, 1+R 0 0-R 1 1-R 2 2, R 0 1+R 1 0, R 0 2+R 2 0;
     R 0 2-R 2 0, R 0 1+R 1 0, 1-R 0 0+R 1 1-R 2 2, R 1 2+R 2 1;
     R 1 0-R 0 1, R 0 2+R 2 0, R 1 2+R 2 1, 1-R 0 0-R 1 1+R 2 2]

theorem recovery_conjugation (q : Fin 4 → ℝ) (unit : quaternionNorm q = 1) (i j : Fin 4) :
    recovery (conjugation q) i j = 4 * (q i * q j) := by
  unfold quaternionNorm at unit
  fin_cases i <;> fin_cases j <;> simp [recovery,conjugation] <;>
    first | ring1 | linear_combination -unit

theorem recovery_rank_one (R : Rotation) (i j k : Fin 4) :
    recovery R.val i j * recovery R.val i k = recovery R.val i i * recovery R.val j k := by
  obtain ⟨R,inside⟩ := R
  obtain ⟨orthogonal,determinant⟩ := mem_specialOrthogonalGroup_iff.mp inside
  have rows := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp orthogonal
  have columns := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp orthogonal
  have inverse : star R = adjugate R := by
    calc star R = star R * (R * adjugate R) := by rw [mul_adjugate,determinant,one_smul,mul_one]
      _ = adjugate R := by rw [← mul_assoc,show star R * R = 1 from columns,one_mul]
  change recovery R i j * recovery R i k = recovery R i i * recovery R j k
  have row (a b) := congrFun (congrFun rows a) b
  have column (a b) := congrFun (congrFun columns a) b
  have cofactor (a b) := congrFun (congrFun inverse a) b
  have r₀₀ := row 0 0
  have r₀₁ := row 0 1
  have r₀₂ := row 0 2
  have r₁₁ := row 1 1
  have r₁₂ := row 1 2
  have r₂₂ := row 2 2
  have c₀₀ := column 0 0
  have c₀₁ := column 0 1
  have c₀₂ := column 0 2
  have c₁₁ := column 1 1
  have c₁₂ := column 1 2
  have c₂₂ := column 2 2
  have a₀₀ := cofactor 0 0
  have a₀₁ := cofactor 0 1
  have a₀₂ := cofactor 0 2
  have a₁₀ := cofactor 1 0
  have a₁₁ := cofactor 1 1
  have a₁₂ := cofactor 1 2
  have a₂₀ := cofactor 2 0
  have a₂₁ := cofactor 2 1
  have a₂₂ := cofactor 2 2
  clear row column cofactor inverse rows columns orthogonal determinant inside
  simp [Matrix.mul_apply,Fin.sum_univ_three] at r₀₀ r₀₁ r₀₂ r₁₁ r₁₂ r₂₂ c₀₀ c₀₁ c₀₂ c₁₁ c₁₂ c₂₂
  simp [adjugate_fin_three] at a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [recovery] <;>
    first | ring1 | linarith

theorem conjugation_surjective (R : Rotation) :
    ∃ q, quaternionNorm q = 1 ∧ conjugation q = R.val := by
  let K := recovery R.val
  have positive : ∃ i, 0 < K i i := by
    by_contra! negative
    have n₀ := negative 0
    have n₁ := negative 1
    have n₂ := negative 2
    have n₃ := negative 3
    simp [K,recovery] at n₀ n₁ n₂ n₃
    linarith
  obtain ⟨i,positive⟩ := positive
  let q (j : Fin 4) := K i j / (2 * √(K i i))
  have products (j k) : q j * q k = K j k / 4 := by
    have square := Real.mul_self_sqrt positive.le
    have root := (Real.sqrt_pos.mpr positive).ne'
    have rank : K i j * K i k = K i i * K j k := recovery_rank_one R i j k
    change K i j / (2 * √(K i i)) * (K i k / (2 * √(K i i))) = _
    rw [div_mul_div_comm,rank,show 2 * √(K i i) * (2 * √(K i i)) = K i i * 4 by linarith,
      mul_div_mul_left _ _ positive.ne']
  refine ⟨q,?_,?_⟩
  · simp only [quaternionNorm,pow_two,products]
    simp [K,recovery]
    ring
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [conjugation,pow_two,products] <;>
      simp [K,recovery] <;> ring

theorem conjugation_fibers {q r : Fin 4 → ℝ} (unit : quaternionNorm q = 1)
    (unit' : quaternionNorm r = 1) : conjugation q = conjugation r ↔ q = r ∨ q = -r := by
  constructor
  · intro same
    have products (i j) : q i * q j = r i * r j := by
      have := recovery_conjugation q unit i j
      rw [same,recovery_conjugation r unit' i j] at this
      linarith
    have nonzero : ∃ i, r i ≠ 0 := by
      by_contra! zero
      simp [quaternionNorm,zero] at unit'
    obtain ⟨i,nonzero⟩ := nonzero
    rcases mul_self_eq_mul_self_iff.mp (products i i) with equal|opposite
    · exact Or.inl (funext fun j => mul_left_cancel₀ nonzero (by rw [← products i j,equal]))
    · refine Or.inr (funext fun j => mul_left_cancel₀ nonzero ?_)
      have := products i j
      rw [opposite] at this
      simp only [Pi.neg_apply]
      linarith
  · rintro (rfl|rfl)
    · rfl
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [conjugation]

/-- The spin homomorphism. -/
def spin : SpecialUnitary →* Rotation where
  toFun A := ⟨conjugation (quaternionOf A.val),conjugation_mem _ (unitary_form A).2⟩
  map_one' := Subtype.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjugation,quaternionOf])
  map_mul' A B := Subtype.ext (conjugation_mul A B)

theorem spin_surjective : Function.Surjective spin := by
  intro R
  obtain ⟨q,unit,image⟩ := conjugation_surjective R
  refine ⟨⟨unitaryOf q,unitaryOf_mem q unit⟩,Subtype.ext ?_⟩
  have coordinates : quaternionOf (unitaryOf q) = q := by
    ext i
    fin_cases i <;> rfl
  change conjugation (quaternionOf (unitaryOf q)) = R.val
  rw [coordinates,image]

theorem quaternionOf_injective {A B : SpecialUnitary}
    (same : quaternionOf A.val = quaternionOf B.val) : A = B :=
  Subtype.ext ((unitary_form A).1.symm.trans ((congrArg unitaryOf same).trans (unitary_form B).1))

def minusOne : SpecialUnitary := ⟨-1,by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff]
  exact ⟨by simp,by simp [det_fin_two]⟩⟩

theorem spin_fibers (A B : SpecialUnitary) : spin A = spin B ↔ A = B ∨ A = minusOne * B := by
  have negative : quaternionOf (minusOne * B).val = -quaternionOf B.val := by
    change quaternionOf ((-1) * B.val) = _
    ext i
    fin_cases i <;> simp [quaternionOf]
  rw [Subtype.ext_iff]
  change conjugation (quaternionOf A.val) = conjugation (quaternionOf B.val) ↔ _
  rw [conjugation_fibers (unitary_form A).2 (unitary_form B).2,← negative]
  exact or_congr ⟨quaternionOf_injective,fun h => by rw [h]⟩ ⟨quaternionOf_injective,fun h => by rw [h]⟩

theorem spin_continuous : Continuous spin := by
  apply Continuous.subtype_mk
  have entry (i j) : Continuous fun A : SpecialUnitary => A.val i j :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have coordinate : Continuous fun A : SpecialUnitary => quaternionOf A.val := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp (entry 0 0)
    · exact Complex.continuous_im.comp (entry 0 0)
    · exact Complex.continuous_re.comp (entry 0 1)
    · exact Complex.continuous_im.comp (entry 0 1)
  have formula : Continuous conjugation := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [conjugation] <;> fun_prop
  exact formula.comp coordinate

/-- The special unitary group of rank two is the round three-sphere. -/
def unitarySphere : SpecialUnitary ≃ₜ ↥(UnitSphere 3) where
  toFun A := ⟨WithLp.toLp 2 (quaternionOf A.val),by
    change ‖WithLp.toLp 2 (quaternionOf A.val)‖ = 1
    rw [EuclideanSpace.norm_eq,Real.sqrt_eq_one,← (unitary_form A).2]
    simp [Fin.sum_univ_four,quaternionNorm]⟩
  invFun x := ⟨unitaryOf x.val.ofLp,unitaryOf_mem _ (by
    have unit : ‖x.val‖ = 1 := x.property
    rw [EuclideanSpace.norm_eq,Real.sqrt_eq_one] at unit
    simpa [Fin.sum_univ_four,quaternionNorm] using unit)⟩
  left_inv A := Subtype.ext (unitary_form A).1
  right_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    have entry (i j) : Continuous fun A : SpecialUnitary => A.val i j :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp (entry 0 0)
    · exact Complex.continuous_im.comp (entry 0 0)
    · exact Complex.continuous_re.comp (entry 0 1)
    · exact Complex.continuous_im.comp (entry 0 1)
  continuous_invFun := by
    apply Continuous.subtype_mk
    have coordinate (i : Fin 4) : Continuous fun x : ↥(UnitSphere 3) => x.val.ofLp i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    apply continuous_matrix
    intro i j
    have build {f g : ↥(UnitSphere 3) → ℝ} (hf : Continuous f) (hg : Continuous g) :
        Continuous fun x => (⟨f x,g x⟩ : ℂ) := Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
    fin_cases i <;> fin_cases j
    · exact build (coordinate 0) (coordinate 1)
    · exact build (coordinate 2) (coordinate 3)
    · exact build (coordinate 2).neg (coordinate 3)
    · exact build (coordinate 0) (coordinate 1).neg

end Laures.ABasicCourseInTopology.Chapter08
