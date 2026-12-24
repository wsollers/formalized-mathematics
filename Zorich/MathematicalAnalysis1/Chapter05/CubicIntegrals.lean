import Zorich.MathematicalAnalysis1.Chapter05.EllipticIntegrals

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set Polynomial QuarticReduction EllipticReduction

namespace CubicIntegral

-- PDF 344:107–345:4, using Exercise 5(a,b) on PDF 347:57–65.
-- The two signs cover the two sides of a real root r.
def axis (r σ t : ℝ) := r + σ*t^2

def quartic (P : ℝ[X]) (r σ : ℝ) :=
  C (P.coeff 3 * σ^3)*X^4 +
    (C ((3*P.coeff 3*r + P.coeff 2)*σ^2)*X^2 +
      C ((3*P.coeff 3*r^2 + 2*P.coeff 2*r + P.coeff 1)*σ))

lemma degree {P : ℝ[X]} (cubic : P.natDegree = 3) (r : ℝ) {σ : ℝ} (unit : σ ≠ 0) :
    (quartic P r σ).natDegree = 4 := by
  have leading : P.coeff 3 ≠ 0 := by
    rw [← cubic]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega))
  have high : (C (P.coeff 3 * σ^3)*X^4).natDegree = 4 := by
    rw [natDegree_C_mul_of_isUnit (mul_ne_zero leading (pow_ne_zero 3 unit)).isUnit,natDegree_X_pow]
  unfold quartic
  rw [natDegree_add_eq_left_of_natDegree_lt,high]
  rw [high]
  apply (natDegree_add_le _ _).trans_lt
  exact max_lt ((natDegree_C_mul_le _ _).trans_lt (by simp)) (by rw [natDegree_C]; decide)

lemma factor {P : ℝ[X]} (cubic : P.natDegree = 3) {r : ℝ} (root : P.IsRoot r)
    (σ t : ℝ) : P.eval (axis r σ t) = t^2 * (quartic P r σ).eval t := by
  have expansion (u : ℝ) : P.eval u = P.coeff 0 + P.coeff 1*u +
      P.coeff 2*u^2 + P.coeff 3*u^3 := by
    have equation := congrArg (eval u) P.as_sum_range_C_mul_X_pow
    rw [cubic] at equation
    simpa [Finset.sum_range_succ] using equation
  have vanishes := root.eq_zero
  rw [expansion] at vanishes
  rw [expansion]
  simp only [quartic,axis,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  linear_combination vanishes

-- Substitute x = r + σt² and y = t·√H(t) before evaluating the
-- rational function. Keep the denominator intact to preserve its poles.
def substitute (r σ : ℝ) : PlanePolynomial →ₐ[ℝ] PlanePolynomial :=
  let T := MvPolynomial.X true
  MvPolynomial.aeval (fun i : Bool =>
    if i then MvPolynomial.C r + MvPolynomial.C σ*T^2 else T*MvPolynomial.X false)

lemma value (r σ t y : ℝ) (P : PlanePolynomial) :
    planeValue t y (substitute r σ P) = planeValue (axis r σ t) (t*y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [substitute,planeValue]
  | add P Q left right => rw [map_add,map_add,left,right,map_add]
  | mul_X P i previous =>
    rw [map_mul,map_mul,previous,map_mul]
    cases i <;> simp [substitute,planeValue,axis]

def reduction (P H : ℝ[X]) (φ : ℝ → ℝ) (U : Set ℝ) : Prop :=
  H.natDegree = 4 ∧
  (∀ t ∈ U, HasDerivAt φ (deriv φ t) t ∧ deriv φ t ≠ 0 ∧
    (0 < P.eval (φ t) ↔ 0 < H.eval t)) ∧
  ∀ A B : PlanePolynomial, ∃ N D : PlanePolynomial, ∀ t ∈ U,
    let v := planeValue t (√(H.eval t))
    let w := planeValue (φ t) (√(P.eval (φ t)))
    (v D ≠ 0 ↔ w B ≠ 0) ∧ w A / w B * deriv φ t = v N / v D

lemma cubicReduction {P : ℝ[X]} (cubic : P.natDegree = 3) {r : ℝ} (root : P.IsRoot r)
    {σ : ℝ} (unit : σ ≠ 0) : reduction P (quartic P r σ) (axis r σ) (Ioi 0) := by
  have rate (t) : HasDerivAt (axis r σ) (2*σ*t) t := by
    convert! (((hasDerivAt_pow 2 t).const_mul σ).const_add r) using 1
    norm_num
    ring
  refine ⟨degree cubic r unit,?_,?_⟩
  · intro t positive
    rw [(rate t).deriv,factor cubic root]
    exact ⟨rate t,mul_ne_zero (mul_ne_zero two_ne_zero unit) (ne_of_gt positive),
      mul_pos_iff_of_pos_left (sq_pos_of_pos positive)⟩
  intro A B
  refine ⟨substitute r σ A * (MvPolynomial.C (2*σ) * MvPolynomial.X true),substitute r σ B,?_⟩
  intro t ht v w
  have radical : √(P.eval (axis r σ t)) = t * √((quartic P r σ).eval t) := by
    rw [factor cubic root]
    exact exercise_5_7_5_b (fun _ y => y) r t _ (le_of_lt ht)
  have original (Q) : v (substitute r σ Q) = w Q := by
    unfold v w
    rw [value,radical]
  have jacobian : v (MvPolynomial.C (2*σ) * MvPolynomial.X true) = 2*σ*t := by
    simp [v,planeValue]
  rw [map_mul,jacobian,original,original,(rate t).deriv]
  exact ⟨Iff.rfl,by ring⟩

def CompleteChart (P H : ℝ[X]) (φ : ℝ → ℝ) (U : Set ℝ) : Prop :=
  reduction P H φ U ∧ ∃ C : Chart, C.Substitutes (fun x => H.eval x) ∧
    ∀ N D : PlanePolynomial, OnBranches C (fun x => H.eval x) N D ∧
      ∀ σ τ, LegendreReduction.Combined C
        (branchDomain C (fun x => H.eval x) D σ τ)
        (differential C (fun x => H.eval x) N D)

end CubicIntegral

open CubicIntegral

-- Every x on a real branch belongs to one of the two initial
-- substitutions. For degree four the identity works on both copies.
theorem p344_l107 (P : ℝ[X]) (elliptic : P.natDegree = 3 ∨ P.natDegree = 4) :
    ∃ (H : Bool → ℝ[X]) (φ : Bool → ℝ → ℝ) (U : Bool → Set ℝ),
      (∀ x, 0 < P.eval x → ∃ i t, t ∈ U i ∧ φ i t = x) ∧
      ∀ i, CompleteChart P (H i) (φ i) (U i) := by
  rcases elliptic with cubic | degreeFour
  · obtain ⟨r,root⟩ := (exercise_5_7_5_a P cubic).1
    let sign : Bool → ℝ := fun i => if i then 1 else -1
    refine ⟨fun i => quartic P r (sign i),fun i => axis r (sign i),fun _ => Ioi 0,?_,?_⟩
    · intro x positive
      have different : r ≠ x := by
        intro equal
        exact positive.ne' (equal ▸ root.eq_zero)
      rcases lt_or_gt_of_ne different with right | left
      · refine ⟨true,√(x-r),sqrt_pos.mpr (sub_pos.mpr right),?_⟩
        simp [axis,sign,sq_sqrt (sub_nonneg.mpr right.le)]
      refine ⟨false,√(r-x),sqrt_pos.mpr (sub_pos.mpr left),?_⟩
      simp [axis,sign,sq_sqrt (sub_nonneg.mpr left.le)]
    intro i
    have initial := cubicReduction cubic root (σ := sign i) (by cases i <;> norm_num [sign])
    exact ⟨initial,exercise_5_7_5_l_corrected _ initial.1⟩
  refine ⟨fun _ => P,fun _ => id,fun _ => univ,fun x _ => ⟨true,x,mem_univ _,rfl⟩,
    fun _ => ⟨⟨degreeFour,?_,?_⟩,exercise_5_7_5_l_corrected _ degreeFour⟩⟩
  · intro t _
    simpa using hasDerivAt_id t
  intro A B
  exact ⟨A,B,by simp⟩

abbrev CubicAndQuarticCanonicalReduction := @p344_l107

end
end Zorich.MathematicalAnalysis1.Chapter05
