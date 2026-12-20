import Trench.IntroductionToRealAnalysis.Chapter06.InverseTables

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Matrix Set Real WithLp
open Chapter05 (E ray)
open Lebl.BasicAnalysis2.Chapter08 (axis coord)
variable {n : ℕ}

def squares (x : E n) : E n := toLp 2 fun i => x i ^ 2
def orthant (s : Fin n → ℝ) := {x : E n | ∀ i, 0 < s i*x i}
def unsquare (s : Fin n → ℝ) (A : Mat n n) (y : E n) : E n :=
  toLp 2 fun i => s i * √(act A⁻¹ y i)

lemma squaresD (x : E n) : HasFDerivAt squares (act (diagonal fun i => 2*x i)) x := by
  apply byRows ((differentiableAt_piLp 2).mpr fun i => (coord i).differentiableAt.pow 2)
  intro i j
  change HasDerivAt (fun t : ℝ => (x+t • axis j) i ^ 2) _ 0
  convert! (ray x (axis j) i).pow 2 using 1
  by_cases e : i = j <;> simp [diagonal_apply,axis,EuclideanSpace.single_apply,e] <;> ring

theorem exercise_6_3_13_b (s : Fin n → ℝ) (q : ∀ i, s i ^ 2 = 1)
    {A : Mat n n} (u : IsUnit A) : LeftInvOn (unsquare s A) (act A ∘ squares) (orthant s) := by
  intro x hx
  ext i
  change s i * √(act A⁻¹ (act A (squares x)) i) = x i
  rw [undo u]
  change s i * √(x i ^ 2) = x i
  have h : (s i * x i)^2 = x i^2 := by rw [mul_pow,q,one_mul]
  rw [← h,Real.sqrt_sq (hx i).le,← mul_assoc,← pow_two,q,one_mul]

lemma squaresMatrix (A : Mat n n) (x : E n) :
    D (act A ∘ squares) x = A * diagonal (fun i => 2*x i) := by
  rw [(theorem_6_2_8 (act A).differentiableAt (squaresD x).differentiableAt).2.1,
    example_6_2_3,valueOfDerivative (squaresD x)]

theorem exercise_6_3_13_a (s : Fin n → ℝ) (q : ∀ i, s i ^ 2 = 1)
    {A : Mat n n} (u : IsUnit A) : Regular (act A ∘ squares) (orthant s) := by
  refine ⟨?_,(exercise_6_3_13_b s q u).injOn,?_,?_⟩
  · simp only [orthant,setOf_forall]; exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_const.mul (coord i).continuous)
  · exact ((act A).contDiff.comp (show ContDiff ℝ 1 (squares (n := n)) from
      (contDiff_piLp 2).mpr fun i => (coord i).contDiff.pow 2)).contDiffOn
  · intro x hx; rw [J,p394_l40,squaresMatrix,det_mul,det_diagonal]
    exact mul_ne_zero ((unit_det _).mp u) (Finset.prod_ne_zero_iff.mpr fun i _ =>
      mul_ne_zero two_ne_zero (fun h => (hx i).ne (by simp [h])))

theorem exercise_6_3_13_c (s : Fin n → ℝ) (q : ∀ i, s i ^ 2 = 1)
    {A : Mat n n} (u : IsUnit A) (x : E n) (hx : x ∈ orthant s) :
    D (unsquare s A) (act A (squares x)) = diagonal (fun i => (2*x i)⁻¹) * A⁻¹ := by
  have e := (theorem_6_3_3 (exercise_6_3_13_a s q u) (exercise_6_3_13_b s q u)).2 x hx
  rw [squaresMatrix] at e
  refine e.trans (Matrix.inv_eq_right_inv ?_)
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (diagonal _),diagonal_mul_diagonal]
  have t : (fun i => 2*x i * (2*x i)⁻¹) = fun _ => (1:ℝ) := by
    funext i; exact mul_inv_cancel₀ (mul_ne_zero two_ne_zero (fun h => (hx i).ne (by simp [h])))
  rw [t,diagonal_one,one_mul,A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp u)]

def signRoot (s t : ℝ) (y : E 2) : E 2 :=
  !₂[s*√((y 0+y 1)/2),t*√((y 0-y 1)/2)]

theorem p405_l35_corrected (s t : ℝ) (a : s^2 = 1) (b : t^2 = 1)
    (y : E 2) (h : 0 ≤ y 0+y 1) (k : 0 ≤ y 0-y 1) : squareDiff (signRoot s t y) = y := by
  have v := Real.sq_sqrt (div_nonneg h (by norm_num : (0:ℝ) ≤ 2))
  have w := Real.sq_sqrt (div_nonneg k (by norm_num : (0:ℝ) ≤ 2))
  ext i; fin_cases i
  · change (s*√((y 0+y 1)/2))^2 + (t*√((y 0-y 1)/2))^2 = y 0
    rw [mul_pow,mul_pow,a,b,v,w]; ring
  · change (s*√((y 0+y 1)/2))^2 - (t*√((y 0-y 1)/2))^2 = y 1
    rw [mul_pow,mul_pow,a,b,v,w]; ring

theorem example_6_3_1 (x : E 2) :
    D squareDiff x = !![2*x 0,2*x 1;2*x 0,-2*x 1] ∧
    range squareDiff = {y | 0 ≤ y 0+y 1 ∧ 0 ≤ y 0-y 1} := by
  constructor
  · have h : squareDiff = act !![1,1;1,-1] ∘ squares := by
      ext z i; fin_cases i <;> simp [squareDiff,squares,theorem_6_1_7_a,Fin.sum_univ_two] <;> ring
    rw [h,squaresMatrix]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_diagonal] <;> ring
  ext y; constructor
  · rintro ⟨z,rfl⟩; simp [squareDiff]; constructor <;> nlinarith [sq_nonneg (z 0),sq_nonneg (z 1)]
  · exact fun h => ⟨_,p405_l35_corrected 1 1 (by norm_num) (by norm_num) y h.1 h.2⟩

theorem p405_l35_counterexample : squareDiff !₂[√4/2,√0/2] ≠ !₂[2,2] := by
  intro e; have h := congrArg (fun v : E 2 => v 0) e
  norm_num [squareDiff,div_pow,Real.sq_sqrt] at h

theorem exercise_6_3_12 (s t : ℝ) (a : s^2 = 1) (b : t^2 = 1) :
    let T := {y : E 2 | 0 < y 0+y 1 ∧ 0 < y 0-y 1}
    p419_l32 squareDiff (signRoot s t) T ∧ ∀ y ∈ T,
      let x := signRoot s t y
      D (signRoot s t) y = (D squareDiff x)⁻¹ ∧
      D (signRoot s t) y = !![1/(4*x 0),1/(4*x 0);1/(4*x 1),-1/(4*x 1)] := by
  intro T
  let S := orthant ![s,t]
  let A : Mat 2 2 := !![1,1;1,-1]
  have q : ∀ i : Fin 2, (![s,t] i)^2 = 1 := by intro i; fin_cases i; exact a; exact b
  have u : IsUnit A := (unit_det _).mpr (by norm_num [A,det_fin_two])
  have r : Regular squareDiff S := by
    have h : squareDiff = act A ∘ squares := by
      ext z i; fin_cases i <;> simp [A,squareDiff,squares,theorem_6_1_7_a,Fin.sum_univ_two] <;> ring
    rw [h]; exact exercise_6_3_13_a _ q u
  have m (y : E 2) (hy : y ∈ T) : signRoot s t y ∈ S := by
    have p := sqrt_pos.mpr (half_pos hy.1)
    have v := sqrt_pos.mpr (half_pos hy.2)
    intro i; fin_cases i <;> simp [signRoot,← mul_assoc,← pow_two,a,b,p,v] <;> linarith [hy.1,hy.2]
  have e : squareDiff '' S = T := by
    ext y; constructor
    · rintro ⟨z,hz,rfl⟩
      have nz (i) : z i ≠ 0 := fun k => (hz i).ne (by simp [k])
      simp [T,squareDiff]; constructor <;> nlinarith [sq_pos_of_ne_zero (nz 0),sq_pos_of_ne_zero (nz 1)]
    · intro hy; exact ⟨_,m y hy,p405_l35_corrected s t a b y hy.1.le hy.2.le⟩
  have l : LeftInvOn (signRoot s t) squareDiff S := by
    intro z hz
    have y : squareDiff z ∈ T := e ▸ mem_image_of_mem _ hz
    exact r.2.1 (m _ y) hz (p405_l35_corrected s t a b _ y.1.le y.2.le)
  refine ⟨⟨S,r,e,l⟩,fun y hy => ?_⟩
  intro x
  have h := (theorem_6_3_3 r l).2 _ (m y hy)
  rw [p405_l35_corrected s t a b _ hy.1.le hy.2.le] at h
  have nz (i : Fin 2) : x i ≠ 0 := by
    intro k
    have pos : 0 < ![s,t] i*x i := m y hy i
    simp [k] at pos
  refine ⟨h,h.trans ?_⟩
  rw [(example_6_3_1 x).1]
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply,Fin.sum_univ_two,one_apply] <;>
    field_simp [nz] <;> ring

abbrev SignedCoordinateRootsAfterLinearInversion := @exercise_6_3_13_b -- 425:80-82
abbrev RegularityOnEachSignedOrthant := @exercise_6_3_13_a -- 425:62-79
abbrev DifferentialOfSignedRoots := @exercise_6_3_13_c -- 425:83-84
abbrev HalveTheRadicandsBeforeTakingRoots := @p405_l35_corrected -- 405:33-41
abbrev RangeAndDifferentialOfSumDifferenceOfSquares := @example_6_3_1 -- 405:3-43
abbrev WrongRootScale := @p405_l35_counterexample -- 405:33-41
abbrev FourQuadrantBranches := @exercise_6_3_12 -- 425:48-61

end Trench.IntroductionToRealAnalysis.Chapter06
