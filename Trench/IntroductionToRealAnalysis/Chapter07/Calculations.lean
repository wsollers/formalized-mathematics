import Trench.IntroductionToRealAnalysis.Chapter07.DenseLevels
import Trench.IntroductionToRealAnalysis.Chapter07.Elementary

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Set MeasureTheory Real Lebl.BasicAnalysis2.Chapter10 Matrix
open Lebl.BasicAnalysis1.Chapter05 (Has area)
open scoped Classical Matrix

def rootWeight (x y : ℝ) := x*y / √(x^2+y^2)

theorem exercise_7_2_5_c_corrected :
    double 0 1 (fun _ => 0) (fun _ => 1) rootWeight (2/3*(√2-1)) := by
  have c : Continuous (onPair rootWeight) := by
    rw [continuous_iff_continuousAt]
    intro v
    by_cases p : v (.inl 0) = 0 ∧ v (.inr 0) = 0
    · rw [Metric.continuousAt_iff]
      intro ε e
      refine ⟨ε,e,fun x h => ?_⟩
      have k := (dist_le_pi_dist x v (.inl 0)).trans_lt h
      simp only [Real.dist_eq,p.1,sub_zero] at k
      have q : |x (.inr 0)| ≤ √((x (.inl 0))^2+(x (.inr 0))^2) := by
        apply le_of_sq_le_sq _ (sqrt_nonneg _)
        rw [sq_abs,sq_sqrt (by positivity)]; exact le_add_of_nonneg_left (sq_nonneg _)
      simp only [Real.dist_eq,onPair,rootWeight,p.1,zero_mul,zero_div,sub_zero,abs_div,abs_mul,
        abs_of_nonneg (sqrt_nonneg _)]
      rw [mul_div_assoc]
      apply lt_of_le_of_lt _ k
      apply mul_le_of_le_one_right (abs_nonneg _)
      exact div_le_one_of_le₀ q (sqrt_nonneg _)
    have d : 0 < (v (.inl 0))^2+(v (.inr 0))^2 :=
      by by_contra! h; exact p ⟨by nlinarith [sq_nonneg (v (.inr 0))],
        by nlinarith [sq_nonneg (v (.inl 0))]⟩
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (sqrt_pos.mpr d).ne'
  apply doubleOfRows (by fun_prop) (by fun_prop) c.continuousOn
  refine rows (fun x => x*√(x^2+1)-x^2) ?_ ?_
  · intro x hx
    have h : Continuous (rootWeight x) :=
      c.comp (show Continuous (fun y => Sum.elim (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)) by
        rw [continuous_pi_iff]; intro i; cases i
        · exact continuous_const
        · exact continuous_id)
    refine calcArea (fun y => x*√(x^2+y^2)) zero_le_one h.continuousOn ?_
      (by simp [sqrt_sq hx.1]; ring)
    intro y hy
    have t : 0 < x^2+y^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy.1)
    unfold rootWeight
    convert! ((((hasDerivAt_id' y).pow 2).const_add (x^2)).sqrt t.ne').const_mul x using 1
    norm_num; ring
  refine calcArea (fun x => (√(x^2+1)^3-x^3)/3) zero_le_one (by fun_prop) ?_ ?_
  · intro x _
    have d := hasDerivAt_id' x
    have l : 0 < x^2+1 := by positivity
    have v := sqrt_pos.mpr l
    convert! (((((d.pow 2).add_const 1).sqrt l.ne').pow 3).sub (d.pow 3)).div_const 3 using 1
    norm_num <;> field_simp <;> ring
  norm_num; rw [pow_succ,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring

theorem exercise_7_2_5_d :
    double 0 (1/4) (fun _ => 0) (fun _ => 2*π)
      (fun x y => x*cos (x*y)*cos (2*π*x)) (1/(4*π)) := by
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun x => sin (2*π*x)*cos (2*π*x)) ?_ ?_
  · intro x _
    refine calcArea (fun y => sin (x*y)*cos (2*π*x)) two_pi_pos.le (by fun_prop) ?_
      (by simp [mul_comm x (2*π)])
    intro y _
    convert! (((hasDerivAt_id' y).const_mul x).sin).mul_const (cos (2*π*x)) using 1 <;> ring
  refine calcArea (fun x => sin (2*π*x)^2/(4*π)) (by norm_num) (by fun_prop) ?_ ?_
  · intro x _
    convert! ((((hasDerivAt_id' x).const_mul (2*π)).sin).pow 2).div_const (4*π) using 1
    norm_num <;> field_simp <;> ring
  rw [show 2*π*(1/4) = π/2 by ring]; simp

theorem example_7_2_4 :
    triple 0 1 (fun _ => 1) (fun _ => 2) (fun _ _ => 0) (fun _ _ => 1)
      (fun z y x => x+y+z) (5/2) := by
  refine layers (fun z y => 1/2+y+z) ?_ ?_
  · intro z _ y _; convert! affine zero_le_one 1 (y+z) using 1
    all_goals first | funext x; ring | ring
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun z => z+2) ?_ ?_
  · intro z _; convert! affine (show (1:ℝ) ≤ 2 by norm_num) 1 (1/2+z) using 1
    all_goals first | funext y; ring | ring
  convert! affine zero_le_one 1 2 using 1 <;> norm_num

theorem exercise_7_2_11_a :
    triple (-2) 0 (fun _ => 2) (fun _ => 5) (fun _ _ => -3) (fun _ _ => 2)
      (fun x y z => x-2*y+3*z) (-285) := by
  refine layers (fun x y => 5*x-10*y-15/2) ?_ ?_
  · intro x _ y _; convert! affine (show (-3:ℝ) ≤ 2 by norm_num) 3 (x-2*y) using 1
    all_goals first | funext z; ring | ring
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows (fun x => 15*x-255/2) ?_ ?_
  · intro x _; convert! affine (show (2:ℝ) ≤ 5 by norm_num) (-10) (5*x-15/2) using 1
    all_goals first | funext y; ring | ring
  convert! affine (show (-2:ℝ) ≤ 0 by norm_num) 15 (-255/2) using 1
  all_goals first | funext x; ring | ring

theorem exercise_7_2_11_b :
    let s := Icc (![-1,0,0] : X (Fin 3)) ![1,2,π/2]
    let f := fun x : X (Fin 3) => exp (-(x 0)^2-(x 1)^2)*sin (x 0)*sin (x 2)
    OnRegion s f ∧ RegionInt s f = 0 := by
  intro s f
  have r := compactRegion (s := s) isCompact_Icc
    (fromBoundary isCompact_Icc.isBounded (boxNull _ _)) (f := f) (by unfold f; fun_prop)
  let b : Fin 3 → Bool := fun i => decide (i = 0)
  have k (x) (h : x ∈ s) : reflectAxis b x ∈ s := by
    simp [s,Pi.le_def,Fin.forall_fin_succ,reflectAxis,flipSign,b] at h ⊢
    grind
  refine ⟨r,exercise_7_3_13_b b ?_ ?_ r⟩
  · exact Subset.antisymm (image_subset_iff.mpr fun _ h => k _ h)
      (fun x h => ⟨_,k x h,reflectTwice b x⟩)
  intro x _; simp [f,reflectAxis,flipSign,b]

theorem exercise_7_2_11_c :
    triple (-1) 1 (fun _ => 0) (fun _ => 1) (fun _ _ => -1) (fun _ _ => 1)
      (fun x y z => x*y+2*x*z+y*z) 0 := by
  have p : (-1:ℝ) ≤ 1 := by norm_num
  refine layers (fun x y => 2*x*y) ?_ ?_
  · intro x _ y _; convert! affine p (2*x+y) (x*y) using 1
    all_goals first | funext z; ring | ring
  apply doubleOfRows (by fun_prop) (by fun_prop) (by unfold onPair; fun_prop)
  refine rows id ?_ ?_
  · intro x _; convert! affine zero_le_one (2*x) 0 using 1 <;> simp <;> ring
  convert! affine p 1 0 using 1 <;> simp [id] <;> rfl

private lemma horizontalValues :
    twice 0 1 (fun _ => -1) (fun _ => 1) (fun y x => x+y) 1 ∧
    twice 1 2 (fun _ => -1) (fun y => 1-y) (fun y x => x+y) (1/3) ∧
    twice 1 2 (fun y => y-1) (fun _ => 1) (fun y x => x+y) 1 ∧
    (1:ℝ)+1/3+1 = 7/3 := by
  have p : (1:ℝ) ≤ 2 := by norm_num
  refine ⟨rows (fun y => 2*y+0) ?_ ?_,rows (fun y => -1/2*y^2+y) ?_ ?_,
    rows (fun y => -3/2*y^2+3*y) ?_ ?_,by norm_num⟩
  · intro y _; convert! affine (show (-1:ℝ) ≤ 1 by norm_num) 1 y using 1 <;> simp <;> ring
  · convert! affine zero_le_one 2 0 using 1; norm_num
  · intro y hy; convert! affine (show -1 ≤ 1-y by linarith [hy.2]) 1 y using 1 <;> simp <;> ring
  · convert! quadratic p (-1/2) 1 0 using 1 <;> norm_num
  · intro y hy; convert! affine (show y-1 ≤ 1 by linarith [hy.2]) 1 y using 1 <;> simp <;> ring
  convert! quadratic p (-3/2) 3 0 using 1 <;> norm_num

theorem exercise_7_2_21 :
    let S := region (-1) 1 (fun _ => 0) (fun x => 1+|x|)
    let F := fun y x : ℝ => x+y
    let A := fun y => area (F y) (-1) 1
    let B := fun y => area (F y) (-1) (1-y)
    let C := fun y => area (F y) (y-1) 1
    (∀ x y : ℝ, (x ∈ Icc (-1) 1 ∧ y ∈ Icc 0 (1+|x|)) ↔
      (y ∈ Icc 0 1 ∧ x ∈ Icc (-1) 1) ∨
      (y ∈ Icc 1 2 ∧ (x ∈ Icc (-1) (1-y) ∨ x ∈ Icc (y-1) 1))) ∧
    twice 0 1 (fun _ => -1) (fun _ => 1) F 1 ∧
    twice 1 2 (fun _ => -1) (fun y => 1-y) F (1/3) ∧
    twice 1 2 (fun y => y-1) (fun _ => 1) F 1 ∧
    OnRegion S (onPair (· + ·)) ∧
    RegionInt S (onPair (· + ·)) = area A 0 1 + area B 1 2 + area C 1 2 ∧
    area A 0 1 + area B 1 2 + area C 1 2 = 7/3 := by
  intro S F A B C
  obtain ⟨a,b,c,e⟩ := horizontalValues
  have t : area A 0 1 + area B 1 2 + area C 1 2 = 7/3 := by
    unfold A B C F
    rw [a.2.2,b.2.2,c.2.2]
    exact e
  refine ⟨?_,a,b,c,example_7_2_7.1,example_7_2_7.2.trans t.symm,t⟩
  intro x y
  simp only [mem_Icc]
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h]; grind
  rw [abs_of_nonneg h]; grind

def wedge := {z : X PairAxis | let x := z (.inl 0); let y := z (.inr 0)
  y ≤ x ∧ x ≤ 4*y ∧ x+2*y ∈ Icc 1 3}

theorem exercise_7_3_14_a : Jordan wedge ∧ Lebl.BasicAnalysis2.Chapter10.Content wedge = 2/3 := by
  let S := region 1 3 (fun u => u/6) (fun u => u/3)
  let A := transvection (Sum.inl (0:Fin 1) : PairAxis) (.inr 0) (-2:ℝ)
  have c : IsCompact S ∧ Jordan S :=
    columnData isCompact_Icc (fromBoundary isCompact_Icc.isBounded (boxNull _ _))
      (by fun_prop) (by fun_prop)
  have d : A.det = 1 := det_transvection_of_ne (Sum.inl (0:Fin 1) : PairAxis)
    (.inr 0) (by simp) (-2:ℝ)
  have E (x : X PairAxis) :
      (A *ᵥ x) (.inl 0) = x (.inl 0)-2*x (.inr 0) ∧ (A *ᵥ x) (.inr 0) = x (.inr 0) := by
    simp [A,transvection,add_mulVec,sub_eq_add_neg,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.single_apply]
  have w : A.toLin' '' S = wedge := by
    ext z
    constructor
    · rintro ⟨x,h,rfl⟩
      have m := segmentMem.mp h.1
      change x (.inl 0) ∈ Icc 1 3 at m
      have q : x (.inr 0) ∈ Icc (x (.inl 0)/6) (x (.inl 0)/3) := h.2
      change (A *ᵥ x) (.inr 0) ≤ _ ∧ _ ∧ _ ∈ Icc _ _
      simp only [toLin'_apply,(E x).1,(E x).2,mem_Icc]
      exact ⟨by linarith [q.2],by linarith [q.1],by linarith [m.1],by linarith [m.2]⟩
    rintro ⟨l,r,h⟩
    let x : X PairAxis := Sum.elim (fun _ => z (.inl 0)+2*z (.inr 0)) (fun _ => z (.inr 0))
    refine ⟨x,⟨segmentMem.mpr h,?_⟩,?_⟩
    · change z (.inr 0) ∈ Icc ((z (.inl 0)+2*z (.inr 0))/6) ((z (.inl 0)+2*z (.inr 0))/3)
      constructor <;> linarith
    change A *ᵥ x = z
    funext i; cases i with
    | inl i => fin_cases i; erw [(E x).1]; simp [x]
    | inr i => fin_cases i; exact (E x).2
  have H : double 1 3 (fun u => u/6) (fun u => u/3) (fun _ _ => 1) (2/3) := by
    apply doubleOfRows (by fun_prop) (by fun_prop) continuousOn_const
    refine rows (fun u => 1/6*u+0) (fun u hu => ?_) ?_
    · convert! constant (show u/6 ≤ u/3 by linarith [hu.1]) 1 using 1; ring
    convert! affine (show (1:ℝ) ≤ 3 by norm_num) (1/6) 0 using 1; norm_num
  have V : Lebl.BasicAnalysis2.Chapter10.Content S = 2/3 := H.2.2
  have k := theorem_7_3_7 c.1 c.2 A.toLin' (by rw [LinearMap.det_toLin',d]; norm_num)
  rw [w,LinearMap.det_toLin',d,V] at k
  simpa using k

theorem answer_7_3_14_a_counterexample : Lebl.BasicAnalysis2.Chapter10.Content wedge ≠ 4/9 := by
  rw [exercise_7_3_14_a.2]; norm_num

abbrev ExtendedRadialQuotient := @exercise_7_2_5_c_corrected -- 491:37-43
abbrev TrigonometricRectangle := @exercise_7_2_5_d -- 491:44-48
abbrev ThreeCoordinateSum := @example_7_2_4 -- 479:47-96
abbrev ThreeCoordinateAffineMoment := @exercise_7_2_11_a -- 492:119-125
abbrev SineGaussianCancellation := @exercise_7_2_11_b -- 492:126-130
abbrev BilinearSymmetricPrism := @exercise_7_2_11_c -- 492:131-135
abbrev SplitHorizontalSections := @exercise_7_2_21 -- 494:25-28
abbrev ShearedWedgeArea := @exercise_7_3_14_a -- 525:88-92
abbrev WedgeAnswerMismatch := @answer_7_3_14_a_counterexample -- 575:115-116
end Trench.IntroductionToRealAnalysis.Chapter07
