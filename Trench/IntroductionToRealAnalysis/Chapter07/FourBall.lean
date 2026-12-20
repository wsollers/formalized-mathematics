import Trench.IntroductionToRealAnalysis.Chapter07.Radial

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Set Real Matrix WithLp
open scoped Classical Matrix

abbrev FourSpace := X (Fin 4)
def fourMap (x : FourSpace) : FourSpace :=
  ![x 0*cos (x 1)*cos (x 2)*cos (x 3),x 0*sin (x 1)*cos (x 2)*cos (x 3),
    x 0*sin (x 2)*cos (x 3),x 0*sin (x 3)]
def fourSq (x : FourSpace) := (x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2
def fourRange (a : ℝ) :=
  Icc (![0,0,-(π/2),-(π/2)] : FourSpace) ![a,2*π,π/2,π/2]

set_option maxHeartbeats 2000000 in
private lemma fourJac (x : FourSpace) :
    Jac fourMap x = (x 0)^3*cos (x 2)*cos (x 3)^2 := by
  let r := x 0
  let c := fun i => cos (x i)
  let s := fun i => sin (x i)
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    !![c 1*c 2*c 3,-r*s 1*c 2*c 3,-r*c 1*s 2*c 3,-r*c 1*c 2*s 3;
       s 1*c 2*c 3,r*c 1*c 2*c 3,-r*s 1*s 2*c 3,-r*s 1*c 2*s 3;
       s 2*c 3,0,r*c 2*c 3,-r*s 2*s 3;
       s 3,0,0,r*c 3]
  have d := fun i => hasFDerivAt_apply (𝕜 := ℝ) (i : Fin 4) x
  have l : HasFDerivAt fourMap A.toLin'.toContinuousLinearMap x := by
    rw [hasFDerivAt_pi']; intro i; fin_cases i
    · convert! (((d 0).mul (d 1).cos).mul (d 2).cos).mul (d 3).cos using 1
      ext y; norm_num [A,r,c,s,mulVec,dotProduct,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three]; ring!
    · convert! (((d 0).mul (d 1).sin).mul (d 2).cos).mul (d 3).cos using 1
      ext y; norm_num [A,r,c,s,mulVec,dotProduct,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three]; ring!
    · convert! ((d 0).mul (d 2).sin).mul (d 3).cos using 1
      ext y; norm_num [A,r,c,s,mulVec,dotProduct,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three]; ring!
    convert! (d 0).mul (d 3).sin using 1
    ext y; norm_num [A,r,c,s,mulVec,dotProduct,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three]; ring!
  rw [Jac,p134_l65,l.fderiv]
  change A.toLin'.det = _
  rw [LinearMap.det_toLin']
  calc
    _ = r^3*c 2*c 3^2*(c 1^2+s 1^2)*(c 2^2+s 2^2)*(c 3^2+s 3^2) := by
      have m0 : A.submatrix Fin.succ (0 : Fin 4).succAbove =
          !![A 1 1,A 1 2,A 1 3;
             A 2 1,A 2 2,A 2 3;
             A 3 1,A 3 2,A 3 3] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      have m1 : A.submatrix Fin.succ (1 : Fin 4).succAbove =
          !![A 1 0,A 1 2,A 1 3;
             A 2 0,A 2 2,A 2 3;
             A 3 0,A 3 2,A 3 3] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      have m2 : A.submatrix Fin.succ (2 : Fin 4).succAbove =
          !![A 1 0,A 1 1,A 1 3;
             A 2 0,A 2 1,A 2 3;
             A 3 0,A 3 1,A 3 3] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      have m3 : A.submatrix Fin.succ (3 : Fin 4).succAbove =
          !![A 1 0,A 1 1,A 1 2;
             A 2 0,A 2 1,A 2 2;
             A 3 0,A 3 1,A 3 2] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [Matrix.det_succ_row_zero,Fin.sum_univ_four,m0,m1,m2,m3]
      norm_num [det_fin_three,A,Matrix.cons_val_two,Matrix.cons_val_three]
      ring!
    _ = _ := by simp [c,s,r,cos_sq_add_sin_sq]

private lemma radiusFour (x : FourSpace) : fourSq (fourMap x) = (x 0)^2 := by
  norm_num [fourSq,fourMap,Matrix.cons_val_two,Matrix.cons_val_three]
  calc
    _ = (x 0)^2*((cos (x 1)^2+sin (x 1)^2)*cos (x 2)^2*cos (x 3)^2+
          sin (x 2)^2*cos (x 3)^2+sin (x 3)^2) := by ring!
    _ = _ := by rw [cos_sq_add_sin_sq,one_mul,← add_mul,cos_sq_add_sin_sq,one_mul,
      cos_sq_add_sin_sq,mul_one]

private lemma latitudeLift {r u v : ℝ} (p : 0 ≤ r) (q : 0 ≤ u) (e : u^2+v^2 = r^2) :
    ∃ t ∈ Icc (-(π/2)) (π/2), r*cos t = u ∧ r*sin t = v := by
  by_cases z : r = 0
  · have h : v = 0 := by nlinarith [sq_nonneg u]
    have k : u = 0 := by nlinarith
    exact ⟨0,⟨by linarith [pi_pos],by positivity⟩,by simp [z,k],by simp [z,h]⟩
  have l : 0 < r := lt_of_le_of_ne p (Ne.symm z)
  have w : v/r ∈ Icc (-1) 1 := ⟨(le_div_iff₀ l).mpr (by nlinarith [sq_nonneg u]),
    (div_le_iff₀ l).mpr (by nlinarith [sq_nonneg u])⟩
  let t := arcsin (v/r)
  have b : r*sin t = v := by
    rw [show sin t = v/r from sin_arcsin w.1 w.2]; field_simp
  have a : (r*cos t)^2 = u^2 := by
    have m := congrArg (fun z : ℝ => r^2*z) (cos_sq_add_sin_sq t)
    nlinarith [congrArg (fun z : ℝ => z^2) b]
  exact ⟨t,arcsin_mem_Icc _,by
    nlinarith [mul_nonneg p (cos_nonneg_of_mem_Icc (show t ∈ Icc _ _ from arcsin_mem_Icc _))],b⟩

private lemma ontoFour {a : ℝ} (p : 0 ≤ a) :
    fourMap '' fourRange a = {x : FourSpace | fourSq x ≤ a^2} := by
  ext x
  constructor
  · rintro ⟨u,h,rfl⟩
    change fourSq (fourMap u) ≤ a^2
    rw [radiusFour]; exact pow_le_pow_left₀ (h.1 0) (h.2 0) _
  intro h
  let r := √(fourSq x)
  let u := √((x 0)^2+(x 1)^2+(x 2)^2)
  let v := √((x 0)^2+(x 1)^2)
  have R : r^2 = fourSq x := sq_sqrt (by unfold fourSq; positivity)
  have U : u^2 = (x 0)^2+(x 1)^2+(x 2)^2 := sq_sqrt (by positivity)
  have V : v^2 = (x 0)^2+(x 1)^2 := sq_sqrt (by positivity)
  obtain ⟨t,ht,t₁,t₂⟩ := latitudeLift (r := r) (u := u) (v := x 3)
    (sqrt_nonneg _) (sqrt_nonneg _) (by rw [U,R]; rfl)
  obtain ⟨s,hs,s₁,s₂⟩ := latitudeLift (r := u) (u := v) (v := x 2)
    (sqrt_nonneg _) (sqrt_nonneg _) (by rw [V,U])
  obtain ⟨b,hb,b₁,b₂⟩ := angleFor (sqrt_nonneg _) V.symm
  refine ⟨![r,b,s,t],⟨fun i => ?_,fun i => ?_⟩,?_⟩
  · fin_cases i; exact sqrt_nonneg _; exact hb.1; exact hs.1; exact ht.1
  · fin_cases i
    · exact show r ≤ a by nlinarith [show fourSq x ≤ a^2 from h]
    exact hb.2; exact hs.2; exact ht.2
  ext i; fin_cases i <;> simp [fourMap]
  · rw [← b₁]; change _ = v * cos b; rw [← s₁,← t₁]; ring
  · rw [← b₂]; change _ = v * sin b; rw [← s₁,← t₁]; ring
  · rw [← s₂,← t₁]; ring
  exact t₂

private lemma injectFour (a : ℝ) : InjOn fourMap (interior (fourRange a)) := by
  have k (x : FourSpace) (hx : x ∈ interior (fourRange a)) :
      0 < x 0 ∧ x 1 ∈ Ico 0 (0+2*π) ∧ x 2 ∈ Ioo (-(π/2)) (π/2) ∧ x 3 ∈ Ioo (-(π/2)) (π/2) := by
    unfold fourRange at hx
    rw [← pi_univ_Icc,interior_pi_set finite_univ] at hx
    simp only [interior_Icc] at hx
    exact ⟨(hx 0 trivial).1,⟨(hx 1 trivial).1.le,by simpa using (hx 1 trivial).2⟩,
      hx 2 trivial,hx 3 trivial⟩
  intro x hx y hy e
  obtain ⟨p,q,s,t⟩ := k x hx
  obtain ⟨p',q',s',t'⟩ := k y hy
  have r : x 0 = y 0 := by nlinarith [radiusFour x,radiusFour y,congrArg fourSq e]
  have h : x 0*sin (x 3) = y 0*sin (y 3) := congrFun e 3
  rw [← r] at h
  have z := congrArg arcsin (mul_left_cancel₀ p.ne' h)
  rw [arcsin_sin t.1.le t.2.le,arcsin_sin t'.1.le t'.2.le] at z
  have m : x 0*sin (x 2)*cos (x 3) = y 0*sin (y 2)*cos (y 3) := congrFun e 2
  rw [← r,← z] at m
  have v := congrArg arcsin (mul_left_cancel₀ p.ne'
    (mul_right_cancel₀ (cos_pos_of_mem_Ioo t).ne' m))
  rw [arcsin_sin s.1.le s.2.le,arcsin_sin s'.1.le s'.2.le] at v
  have w : Chapter06.polar (toLp 2 ![x 0,x 1]) = Chapter06.polar (toLp 2 ![y 0,y 1]) := by
    ext i
    apply mul_right_cancel₀ (cos_pos_of_mem_Ioo s).ne'
    apply mul_right_cancel₀ (cos_pos_of_mem_Ioo t).ne'
    rw [show cos (x 2) = cos (y 2) from congrArg cos v,
      show cos (x 3) = cos (y 3) from congrArg cos z]
    have a₀ := congrFun e 0
    have a₁ := congrFun e 1
    simp [fourMap,v,z] at a₀ a₁
    fin_cases i <;> simp [Chapter06.polar] <;> first | exact a₀ | exact a₁ | nlinarith [a₀,a₁]
  have l := (Chapter06.p408_l13 0).injOn (show toLp 2 ![x 0,x 1] ∈ Chapter06.sector 0 from ⟨p,q⟩)
    (show toLp 2 ![y 0,y 1] ∈ Chapter06.sector 0 from ⟨p',q'⟩) w
  ext i; fin_cases i; exact r; exact congrArg (fun u : Chapter05.E 2 => u 1) l; exact v; exact z

theorem exercise_7_3_23 (a : ℝ) :
    let T := {x : FourSpace | fourSq x ≤ a^2}
    Jordan T ∧ Lebl.BasicAnalysis2.Chapter10.Content T = π^2*a^4/2 := by
  intro T
  have j : Jordan T := by
    have E : T = toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) |a| := by
      ext x
      rw [mem_preimage,Metric.mem_closedBall,dist_zero_right]
      have t : ‖toLp 2 x‖^2 = fourSq x := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [fourSq,Fin.sum_univ_succ,add_assoc]
      change fourSq x ≤ a^2 ↔ _
      rw [← t,← sq_abs a]
      exact sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)
    rw [E]
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
    exact exercise_10_5_2 (e.symm.toHomeomorph.isCompact_preimage.mpr
      (isCompact_closedBall _ _)).isBounded ((convex_closedBall _ _).linear_preimage
        e.symm.toLinearEquiv.toLinearMap)
  have E : fourMap '' fourRange |a| = T := by rw [ontoFour (abs_nonneg a),sq_abs]
  have d : ContDiff ℝ 1 fourMap := by
    rw [contDiff_pi]; intro i; fin_cases i <;> simp [fourMap] <;> fun_prop
  have b : Jordan (fourRange |a|) := fromBoundary isCompact_Icc.isBounded (boxNull _ _)
  have S := substituteInterior (f := fun _ => 1) isCompact_Icc b isOpen_univ (subset_univ _)
    d.contDiffOn (injectFour |a|) (E.symm ▸ j) continuousOn_const
  change substituted (fourRange |a|) fourMap (fun _ => 1) at S
  unfold substituted at S
  rw [E] at S
  refine ⟨j,S.2.2.trans ((regionBridge b S.2.1).trans ?_)⟩
  let F : Fin 4 → ℝ → ℝ := ![fun r => r^3,fun _ => 1,cos,fun x => cos x^2]
  have k : (∫ x in fourRange |a|, 1*|Jac fourMap x|) =
      ∫ x in fourRange |a|, ∏ i, F i (x i) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have p : 0 ≤ x 0 := hx.1 0
    have q := cos_nonneg_of_mem_Icc (show x 2 ∈ Icc _ _ from ⟨hx.1 2,hx.2 2⟩)
    dsimp only; rw [fourJac,abs_of_nonneg (by positivity)]
    simp [F,Fin.prod_univ_succ,mul_assoc]
  rw [k,fourRange,boxProduct]
  have h : -(π/2) ≤ π/2 := by linarith [pi_pos]
  simp [F,Fin.prod_univ_succ,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (abs_nonneg a),← intervalIntegral.integral_of_le two_pi_pos.le,
    ← intervalIntegral.integral_of_le h,integral_pow,integral_cos,integral_cos_sq,
    show |a|^4 = a^4 by calc
      _ = (|a|^2)^2 := by ring
      _ = a^4 := by rw [sq_abs]; ring]
  ring

abbrev FourthDimensionalPolarVolume := @exercise_7_3_23 -- 527:3-30
end Trench.IntroductionToRealAnalysis.Chapter07
