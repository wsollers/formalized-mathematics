import Bartle.RealAnalysis.Chapter07.MomentBounds

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter06 Set Real

theorem scaledUnit {f g : ℝ → ℝ} {c : ℝ} (p : 0 < c) (C : ContinuousOn f (Icc 0 c))
    (h : ∀ x ∈ Icc (0:ℝ) 1, f (c*x)*c = g x) : J f 0 c = J g 0 1 := by
  have A := (theorem_7_3_8 (φ := fun x => c*x) (v := fun _ => c) zero_lt_one ordConnected_Icc C
    (fun x i => ⟨mul_nonneg p.le i.1,mul_le_of_le_one_right p.le i.2⟩)
    (fun x _ => by simpa using ((hasDerivAt_id' x).const_mul c).hasDerivWithinAt (s := Icc 0 1))
    continuousOn_const).1
  simpa using (HasR.val zero_lt_one (A.congr (g := g) fun x i => h x i)).symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem exercise_7_4_14 :
    |J (fun x => √(1+x^4)) 0 2-3.65348449| < 0.000000005 := by
  let f (x : ℝ) := 2*√(1+16*x^4)
  let P (x : ℝ) := 2*x*(1+16*x^4)*√(1+16*x^4)
  have A : Weight.Data ⟨4,16,1,112⟩ f P 10 := by
    refine ⟨by unfold f; fun_prop,fun x i => ?_,fun x _ => ?_,fun x _ => ?_,by decide⟩
    · have e : x^4 ≤ 1 := pow_le_one₀ i.1 i.2
      have h : √(1+16*x^4) ≤ 5 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
      unfold f; constructor; positivity
      norm_num; linarith
    · norm_num [P,f]; ring
    have q := ((hasDerivAt_pow 4 x).const_mul 16).const_add 1
    convert ((((hasDerivAt_id' x).const_mul 2).mul q).mul (q.sqrt (by positivity))) using 1 <;> try rfl
    norm_num [f]; field_simp
    rw [sq_sqrt (by positivity : 0 ≤ 1+x^4*16)]
    nlinarith [congrArg (fun t => t*x^4) (sq_sqrt (by positivity : 0 ≤ 1+16*x^4)),
      sq_sqrt (by positivity : 0 ≤ 1+16*x^4)]
  rw [scaledUnit (g := f) (by norm_num) (by fun_prop) (by
    intro x _; unfold f; rw [show (2*x)^4 = 16*x^4 by ring,mul_comm])]
  have E : (140185591271000:ℝ) ≤ P 1*10^12 ∧ P 1*10^12 ≤ (140185591271000:ℝ)+1 := by
    norm_num [P]
    constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 17),sqrt_nonneg 17]
  convert Weight.decimal A 140185591271000 365348449 474 E (by decide +kernel) using 1
  norm_num

theorem exercise_7_4_15 :
    |J (fun x => √(4+x^3)) 0 2-4.82115932| < 0.000000005 := by
  let f (x : ℝ) := 4*√(1+2*x^3)
  let P (x : ℝ) := 4*x*(1+2*x^3)*√(1+2*x^3)
  have A : Weight.Data ⟨3,2,1,11⟩ f P 8 := by
    refine ⟨by unfold f; fun_prop,fun x i => ?_,fun x _ => ?_,fun x i => ?_,by decide⟩
    · have e : x^3 ≤ 1 := pow_le_one₀ i.1 i.2
      have h : √(1+2*x^3) ≤ 2 := (sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
      unfold f; constructor; positivity
      norm_num; linarith
    · norm_num [P,f]; ring
    have z := i.1
    have q := ((hasDerivAt_pow 3 x).const_mul 2).const_add 1
    convert ((((hasDerivAt_id' x).const_mul 4).mul q).mul (q.sqrt (by positivity))) using 1 <;> try rfl
    norm_num [f]; field_simp
    rw [sq_sqrt (by positivity : 0 ≤ 1+x^3*2)]
    nlinarith [congrArg (fun t => t*x^3) (sq_sqrt (by positivity : 0 ≤ 1+2*x^3)),
      sq_sqrt (by positivity : 0 ≤ 1+2*x^3)]
  rw [scaledUnit (g := f) (by norm_num) (by fun_prop) (by
    intro x _; unfold f; rw [show 4+(2*x)^3 = 4*(1+2*x^3) by ring,sqrt_mul (by norm_num)]
    norm_num [show √(4:ℝ) = 2 by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4),sqrt_nonneg (4:ℝ)]]; ring)]
  have E : (20784609690826:ℝ) ≤ P 1*10^12 ∧ P 1*10^12 ≤ (20784609690826:ℝ)+1 := by
    norm_num [P]
    constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
  convert Weight.decimal A 20784609690826 482115932 74 E (by decide +kernel) using 1
  norm_num

theorem exercise_7_4_16 :
    |J (fun x => 1/(1+x^3)) 0 1-0.83564885| < 0.000000005 := by
  have q (x : ℝ) (i : x ∈ Icc (0:ℝ) 1) : 0 < 1+x^3 := by have := i.1; positivity
  have A : Weight.Data ⟨3,1,1,1⟩ (fun x => 1/(1+x^3)) (fun x => x) 1 := by
    refine ⟨continuousOn_const.div (by fun_prop) (fun x i => (q x i).ne'),fun x i => ?_,
      fun x i => ?_,fun x i => ?_,by decide⟩
    · norm_num only [Int.cast_one]
      change 0 ≤ 1/(1+x^3) ∧ 1/(1+x^3) ≤ 1
      exact ⟨(one_div_pos.mpr (q x i)).le, (div_le_one (q x i)).mpr (le_add_of_nonneg_right (pow_nonneg i.1 3))⟩
    · norm_num; field_simp [(q x i).ne']
    convert hasDerivAt_id' x using 1 <;> try rfl
    norm_num; field_simp [(q x i).ne']
  convert Weight.decimal A 1000000000000 83564885 27 (by norm_num) (by decide +kernel) using 1
  norm_num

theorem exercise_7_4_18 : J (fun x => 1/(1+sin x)) 0 (π/2) = 1 := by
  have z (x : ℝ) (i : x ∈ Icc (0:ℝ) (π/2)) : 0 < 1+sin x :=
    add_pos_of_pos_of_nonneg one_pos (sin_nonneg_of_nonneg_of_le_pi i.1 (by linarith [i.2,pi_pos]))
  have A : Relative (fun x => -cos x/(1+sin x)) (fun x => 1/(1+sin x)) (Icc 0 (π/2)) := by
    intro x i
    convert ((hasDerivAt_cos x).neg.div ((hasDerivAt_sin x).const_add 1) (z x i).ne').hasDerivWithinAt using 1 <;> try rfl
    simp only [Pi.neg_apply]; field_simp [(z x i).ne']; nlinarith [sin_sq_add_cos_sq x]
  change J ((fun _ : ℝ => (1:ℝ)) / (fun x => 1+sin x)) 0 (π/2) = 1
  rw [HasR.val pi_div_two_pos (noExceptions pi_div_two_pos
    (continuousOn_const.div (by fun_prop) (fun x i => (z x i).ne')) A)]
  norm_num

abbrev foldedSine (x : ℝ) := 4*√2*x^2/((1+x^4)*√(1+x^4))

theorem foldSine : J (fun x => √(sin x)) 0 (π/2) = J foldedSine 0 1 := by
  let φ (x : ℝ) := 2*arctan (x^2)
  let v (x : ℝ) := 4*x/(1+x^4)
  have D : Relative φ v (Icc 0 1) := by
    intro x _
    convert (((hasDerivAt_arctan (x^2)).comp (h := fun t : ℝ => t^2) x (p170_l55 x)).const_mul 2).hasDerivWithinAt using 1 <;> try rfl
    unfold v; rw [← pow_mul]; ring
  have A := (theorem_7_3_8 (I := univ) (f := fun x => √(sin x)) zero_lt_one ordConnected_univ
    (by fun_prop) (fun _ _ => trivial) D (by unfold v; fun_prop (disch := intro x _; positivity))).1
  have B := HasR.val zero_lt_one (A.congr (g := foldedSine) (by
    intro x i
    unfold φ v foldedSine
    dsimp only
    rw [sin_two_mul,sin_arctan,cos_arctan,show (x^2)^2 = x^4 by ring,
      show 2*(x^2/√(1+x^4))*(1/√(1+x^4)) = (2*x^2)/(1+x^4) by
        calc
          _ = (2*x^2)/(√(1+x^4))^2 := by ring
          _ = _ := by rw [sq_sqrt (by positivity)],
      sqrt_div (by positivity),sqrt_mul (by positivity),sqrt_sq i.1]
    simp only [div_eq_mul_inv,mul_inv_rev]; ring))
  simpa [φ,arctan_one,show 2*(π/4) = π/2 by ring] using B.symm

theorem exercise_7_4_19 :
    |J (fun x => √(sin x)) 0 (π/2)-1.19814023| < 0.000000005 := by
  let P (x : ℝ) := 4*√2*x^3/√(1+x^4)
  have A : Weight.Data ⟨4,1,3,1⟩ foldedSine P 6 := by
    refine ⟨by unfold foldedSine; fun_prop (disch := intro x _; positivity),fun x i => ?_,fun x _ => ?_,
      fun x _ => ?_,by decide⟩
    · have t : 4*√2 ≤ 6 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      have q : 1 ≤ 1+x^4 := by nlinarith [sq_nonneg (x^2)]
      have u := one_le_mul_of_one_le_of_one_le q (one_le_sqrt.mpr q)
      unfold foldedSine; constructor; positivity
      rw [div_le_iff₀ (by positivity)]
      norm_num; nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ 4*√2)
        (pow_le_one₀ i.1 i.2 (n := 2))]
    · norm_num [foldedSine,P]; field_simp <;> ring
    convert ((hasDerivAt_pow 3 x).const_mul (4*√2)).div
      (((hasDerivAt_pow 4 x).const_add 1).sqrt (by positivity)) (by positivity) using 1 <;> try rfl
    norm_num [foldedSine]; field_simp
    rw [sq_sqrt (by positivity : 0 ≤ 1+x^4)]; ring
  rw [foldSine]
  have e : P 1 = 4 := by norm_num [P] <;> field_simp
  convert Weight.decimal A 4000000000000 119814023 31 (by rw [e]; norm_num)
    (by decide +kernel) using 1
  norm_num

abbrev QuarticRadicalDecimal := @exercise_7_4_14
abbrev CubicRadicalDecimal := @exercise_7_4_15
abbrev CubicReciprocalDecimal := @exercise_7_4_16
abbrev ReciprocalSineExact := @exercise_7_4_18
abbrev SineRadicalDecimal := @exercise_7_4_19

end
end Bartle.RealAnalysis.Chapter07
