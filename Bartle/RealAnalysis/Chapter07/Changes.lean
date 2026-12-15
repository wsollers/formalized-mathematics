import Bartle.RealAnalysis.Chapter07.Substitution

namespace Bartle.RealAnalysis.Chapter07
noncomputable section
open Chapter06 Real Set Filter Topology
variable {a b c d : ℝ} {f g F φ v : ℝ → ℝ}

theorem change (l : a < b) (p : c < d) (m : MapsTo φ (Icc a b) (Icc c d))
    (u : φ a = c) (w : φ b = d) (D : Relative φ v (Icc a b)) (C : ContinuousOn v (Icc a b))
    (A : ContinuousOn f (Icc c d)) (T : Relative F f (Icc c d))
    (K : ∀ x ∈ Icc a b, f (φ x)*v x = g x) : HasR g a b (F d-F c) := by
  have H := (theorem_7_3_8 l ordConnected_Icc A m D C).1.congr (g := g) fun x i => K x i
  rwa [u,w,HasR.val p (noExceptions p A T)] at H

theorem sqrtChange (f F : ℝ → ℝ) (A : ContinuousOn f (Icc 1 2))
    (T : ∀ x ∈ Icc (1:ℝ) 2, HasDerivAt F (f x) x)
    (K : ∀ x ∈ Icc (1:ℝ) 4, f (√x)*(1/(2*√x)) = g x) : HasR g 1 4 (F 2-F 1) := by
  have p (x) (i : x ∈ Icc (1:ℝ) 4) : 0 < x := by linarith [i.1]
  apply change (φ := sqrt) (v := fun x => 1/(2*√x)) (by norm_num) (by norm_num) _
    sqrt_one (by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4),sqrt_nonneg (4:ℝ)]) (fun x i => (hasDerivAt_sqrt (p x i).ne').hasDerivWithinAt)
    (continuousOn_const.div (by fun_prop) fun x i => by have := p x i; positivity)
    A (fun x i => (T x i).hasDerivWithinAt) K
  intro x i; constructor <;> nlinarith [sq_sqrt (p x i).le,sqrt_nonneg x,i.1,i.2]

theorem example_7_3_9_a :
    HasR (fun x => sin (√x)/√x) 1 4 (2*(cos 1-cos 2)) := by
  convert sqrtChange (fun x => 2*sin x) (fun x => -2*cos x) (by fun_prop)
    (fun x _ => by convert (Real.hasDerivAt_cos x).const_mul (-2) using 1 <;> first | rfl | ring)
    (g := fun x => sin (√x)/√x) (by intro x _; ring) using 1 <;> first | rfl | ring

theorem example_7_3_9_b :
    HasR (fun x => sin (√x)/√x) 0 4 (2*(1-cos 2)) := by
  have L : (0:ℝ) < 4 := by norm_num
  have B : Bnd (fun x => sin (√x)/√x) 0 4 := by
    refine ⟨1,one_pos,fun x i => ?_⟩
    rcases i.1.eq_or_lt with e|e
    · simp [← e]
    rw [abs_div,div_le_iff₀ (abs_pos.mpr (sqrt_pos.mpr e).ne'),one_mul]
    exact abs_sin_le_abs
  have R' := (exercise_7_2_11 L B (fun c i => theorem_7_2_6 i.2
    ((by fun_prop : ContinuousOn (fun x => sin (√x)) (Icc c 4)).div (by fun_prop)
      fun _ j => (sqrt_pos.mpr (i.1.trans_le j.1)).ne'))).1
  convert theorem_7_3_1 L (finite_singleton 0)
    (F := fun x => -2*cos (√x)) (by fun_prop) _ R' using 1
  · norm_num [show √(4:ℝ) = 2 by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4),sqrt_nonneg (4:ℝ)]]; ring
  intro x _ n
  convert ((Real.hasDerivAt_sqrt (show x ≠ 0 from n)).cos.const_mul (-2)).hasDerivWithinAt using 1 <;> first | rfl | ring

abbrev rootP (x : ℝ) := x*√x
theorem rootD {x : ℝ} (h : 0 < x) : HasDerivAt rootP (3/2*√x) x := by
  convert (hasDerivAt_id' x).mul (hasDerivAt_sqrt h.ne') using 1 <;> try rfl
  have p := sqrt_pos.mpr h
  field_simp; nlinarith [sq_sqrt h.le]

theorem exercise_7_3_16_a : HasR (fun t => t*√(1+t^2)) 0 1 ((rootP 2-1)/3) := by
  convert change (g := fun t => t*√(1+t^2)) zero_lt_one (by norm_num : (1:ℝ) < 2)
    (φ := fun x => 1+x^2) (v := fun x => 2*x)
    (fun x i => ⟨by dsimp; nlinarith [sq_nonneg x],by dsimp; nlinarith [i.1,i.2]⟩) (by norm_num) (by norm_num)
    (fun x _ => ((p170_l55 x).const_add 1).hasDerivWithinAt) (by fun_prop)
    (f := fun x => √x/2) (F := fun x => rootP x/3) (by fun_prop)
    (fun x i => by convert ((rootD (by linarith [i.1] : 0 < x)).div_const 3).hasDerivWithinAt using 1 <;> first | rfl | ring)
    (fun _ _ => by ring) using 1
  simp [rootP]; ring

theorem exercise_7_3_16_b : HasR (fun t => t^2/√(1+t^3)) 0 2 (4/3) := by
  have A (x) (i : x ∈ Icc (1:ℝ) 9) : 0 < x := by linarith [i.1]
  convert change (g := fun t => t^2/√(1+t^3)) (by norm_num : (0:ℝ) < 2) (by norm_num : (1:ℝ) < 9)
    (φ := fun x => 1+x^3) (v := fun x => 3*x^2)
    (fun x i => ⟨by have := i.1; simp; positivity,by nlinarith [pow_le_pow_left₀ i.1 i.2 3]⟩)
    (by norm_num) (by norm_num) (fun x _ => by
      simpa using ((hasDerivAt_pow 3 x).const_add 1).hasDerivWithinAt (s := Icc 0 2)) (by fun_prop)
    (f := fun x => 1/(3*√x)) (F := fun x => (2/3)*√x)
    (continuousOn_const.div (by fun_prop) fun x i => by have := A x i; positivity)
    (fun x i => by convert ((hasDerivAt_sqrt (A x i).ne').const_mul (2/3)).hasDerivWithinAt using 1 <;> first | rfl | ring)
    (fun _ _ => by ring) using 1; norm_num; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 9),sqrt_nonneg (9:ℝ)]

theorem exercise_7_3_16_c : HasR (fun t => √(1+√t)/√t) 1 4 (4/3*(rootP 3-rootP 2)) := by
  convert sqrtChange (fun x => 2*√(1+x)) (fun x => (4/3)*rootP (1+x)) (by fun_prop)
    (fun x i => by
      convert ((rootD (by linarith [i.1] : 0 < 1+x)).comp x
        ((hasDerivAt_id' x).const_add 1)).const_mul (4/3) using 1 <;> first | rfl | ring)
    (g := fun t => √(1+√t)/√t) (fun _ _ => by ring) using 1
  norm_num; ring
theorem exercise_7_3_16_d : HasR (fun t => cos (√t)/√t) 1 4 (2*(sin 2-sin 1)) := by
  convert sqrtChange (fun x => 2*cos x) (fun x => 2*sin x) (by fun_prop)
    (fun x _ => (Real.hasDerivAt_sin x).const_mul 2)
    (g := fun t => cos (√t)/√t) (fun _ _ => by ring) using 1 <;> first | rfl | ring

theorem secondRoot (l : a < b) (u : c < d) (k : ℝ) (A : 0 < c)
    (p : a+k = c^2) (q : b+k = d^2) (C : ContinuousOn f (Icc c d))
    (F : ℝ → ℝ) (T : ∀ x ∈ Icc c d, HasDerivAt F (f x*(2*x)) x) :
    HasR (fun t => f (√(t+k))) a b (F d-F c) := by
  let v t := 1/(2*√(t+k))
  let φ t := √(t+k)
  have W (t) (i : t ∈ Icc a b) : 0 < t+k := by nlinarith [i.1]
  have U : MapsTo φ (Icc a b) (Icc c d) := by
    intro x i; unfold φ; constructor <;> nlinarith [sq_sqrt (W x i).le,sqrt_nonneg (x+k),i.1,i.2]
  have P : φ a = c := by simp [φ,p,sqrt_sq A.le]
  have Q : φ b = d := by simp [φ,q,sqrt_sq (A.trans u).le]
  obtain ⟨ψ,V,_,_,H⟩ := exercise_7_3_17 l (φ := φ) (v := v) (C.mono (image_subset_iff.mpr U))
    (fun t i => by simpa [v,φ] using (((hasDerivAt_id' t).add_const k).sqrt
      (W t i).ne').hasDerivWithinAt (s := Icc a b))
    (continuousOn_const.div (by fun_prop) fun t i => by have := W t i; positivity)
    (fun t i => by unfold v; have := W t i; positivity)
  rw [P,Q] at H
  have B := noExceptions (F := F) u (C.mul (by fun_prop : ContinuousOn (fun x => 2*x) (Icc c d)))
    (fun x i => (T x i).hasDerivWithinAt)
  have E (x) (i : x ∈ Icc c d) : ψ x = x^2-k := by
    have j : x^2-k ∈ Icc a b := by constructor <;> nlinarith [i.1,i.2]
    simpa [φ,sqrt_sq (A.le.trans i.1)] using V.1 j
  rw [HasR.val u (B.congr (g := fun x => f x*(1/v (ψ x))) (by
    intro x i; simp [E x i,v,sqrt_sq (A.le.trans i.1)]))] at H
  exact H

theorem exercise_7_3_18_a : HasR (fun x => 1/(2+√x)) 1 9 (4*(1-log (5/3))) := by
  have H := secondRoot (by norm_num : (1:ℝ) < 9) (by norm_num : (1:ℝ) < 3) 0
    one_pos (by norm_num) (by norm_num) (f := fun x => 1/(2+x))
    (continuousOn_const.div (by fun_prop) fun _ i => by linarith [i.1])
    (fun x => 2*x-4*log (2+x)) (by
      intro x i
      have p : 2+x ≠ 0 := by linarith [i.1]
      convert ((hasDerivAt_id' x).const_mul 2).sub
        ((((hasDerivAt_id' x).const_add 2).log p).const_mul 4) using 1 <;> try rfl
      field_simp; ring)
  simp only [add_zero] at H
  convert H using 1
  rw [Real.log_div (by norm_num) (by norm_num)]; norm_num; ring

theorem exercise_7_3_18_b : HasR (fun x => 1/(x*√(x+1))) 1 3 (log (3+2*√2)-log 3) := by
  have P : (1:ℝ) < √2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg (2:ℝ)]
  have Q := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have W (x) (i : x ∈ Icc (√2) 2) : 1 < x := P.trans_le i.1
  have H := secondRoot (by norm_num : (1:ℝ) < 3) (by nlinarith : √2 < 2) 1
    (by positivity) (by nlinarith) (by nlinarith) (f := fun x => 1/((x^2-1)*x))
    (continuousOn_const.div (by fun_prop) fun x i => mul_ne_zero
      (by nlinarith [W x i]) (by linarith [W x i]))
    (fun x => log (x-1)-log (x+1)) (by
      intro x i; have T := W x i
      convert (((hasDerivAt_id' x).sub_const 1).log (by linarith)).sub
        (((hasDerivAt_id' x).add_const 1).log (by linarith)) using 1 <;> try rfl
      field_simp [show x^2-1 ≠ 0 by nlinarith,show x ≠ 0 by linarith,
        show x-1 ≠ 0 by linarith,show x+1 ≠ 0 by linarith]; ring)
  have E : (2-1)/(2+1)/((√2-1)/(√2+1)) = (3+2*√2)/3 := by
    field_simp [show √2-1 ≠ 0 by linarith]; nlinarith
  have R := H.congr (g := fun x => 1/(x*√(x+1))) (by
    intro x i; dsimp only; rw [sq_sqrt (by linarith [i.1]),add_sub_cancel_right])
  convert R using 1
  rw [← log_div (by positivity) (by norm_num),← E,log_div (by norm_num)
    (div_ne_zero (by linarith) (by positivity)),
    log_div (by linarith) (by positivity),log_div (by linarith) (by positivity)]

theorem exercise_7_3_18_c : HasR (fun x => √x/(1+√x)) 1 4 (2*(1/2+log (3/2))) := by
  have H := secondRoot (by norm_num : (1:ℝ) < 4) (by norm_num : (1:ℝ) < 2) 0
    one_pos (by norm_num) (by norm_num) (f := fun x => x/(1+x))
    (continuousOn_id.div (by fun_prop) fun _ i => by linarith [i.1])
    (fun x => x^2-2*x+2*log (1+x)) (by
      intro x i
      have p : 1+x ≠ 0 := by linarith [i.1]
      convert ((p170_l55 x).sub ((hasDerivAt_id' x).const_mul 2)).add
        ((((hasDerivAt_id' x).const_add 1).log p).const_mul 2) using 1 <;> try rfl
      field_simp; ring)
  simp only [add_zero] at H; convert H using 1
  rw [log_div (by norm_num) (by norm_num)]; norm_num; ring

theorem hint_7_3_18_c_counterexample :
    ¬ HasR (fun x => √x/(1+√x)) 1 4 (2*(3/2+log (3/2))) :=
  fun h => by linarith [theorem_7_1_2 (by norm_num) h exercise_7_3_18_c]

theorem exercise_7_3_18_d : HasR (fun x => 1/(√x*(x+4))) 1 4 (arctan 1-arctan (1/2)) := by
  have H := secondRoot (by norm_num : (1:ℝ) < 4) (by norm_num : (1:ℝ) < 2) 0
    one_pos (by norm_num) (by norm_num) (f := fun x => 1/(x*(x^2+4)))
    (continuousOn_const.div (by fun_prop) fun x i => by
      have p : 0 < x := by linarith [i.1]
      positivity)
    (fun x => arctan (x/2)) (by
      intro x i; have p : 0 < x := by linarith [i.1]
      convert (Real.hasDerivAt_arctan (x/2)).comp x ((hasDerivAt_id' x).div_const 2) using 1 <;> try rfl
      field_simp; ring)
  norm_num at H
  rw [arctan_one]
  apply H.congr
  intro x i; simp [sq_sqrt (by linarith [i.1] : 0 ≤ x),mul_comm]

theorem hint_7_3_19_a :
    Tendsto (fun c => J (fun x => √x/(1+√x)) c 4) (𝓝[>] 0)
      (𝓝 (J (fun x => √x/(1+√x)) 0 4)) := by
  have C : Continuous (fun x => √x/(1+√x)) := continuous_sqrt.div (by fun_prop) (by intro x; positivity)
  have h := theorem_7_2_6 (by norm_num : (0:ℝ) < 4) C.continuousOn
  exact (exercise_7_2_11 (by norm_num) (theorem_7_1_5 (by norm_num) h)
    (fun _ i => theorem_7_2_6 i.2 C.continuousOn)).2

theorem hint_7_3_19_c_counterexample :
    J (fun x => √(1+2*|x|)) (-1) 1 ≠ 2*J (fun x => √(1+x)) 0 1 := by
  rw [exercise_7_3_19_c.2]
  intro H
  have Z := exercise_7_2_8 zero_lt_one (f := fun x => √(1+2*x)-√(1+x)) (by fun_prop)
    (fun x i => sub_nonneg.mpr (sqrt_le_sqrt (by linarith [i.1])))
    (by rw [HasR.val zero_lt_one ((value zero_lt_one (theorem_7_2_6 zero_lt_one (by fun_prop :
      ContinuousOn (fun x => √(1+2*x)) (Icc 0 1)))).sub (value zero_lt_one
        (theorem_7_2_6 zero_lt_one (by fun_prop : ContinuousOn (fun x => √(1+x)) (Icc 0 1)))))]
        linarith) 1 (by norm_num)
  exact (sqrt_lt_sqrt (by norm_num) (by norm_num : (1:ℝ)+1 < 1+2*1)).ne' (sub_eq_zero.mp Z)

abbrev SineRootSubstitution := @example_7_3_9_a
abbrev SineRootAtZero := @example_7_3_9_b
abbrev ShiftedSquareRootIntegral := @exercise_7_3_16_a
abbrev ShiftedCubicRootIntegral := @exercise_7_3_16_b
abbrev NestedRootIntegral := @exercise_7_3_16_c
abbrev CosineRootIntegral := @exercise_7_3_16_d
abbrev ReciprocalTranslatedRoot := @exercise_7_3_18_a
abbrev InverseShiftedRootLog := @exercise_7_3_18_b
abbrev RootFractionIntegral := @exercise_7_3_18_c
abbrev RootArctangentDifference := @exercise_7_3_18_d
abbrev RootFractionHintFailure := @hint_7_3_18_c_counterexample
abbrev ShrinkingLowerRootLimit := @hint_7_3_19_a
abbrev EvenRadicalHintFailure := @hint_7_3_19_c_counterexample

end
end Bartle.RealAnalysis.Chapter07
