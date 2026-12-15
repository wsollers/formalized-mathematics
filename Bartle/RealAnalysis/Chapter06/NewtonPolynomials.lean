import Bartle.RealAnalysis.Chapter06.Newton

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Filter Topology Chapter05

abbrev cubicA (x : ℝ) := x^3-2*x-5
abbrev slopeA (x : ℝ) := 3*x^2-2
abbrev pathA := runNewton cubicA slopeA 2

theorem hint_6_4_19 :
    cubicA 2 < 0 ∧ 0 < cubicA 2.2 ∧ |pathA 3-2.0945515| < 0.00000005 := by
  norm_num [pathA,runNewton,Function.iterate_succ_apply',p201_l18,cubicA,slopeA]

theorem exercise_6_4_19 : ∃ r ∈ Icc (2:ℝ) 2.2, cubicA r = 0 ∧
    (∀ n, pathA n ∈ Icc (2:ℝ) 2.2 ∧ |pathA (n+1)-r| ≤ 0.7*|pathA n-r|^2) ∧
    |pathA 3-r| < 0.0000005 := by
  obtain ⟨r,⟨l,u⟩,h⟩ := theorem_5_3_5 (f := cubicA) (by norm_num : (2.09:ℝ) ≤ 2.1)
    (by unfold cubicA; fun_prop) (by left; norm_num [cubicA])
  have v : r ∈ Icc (2:ℝ) 2.2 := ⟨by linarith,by linarith⟩
  have H : Relative cubicA slopeA (Icc 2 2.2) := fun t _ => by
    simpa [slopeA,cubicA] using (((p174_l11 t).sub
      ((hasDerivAt_id' t).const_mul 2)).sub_const 5).hasDerivWithinAt (s := Icc 2 2.2)
  have G : Relative slopeA (fun t => 6*t) (Icc 2 2.2) := fun t _ => by
    apply HasDerivAt.hasDerivWithinAt
    convert ((p170_l55 t).const_mul 3).sub_const 2 using 1; ring
  have S (x : ℝ) (m : x ∈ Icc (2:ℝ) 2.2) :
      |p201_l18 cubicA slopeA x-r| ≤ 0.7*|x-r|^2 := by
    rw [show (0.7:ℝ) = 14/(2*10) by norm_num]
    exact p202_l38 ordConnected_Icc H G m v h (by norm_num)
      (le_trans (by unfold slopeA; nlinarith [m.1]) (le_abs_self _))
      (fun t ht => abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have W (n : ℕ) : pathA n ∈ Icc (2:ℝ) 2.2 := by
    induction n with
    | zero => norm_num [pathA,runNewton]
    | succ n ih =>
      have z : |pathA n-r| ≤ 0.11 := abs_le.mpr ⟨by linarith [ih.1],by linarith [ih.2]⟩
      have B := (S _ ih).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) z 2)
        (by norm_num))
      obtain ⟨p,q⟩ := abs_le.mp B
      rw [pathA,runNewton,Function.iterate_succ_apply']
      change p201_l18 cubicA slopeA (pathA n) ∈ _
      exact ⟨by linarith,by linarith⟩
  have E (n : ℕ) : |pathA (n+1)-r| ≤ 0.7*|pathA n-r|^2 := by
    rw [pathA,runNewton,Function.iterate_succ_apply']; exact S _ (W n)
  refine ⟨r,v,h,fun n => ⟨W n,E n⟩,?_⟩
  have b₀ : |pathA 0-r| ≤ 0.1 := abs_le.mpr ⟨by change -0.1 ≤ 2-r; linarith,by change 2-r ≤ 0.1; linarith⟩
  have b₁ : |pathA 1-r| ≤ 0.007 := by nlinarith [E 0,abs_nonneg (pathA 0-r)]
  have b₂ : |pathA 2-r| ≤ 0.000035 := by nlinarith [E 1,abs_nonneg (pathA 1-r)]
  nlinarith [E 2,abs_nonneg (pathA 2-r)]

theorem exercise_6_4_20 :
    let f := fun t : ℝ => t^4-t-3
    ∃ x y, |x-1.45262688| < 0.000000005 ∧ |y+1.16403514| < 0.000000005 ∧
      ∀ z, f z = 0 ↔ z = x ∨ z = y := by
  intro f
  obtain ⟨x,⟨l,r⟩,p⟩ := theorem_5_3_5 (f := f) (by norm_num : (1.452626875:ℝ) ≤ 1.452626885)
    (by unfold f; fun_prop) (by left; norm_num [f])
  obtain ⟨y,⟨s,t⟩,q⟩ := theorem_5_3_5 (f := f) (by norm_num : (-1.164035145:ℝ) ≤ -1.164035135)
    (by unfold f; fun_prop) (by right; norm_num [f])
  refine ⟨x,y,abs_lt.mpr ⟨by linarith,by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩,
    fun z => ⟨fun u => ?_,fun v => v.elim (fun h => h.symm ▸ p) (fun h => h.symm ▸ q)⟩⟩
  have B (w : ℝ) (v : f w = 0) : z = w ∨ (z+w)*(z^2+w^2) = 1 := by
    have A : (z-w)*((z+w)*(z^2+w^2)-1) = 0 := by unfold f at u v; linear_combination u-v
    exact (mul_eq_zero.mp A).imp sub_eq_zero.mp sub_eq_zero.mp
  rcases le_total z 0 with a|a
  · right; exact (B y q).resolve_right (ne_of_lt (lt_of_le_of_lt
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) zero_lt_one))
  left
  have u : 1 < z+x := by linarith
  have v : 1 < z^2+x^2 := by nlinarith [sq_nonneg z]
  exact (B x p).resolve_right (ne_of_gt (by nlinarith))

abbrev cubicB (x : ℝ) := x^3-x-1
abbrev slopeB (x : ℝ) := 3*x^2-1
abbrev jumpB := p201_l18 cubicB slopeB

theorem smallCubic {x : ℝ} (p : x ≤ 1) : cubicB x < 0 := by
  unfold cubicB
  rcases le_total x (-1) with q|q
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show x ≤ 0 by linarith) (show 0 ≤ x^2-1 by nlinarith)]
  rcases le_total x 0 with z|z
  · by_cases h : x = -1
    · norm_num [h]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg z (sq_nonneg x)]
  nlinarith [pow_le_one₀ z p (n := 2),mul_le_mul_of_nonneg_right (pow_le_one₀ z p (n := 2)) z]

theorem exercise_6_4_21 : ∃ r : ℝ, 1 < r ∧ |r-1.32471796| < 0.000000005 ∧
    ∀ y, cubicB y = 0 ↔ y = r := by
  obtain ⟨r,⟨l,u⟩,e⟩ := theorem_5_3_5 (f := cubicB) (by norm_num : (1.324717955:ℝ) ≤ 1.324717965)
    (by unfold cubicB; fun_prop) (by left; norm_num [cubicB])
  refine ⟨r,by linarith,abs_lt.mpr ⟨by linarith,by linarith⟩,fun y => ⟨fun h => ?_,fun h => h.symm ▸ e⟩⟩
  have p : 1 < y := lt_of_not_ge fun q => (smallCubic q).ne h
  unfold cubicB at e h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (y-r)*(y^2+y*r+r^2-1) = 0 by linear_combination h-e)).resolve_right
  nlinarith

theorem jumpIdentity (x : ℝ) (h : slopeB x ≠ 0) :
    jumpB x = (2*x^3+1)/(3*x^2-1) := by
  unfold jumpB p201_l18 cubicB slopeB; unfold slopeB at h
  rw [eq_div_iff h,sub_mul,div_mul_cancel₀ _ h]; ring

theorem shiftNewton {g : ℝ → ℝ} {x r : ℝ} (n : ℕ)
    (T : Tendsto (fun k => g^[k] (g^[n] x)) atTop (𝓝 r)) :
    Tendsto (fun k => g^[k] x) atTop (𝓝 r) := by
  rw [← tendsto_add_atTop_iff_nat n]; simpa [Function.iterate_add_apply] using T

theorem positiveBasin {x r : ℝ} (p : 1 < x) (u : 1 < r) (z : cubicB r = 0) :
    Tendsto (fun n => jumpB^[n] x) atTop (𝓝 r) := by
  have R (t : ℝ) (l : 1 < t) : 0 < 3*t^2-1 := by nlinarith
  have A (t : ℝ) (l : 1 < t) : jumpB t-r = (t-r)^2*(2*t+r)/(3*t^2-1) := by
    rw [jumpIdentity _ (R t l).ne']
    have d := R t l
    unfold cubicB at z
    rw [eq_div_iff d.ne',sub_mul,div_mul_cancel₀ _ d.ne']; linear_combination -z
  have B (t : ℝ) (l : 1 < t) : r ≤ jumpB t := by
    apply sub_nonneg.mp; rw [A _ l]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (R _ l).le
  apply shiftNewton 1
  apply (contractOrbit (g := jumpB) (I := Ici r) (r := r)
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) (show jumpB x ∈ Ici r from B _ p) ?_).2
  intro t (m : r ≤ t)
  have l := u.trans_le m
  refine ⟨B _ l,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (B _ l)),abs_of_nonneg (sub_nonneg.mpr m),A _ l,
    div_le_iff₀ (R _ l),sq,mul_assoc]
  have C : (t-r)*(2*t+r) ≤ 2/3*(3*t^2-1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left C (sub_nonneg.mpr m)]

theorem exercise_6_4_21_a {r : ℝ} (u : 1 < r) (z : cubicB r = 0) :
    jumpB 2 = 17/11 ∧ Tendsto (runNewton cubicB slopeB 2) atTop (𝓝 r) :=
  ⟨by norm_num [jumpB,p201_l18,cubicB,slopeB],positiveBasin (by norm_num) u z⟩

abbrev FirstCubicBracket := @hint_6_4_19
abbrev CubicErrorIteration := @exercise_6_4_19
abbrev QuarticRootPair := @exercise_6_4_20
abbrev PlasticRoot := @exercise_6_4_21
abbrev PositiveCubicStart := @exercise_6_4_21_a

end
end Bartle.RealAnalysis.Chapter06
