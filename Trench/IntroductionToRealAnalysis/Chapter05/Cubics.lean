import Trench.IntroductionToRealAnalysis.Chapter05.Ridges
import Trench.IntroductionToRealAnalysis.Chapter05.SmoothPartials

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Real Set
open Partials (CoordinateSmooth smoothIff)
variable {n : ℕ}

theorem smoothThrough {f : E n → ℝ} (k : ℕ) (h : ContDiff ℝ (↑(k+1 : ℕ)) f)
    (x : E n) : through k f x := by
  induction k generalizing f with
  | zero => exact h.differentiable (by simp) _
  | succ k ih =>
    have c := (smoothIff isOpen_univ (k+1+1)).mpr h.contDiffOn
    exact ⟨h.differentiable (by simp) _,fun i => ih (contDiffOn_univ.mp
      ((smoothIff isOpen_univ _).mp (c i).2))⟩

structure Three (f g h j : ℝ → ℝ) : Prop where
  one : ∀ t, HasDerivAt f (g t) t
  two : ∀ t, HasDerivAt g (h t) t
  three : ∀ t, HasDerivAt h (j t) t

theorem Three.mul {f g h j a b c d : ℝ → ℝ} (u : Three f g h j) (v : Three a b c d) :
    Three (fun t => f t*a t) (fun t => g t*a t+f t*b t)
      (fun t => h t*a t+2*g t*b t+f t*c t)
      (fun t => j t*a t+3*h t*b t+3*g t*c t+f t*d t) := by
  refine ⟨fun t => (u.one t).mul (v.one t),fun t => ?_,fun t => ?_⟩
  · convert! ((u.two t).mul (v.one t)).add ((u.one t).mul (v.two t)) using 1; ring
  · convert! (((u.three t).mul (v.one t)).add (((u.two t).const_mul 2).mul (v.two t))).add
      ((u.one t).mul (v.three t)) using 1; ring

theorem tripleSin (a : ℝ) :
    Three (fun t => sin (t*a)) (fun t => a*cos (t*a))
      (fun t => -a^2*sin (t*a)) (fun t => -a^3*cos (t*a)) := by
  have u (t : ℝ) := (hasDerivAt_id' t).mul_const a
  refine ⟨fun t => ?_,fun t => ?_,fun t => ?_⟩
  · convert! (u t).sin using 1; ring
  · convert! (u t).cos.const_mul a using 1; ring
  · convert! (u t).sin.const_mul (-a^2) using 1; ring

theorem tripleExp (a : ℝ) :
    Three (fun t => exp (t*a)) (fun t => a*exp (t*a))
      (fun t => a^2*exp (t*a)) (fun t => a^3*exp (t*a)) := by
  have u (t : ℝ) := ((hasDerivAt_id' t).mul_const a).exp
  refine ⟨fun t => ?_,fun t => ?_,fun t => ?_⟩
  · convert! u t using 1; ring
  · convert! (u t).const_mul a using 1; ring
  · convert! (u t).const_mul (a^2) using 1; ring

theorem tripleCos (a : ℝ) :
    Three (fun t => cos (t*a)) (fun t => -a*sin (t*a))
      (fun t => -a^2*cos (t*a)) (fun t => a^3*sin (t*a)) := by
  have u (t : ℝ) := (hasDerivAt_id' t).mul_const a
  refine ⟨fun t => ?_,fun t => ?_,fun t => ?_⟩
  · convert! (u t).cos using 1; ring
  · convert! (u t).sin.const_mul (-a) using 1; ring
  · convert! (u t).cos.const_mul (-a^2) using 1; ring

theorem cubicOfPath {f : E n → ℝ} {F g h j : ℝ → ℝ} (x y : E n)
    (d : ContDiff ℝ 3 f) (e : (fun t => f (path x (y-x) t)) = F)
    (u : Three F g h j) :
    p361_l57 f 3 x y = F 0+g 0+h 0/2+j 0/6 := by
  let R := fun k t => definition_5_4_7 k f (path x (y-x) t) (y-x)
  have w (k : ℕ) (a : k ≤ 2) (t : ℝ) : HasDerivAt (R k) (R (k+1) t) t :=
    p358_l08 x _ t ((smoothThrough 2 (by simpa using d) _).down a)
  have a : R 0 = F := e
  have b : R 1 = g := funext fun t => (w 0 (by decide) t).unique (a.symm ▸ u.one t)
  have c : R 2 = h := funext fun t => (w 1 (by decide) t).unique (b.symm ▸ u.two t)
  have q : R 3 = j := funext fun t => (w 2 (by decide) t).unique (c.symm ▸ u.three t)
  rw [← a,← b,← c,← q]
  norm_num [R,path,p361_l57,Finset.sum_range_succ,Nat.factorial]

theorem exercise_5_4_16_a (x : E 2) :
    p361_l57 (fun z => exp (z 0)*cos (z 1)) 3 0 x =
      1+x 0+(x 0^2-x 1^2)/2+(x 0^3-3*x 0*x 1^2)/6 := by
  rw [cubicOfPath (f := fun z : E 2 => exp (z 0)*cos (z 1)) 0 x
    (by fun_prop) (by ext; simp [path]) ((tripleExp (x 0)).mul (tripleCos (x 1)))]
  simp; ring

theorem exercise_5_4_16_b (x : E 2) :
    p361_l57 (fun z => exp (-z 0-z 1)) 3 0 x =
      1-x 0-x 1+(x 0+x 1)^2/2-(x 0+x 1)^3/6 := by
  rw [cubicOfPath (f := fun z : E 2 => exp (-z 0-z 1)) 0 x
    (by fun_prop) (by ext; simp [path]; ring) (tripleExp (-x 0-x 1))]
  simp; ring

theorem exercise_5_4_16_c (x : E 3) :
    p361_l57 (fun z => (z 0+z 1+z 2-3)^5) 3 !₂[1,1,1] x = 0 := by
  let a := x 0+x 1+x 2-3
  have u : Three (fun t => t^5*a^5) (fun t => 5*t^4*a^5)
      (fun t => 20*t^3*a^5) (fun t => 60*t^2*a^5) := by
    refine ⟨fun t => ?_,fun t => ?_,fun t => ?_⟩
    · convert! (hasDerivAt_pow 5 t).mul_const (a^5) using 1 <;> norm_num
    · convert! ((hasDerivAt_pow 4 t).const_mul 5).mul_const (a^5) using 1 <;> norm_num <;> ring <;> simp
    · convert! ((hasDerivAt_pow 3 t).const_mul 20).mul_const (a^5) using 1 <;> norm_num <;> ring <;> simp
  rw [cubicOfPath (f := fun z : E 3 => (z 0+z 1+z 2-3)^5) !₂[1,1,1] x
    (by fun_prop) (by ext; simp [path,a]; ring) u]
  norm_num

theorem exercise_5_4_16_d (x : E 3) :
    p361_l57 (fun z => sin (z 0)*sin (z 1)*sin (z 2)) 3 0 x = x 0*x 1*x 2 := by
  rw [cubicOfPath (f := fun z : E 3 => sin (z 0)*sin (z 1)*sin (z 2)) 0 x
    (by fun_prop) (by ext; simp [path]) (((tripleSin (x 0)).mul (tripleSin (x 1))).mul
      (tripleSin (x 2)))]
  simp; ring

abbrev ExponentialCosineCubic := @exercise_5_4_16_a -- 368:46-48
abbrev NegativeExponentialCubic := @exercise_5_4_16_b -- 368:49-51
abbrev VanishingCubicOfShiftedFifthPower := @exercise_5_4_16_c -- 368:52-54
abbrev ProductOfSinesCubic := @exercise_5_4_16_d -- 368:55-57

end Trench.IntroductionToRealAnalysis.Chapter05
