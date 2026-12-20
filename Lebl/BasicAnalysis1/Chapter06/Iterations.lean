import Lebl.BasicAnalysis1.Chapter06.Linear
import Lebl.BasicAnalysis1.Chapter06.Series

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Chapter02 Chapter05

theorem stepPoly {F : Law} {u v : ℝ → ℝ} {y : ℝ} {n : ℕ}
    (h : Picard F 0 y n = u) (i : Continuous (along F u)) (j : v 0 = y)
    (k : ∀ x, HasDerivAt v (along F u x) x) : Picard F 0 y (n+1) = v := by
  ext x
  change y + area (along F (Picard F 0 y n)) 0 x = v x
  rw [h,everywhere i k,j]
  ring

theorem p250_l27 (n : ℕ) : Picard Prod.snd 0 1 n =
    fun x => prefixSum (expTerm x) (n+1) := by
  let u := expCoeff
  have e : dc u = u := expFixed
  have v (m : ℕ) : poly u 0 m = fun x => prefixSum (expTerm x) m := by
    ext x
    simp [poly,prefixSum,Power,p106_l65,u,expCoeff,expTerm,div_eq_mul_inv,mul_comm]
  rw [← v]
  induction n with
  | zero =>
    ext x
    simp [Picard,p248_l05,poly,prefixSum,Power,p106_l65,u,expCoeff]
  | succ n ih =>
    apply stepPoly ih (polyCont _ _ _)
    · rw [poly,sub_self,prefixSum,Finset.sum_range_succ']
      simp [Power,p106_l65,u,expCoeff]
    · intro x
      rw [show along Prod.snd (poly u 0 (n+1)) x = poly (dc u) 0 (n+1) x by rw [e]; rfl]
      exact p242_l34 _ _ _ _
abbrev ExponentialPicardPolynomials := p250_l27

theorem p250_l28 (x : ℝ) : Picard Prod.snd 0 1 0 x = 1 ∧
    Picard Prod.snd 0 1 1 x = 1+x ∧ Picard Prod.snd 0 1 2 x = 1+x+x^2/2 ∧
    Picard Prod.snd 0 1 3 x = 1+x+x^2/2+x^3/6 ∧
    Lim (fun n => Picard Prod.snd 0 1 n x) (Real.exp x) := by
  have t := (example_2_6_7 x).2
  refine ⟨rfl,?_,?_,?_,?_⟩
  · norm_num [p250_l27,prefixSum,Finset.sum_range_succ,expTerm,Nat.factorial]
  · norm_num [p250_l27,prefixSum,Finset.sum_range_succ,expTerm,Nat.factorial]
  · norm_num [p250_l27,prefixSum,Finset.sum_range_succ,expTerm,Nat.factorial]
  · simp only [p250_l27]
    exact p087_l38.mp t
abbrev FirstExponentialIterates := p250_l28

def xyLaw : Law := fun t => t.1*t.2
theorem exercise_6_3_4 (x : ℝ) :
    Picard xyLaw 0 2 0 x = 2 ∧ Picard xyLaw 0 2 1 x = 2+x^2 ∧
    Picard xyLaw 0 2 2 x = 2+x^2+x^4/4 ∧
    Picard xyLaw 0 2 3 x = 2+x^2+x^4/4+x^6/24 ∧
    Picard xyLaw 0 2 4 x = 2+x^2+x^4/4+x^6/24+x^8/192 := by
  have z : Picard xyLaw 0 2 0 = fun _ => 2 := rfl
  have a : Picard xyLaw 0 2 1 = fun t => 2+t^2 := by
    apply stepPoly z (by unfold along xyLaw; fun_prop) (by norm_num)
    intro t
    convert! ((hasDerivAt_id' t).fun_pow 2).const_add 2 using 1
    norm_num [along,xyLaw] <;> ring
  have b : Picard xyLaw 0 2 2 = fun t => 2+t^2+t^4/4 := by
    apply stepPoly a (by unfold along xyLaw; fun_prop) (by norm_num)
    intro t
    have w := hasDerivAt_id' t
    convert! ((w.fun_pow 2).const_add 2).add ((w.fun_pow 4).div_const 4) using 1
    norm_num [along,xyLaw] <;> ring
  have c : Picard xyLaw 0 2 3 = fun t => 2+t^2+t^4/4+t^6/24 := by
    apply stepPoly b (by unfold along xyLaw; fun_prop) (by norm_num)
    intro t
    have w := hasDerivAt_id' t
    convert! (((w.fun_pow 2).const_add 2).add ((w.fun_pow 4).div_const 4)).add
      ((w.fun_pow 6).div_const 24) using 1
    norm_num [along,xyLaw] <;> ring
  have d : Picard xyLaw 0 2 4 = fun t => 2+t^2+t^4/4+t^6/24+t^8/192 := by
    apply stepPoly c (by unfold along xyLaw; fun_prop) (by norm_num)
    intro t
    have w := hasDerivAt_id' t
    convert! ((((w.fun_pow 2).const_add 2).add ((w.fun_pow 4).div_const 4)).add
      ((w.fun_pow 6).div_const 24)).add ((w.fun_pow 8).div_const 192) using 1
    norm_num [along,xyLaw] <;> ring
  exact ⟨rfl,congrFun a x,congrFun b x,congrFun c x,congrFun d x⟩
abbrev FourQuadraticTimeIterates := exercise_6_3_4

end Lebl.BasicAnalysis1.Chapter06
