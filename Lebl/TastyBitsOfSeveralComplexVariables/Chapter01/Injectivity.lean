import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Inverse
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Rank
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Algebra.MvPolynomial.PDeriv

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Function Set Filter Metric Complex
open scoped Topology ContDiff Real

theorem p043_l53 :
    ContDiff ℝ ∞ (fun x : ℝ => x^3) ∧ Bijective (fun x : ℝ => x^3) ∧
    ∀ g : ℝ → ℝ, LeftInverse g (fun x => x^3) → ¬ DifferentiableAt ℝ g 0 := by
  refine ⟨by fun_prop, ⟨(show Odd 3 from ⟨1,rfl⟩).strictMono_pow.injective, ?_⟩, ?_⟩
  · intro y
    let r := |y| + 1
    have hr : 1 ≤ r := by unfold r; linarith [abs_nonneg y]
    have hr' : r ≤ r^3 := by nlinarith [sq_nonneg (r-1), mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg r)]
    have he : |y| < r := lt_add_one _
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc (f := fun t : ℝ => t^3)
      (by linarith : -r ≤ r) (by fun_prop) (show y ∈ Icc ((-r)^3) (r^3) by
        constructor <;> linarith [le_abs_self y, neg_le_abs y])
    exact ⟨x,hx⟩
  intro g hl hd
  have h : HasDerivAt g (deriv g 0) ((0:ℝ)^3) := by simpa using hd.hasDerivAt
  have e := (h.comp 0 (h := fun x : ℝ => x^3) ((hasDerivAt_id' (0:ℝ)).pow 3)).unique
    (show HasDerivAt (g ∘ (fun x : ℝ => x^3)) 1 0 by rw [hl.id]; exact hasDerivAt_id' _)
  norm_num at e
abbrev SmoothBijectionWithSingularInverse := p043_l53

theorem exercise_1_6_7 :
    ∃ F : ℂ → Space 2, Differentiable ℂ F ∧ Injective F ∧
      range F = {z | z 0 ^ 2 = z 1 ^ 3} ∧ HasDerivAt F 0 0 := by
  let F := fun t : ℂ => ![t^3,t^2]
  have recovery (t : ℂ) : F t 0 / F t 1 = t := by
    by_cases h : t = 0
    · simp [F,h]
    · simp [F]; field_simp
  refine ⟨F,differentiable_pi.mpr (fun i => by fin_cases i <;> simp [F] <;> fun_prop),
    (show LeftInverse (fun z : Space 2 => z 0 / z 1) F from recovery).injective, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨t,rfl⟩
      simp [F]; ring
    · intro e
      change z 0 ^ 2 = z 1 ^ 3 at e
      refine ⟨z 0 / z 1, ?_⟩
      by_cases h : z 1 = 0
      · have h0 : z 0 = 0 := by simpa [h] using e
        funext i; fin_cases i <;> simp [F,h,h0]
      have h2 : (z 0 / z 1)^2 = z 1 := by rw [div_pow,e]; field_simp
      funext i; fin_cases i
      · simp [F,pow_succ _ 2,h2,h]; field_simp
      · exact h2
  · apply hasDerivAt_pi.mpr
    intro i; fin_cases i
    · norm_num [F] <;> simpa using! (hasDerivAt_id' (0:ℂ)).pow 3
    · norm_num [F] <;> simpa using! (hasDerivAt_id' (0:ℂ)).pow 2
abbrev InjectiveCuspParametrization := exercise_1_6_7

theorem exercise_1_6_8 :
    ∃ f : ℝ → ℝ × ℝ, Continuous f ∧ Injective f ∧
      ∀ g : range f → ℝ, LeftInverse g (rangeFactorization f) → ¬ Continuous g := by
  let f := fun t : ℝ => (t/(1+t^2)^2,t^2/(1+t^2)^2)
  have recov (t : ℝ) : (f t).2 / (f t).1 = t := by
    by_cases h : t = 0
    · simp [f,h]
    · have h' : 0 < 1+t^2 := by positivity
      simp only [f]; field_simp
  refine ⟨f, by unfold f; fun_prop (disch := first | positivity | intro x; positivity),
    (show LeftInverse (fun p : ℝ × ℝ => p.2 / p.1) f from recov).injective, ?_⟩
  intro g hg hc
  have ht : Tendsto (fun t => rangeFactorization f t⁻¹) (𝓝[>] (0:ℝ))
      (𝓝 (rangeFactorization f 0)) := by
    rw [tendsto_subtype_rng]
    let h := fun t : ℝ => (t^3/(1+t^2)^2,t^2/(1+t^2)^2)
    have he : (fun t : ℝ => f t⁻¹) = h := by
      funext t
      by_cases e : t = 0
      · simp [e,h,f]
      have ht' : 0 < 1+t^2 := by positivity
      have ht'' : 0 < 1+t⁻¹^2 := by positivity
      ext <;> simp only [f,h] <;> field_simp <;> ring
    change Tendsto (fun t : ℝ => f t⁻¹) _ (𝓝 (f 0))
    rw [he, show f 0 = h 0 by simp [f,h]]
    exact (show Continuous h by unfold h; fun_prop (disch := first | positivity | intro x; positivity)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have ht' : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa [comp_def,hg _] using (hc.continuousAt.tendsto.comp ht)
  obtain ⟨t,ht₁,ht₂⟩ := ((ht'.eventually (gt_mem_nhds one_pos)).and
    (tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (1:ℝ)))).exists
  exact ht₁.not_ge ht₂
abbrev ContinuousInjectionNotEmbedding := exercise_1_6_8

open Polynomial in
theorem exercise_1_6_9 (p : ℂ[X]) (h : ∀ z, deriv (fun x => p.eval x) z ≠ 0) :
    ∃ q : ℂ[X], LeftInverse q.eval p.eval ∧ RightInverse q.eval p.eval := by
  have he : p.derivative.degree = 0 := by
    by_contra hn
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p.derivative hn
    exact h x ((p.deriv (x := x)).trans hx)
  have hd : p.derivative.natDegree = 0 := natDegree_eq_of_degree_eq_some he
  rw [natDegree_derivative] at hd
  obtain ⟨a,b,hp⟩ := exists_eq_X_add_C_of_natDegree_le_one (show p.natDegree ≤ 1 by omega)
  subst p
  have ha : a ≠ 0 := by simpa [Polynomial.deriv] using h 0
  refine ⟨C a⁻¹ * (X - C b),fun x => ?_,fun x => ?_⟩ <;> simp [ha, mul_assoc]
abbrev PolynomialInverseInOneVariable := exercise_1_6_9

theorem exercise_1_6_11 :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z, deriv f z ≠ 0) ∧ ¬ Injective f ∧ ¬ Surjective f := by
  refine ⟨exp,differentiable_exp,fun z => by simp [exp_ne_zero],?_,?_⟩
  · intro h
    have := h (exp_two_pi_mul_I.trans exp_zero.symm)
    exact (mul_ne_zero (mul_ne_zero (by norm_num)
      (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) this
  · intro h
    obtain ⟨z,hz⟩ := h 0
    exact exp_ne_zero z hz
abbrev ExponentialJacobianCounterexample := exercise_1_6_11

-- The reciprocal secant slope extends at a regular point. Its own
-- secant slope is bounded at infinity by openness and injectivity.
theorem exercise_1_6_12 {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hi : Injective f) :
    Surjective f ∧ ∃ a b : ℂ, a ≠ 0 ∧ ∀ z, f z = a*z+b := by
  have ho := (hf.differentiableOn.analyticOnNhd isOpen_univ).is_constant_or_isOpenMap.resolve_left
    (by rintro ⟨w,hw⟩; exact zero_ne_one (hi ((hw 0).trans (hw 1).symm)))
  obtain ⟨a,ha⟩ : ∃ a, deriv f a ≠ 0 := by
    by_contra! h
    exact zero_ne_one (hi (is_const_of_deriv_eq_zero hf h 0 1))
  let q := fun z => (dslope f a z)⁻¹
  have hs (g : ℂ → ℂ) (h : Differentiable ℂ g) : Differentiable ℂ (dslope g a) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr h.differentiableOn)
  have hn (z) : dslope f a z ≠ 0 := by
    by_cases e : z = a
    · simpa [e,dslope_same] using ha
    · rw [dslope_of_ne _ e,slope_def_module,smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr e)) (sub_ne_zero.mpr (hi.ne e))
  have hq : Differentiable ℂ q := (hs f hf).inv hn
  have hd := hs q hq
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ((ho _ (isOpen_ball (x := a) (ε := 1))).mem_nhds
    (mem_image_of_mem f (mem_ball_self one_pos)))
  obtain ⟨M,hm⟩ := (isCompact_closedBall a 1).exists_bound_of_continuousOn hd.continuous.continuousOn
  have hb : Bornology.IsBounded (range (dslope q a)) := by
    refine (isBounded_closedBall (x := (0:ℂ)) (r := max M (r⁻¹+‖q a‖))).subset ?_
    rintro _ ⟨z,rfl⟩
    rw [mem_closedBall_zero_iff]
    by_cases e : z ∈ closedBall a 1
    · exact (hm _ e).trans (le_max_left _ _)
    have hza : 1 < ‖z-a‖ := not_le.mp (mt mem_closedBall_iff_norm.mpr e)
    have hfa : r ≤ ‖f z - f a‖ := by
      by_contra! h
      obtain ⟨w,hw,eq⟩ := hsub (mem_ball_iff_norm.mpr h)
      exact e (hi eq ▸ ball_subset_closedBall hw)
    have he : z ≠ a := sub_ne_zero.mp (norm_pos_iff.mp (zero_lt_one.trans hza))
    have eq : dslope q a z = (f z - f a)⁻¹ - (z-a)⁻¹ * q a := by
      rw [dslope_of_ne _ he,slope_def_module,smul_eq_mul,mul_sub]
      congr 1
      simp only [q,dslope_of_ne _ he,slope_def_module,smul_eq_mul,mul_inv,inv_inv]
      field_simp
    rw [eq]
    refine (norm_sub_le _ _).trans ((add_le_add ?_ ?_).trans (le_max_right _ _))
    · rw [norm_inv]; exact inv_anti₀ hr hfa
    · rw [norm_mul,norm_inv]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hza.le)
  obtain ⟨c,hc⟩ := hd.exists_const_forall_eq_of_bounded hb
  have eq (z) : (z-a)*c = q z - q a := by
    simpa [hc,smul_eq_mul] using sub_smul_dslope q a z
  have hc0 : c = 0 := by
    by_contra h
    have hh := eq (a - q a / c)
    apply inv_ne_zero (hn (a - q a / c))
    change q (a - q a / c) = 0
    rw [sub_right_comm,sub_self,zero_sub,neg_mul,div_mul_cancel₀ _ h] at hh
    linear_combination -hh
  have hlin (z) : f z = deriv f a*z+(f a-deriv f a*a) := by
    have e : q z = q a := sub_eq_zero.mp (by rw [← eq,hc0,mul_zero])
    have e' : dslope f a z = deriv f a := by simpa [q,dslope_same] using e
    have he := sub_smul_dslope f a z
    rw [e', smul_eq_mul] at he
    linear_combination -he
  refine ⟨fun w => ⟨(w-(f a-deriv f a*a))/deriv f a, ?_⟩,_,_,ha,hlin⟩
  rw [hlin,mul_div_cancel₀ _ ha]; ring
abbrev EntireInjectionIsAffine := @exercise_1_6_12

section PolynomialMap
open MvPolynomial
variable {n : ℕ}

def polyEval (P : Fin n → MvPolynomial (Fin n) ℂ) (z : Space n) : Space n :=
  fun i => eval z (P i)

def polyJac (P : Fin n → MvPolynomial (Fin n) ℂ) :=
  (Matrix.of (fun i j => pderiv j (P i))).det

def p045_l31 (n : ℕ) := ∀ P : Fin n → MvPolynomial (Fin n) ℂ,
  (∀ z : Space n, eval z (polyJac P) ≠ 0) →
  ∃ Q, LeftInverse (polyEval Q) (polyEval P) ∧ RightInverse (polyEval Q) (polyEval P)
abbrev JacobianConjecture := p045_l31

private lemma polynomial_holo (p : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : Space n => eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa [Pi.add_def] using! hp.add hq
  | mul_X p i hp => simpa [Pi.mul_def] using! hp.mul (show Differentiable ℂ (fun z : Space n => z i) by fun_prop)

private lemma eval_axis (p : MvPolynomial (Fin n) ℂ) (z : Space n) (i : Fin n) :
    HasDerivAt (fun t => eval (update z i t) p) (eval z (pderiv i p)) (z i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (hasDerivAt_const (z i) a)
  | add p q hp hq => simpa [Pi.add_def] using! hp.add hq
  | mul_X p j hp =>
    have h : HasDerivAt (fun t => update z i t j)
        (eval z (pderiv i (X j))) (z i) := by
      by_cases e : j = i
      · simpa [e] using hasDerivAt_id' (z i)
      · simpa [update_of_ne e,pderiv_X_of_ne e] using hasDerivAt_const (z i) (z j)
    simpa [pderiv_mul,Pi.mul_def,mul_comm,add_comm] using! hp.mul h

theorem p045_l33 (P : Fin n → MvPolynomial (Fin n) ℂ) :
    definition_1_3_4 univ (polyEval P) ∧
    ∀ z, p031_l21 (polyEval P) z = eval z (polyJac P) := by
  have hd : definition_1_3_4 univ (polyEval P) :=
    fun j => of_joint isOpen_univ (polynomial_holo (P j)).differentiableOn
  refine ⟨hd,fun z => ?_⟩
  rw [p031_l21,polyJac,RingHom.map_det]
  congr 1
  ext j i
  exact ((p015_l36 (hd j) (mem_univ z) i).1).trans (eval_axis (P j) z i).deriv
abbrev EvaluatePolynomialJacobian := @p045_l33

private lemma along_ray (p : MvPolynomial (Fin n) ℂ) (v : Space n) :
    ∃ q : Polynomial ℂ, ∀ t : ℂ, q.eval t = eval (t • v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,by simp⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨w,hw⟩ := hq
    exact ⟨u+w,by simp [hu,hw]⟩
  | mul_X p j hp =>
    obtain ⟨u,hu⟩ := hp
    exact ⟨u*(Polynomial.X*Polynomial.C (v j)),by simp [hu]; intro t; left; ring⟩

theorem exercise_1_6_10 (P : Fin n → MvPolynomial (Fin n) ℂ) (hi : Injective (polyEval P)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z, p031_l21 (polyEval P) z = c := by
  obtain ⟨hf,he⟩ := p045_l33 P
  have h := theorem_1_6_6 isOpen_univ hf hi.injOn
  refine ⟨_,h 0 (mem_univ _),fun z => ?_⟩
  obtain ⟨q,hq⟩ := along_ray (polyJac P) z
  have hd : q.degree = 0 := by
    by_contra hn
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root q hn
    exact h (t • z) (mem_univ _) ((he _).trans ((hq t).symm.trans ht))
  have e : q.eval 1 = q.eval 0 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_of_degree_eq_some hd)]
    simp
  simpa only [he,hq,one_smul,zero_smul] using e
abbrev InjectivePolynomialConstantJacobian := @exercise_1_6_10

def tripleMap : Fin 3 → MvPolynomial (Fin 3) ℂ :=
  let x := X 0
  let y := X 1
  let z := X 2
  let u := 1 + x*y
  let v := y^2*(C 4+C 3*x*y)
  ![u^3*z+u*v, y+C 3*x*(u^2*z+v), C 2*x-C 3*x^2*y-x^3*z]

theorem p045_l48 :
    polyJac tripleMap = C (-2) ∧
    polyEval tripleMap ![0,0,-1/4] = ![-1/4,0,0] ∧
    polyEval tripleMap ![1,-3/2,13/2] = ![-1/4,0,0] ∧
    polyEval tripleMap ![-1,3/2,13/2] = ![-1/4,0,0] := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [polyJac,Matrix.det_fin_three,tripleMap,pderiv_mul,pderiv_pow,pderiv_X,
      Pi.single_apply,pderiv_C,pderiv_one,show (4:ℂ) = 1+1+1+1 by norm_num,
      show (3:ℂ) = 1+1+1 by norm_num,show (2:ℂ) = 1+1 by norm_num]
    ring
  all_goals funext i; fin_cases i <;> norm_num [polyEval,tripleMap,Matrix.cons_val_two]
abbrev TripleCollisionWithConstantJacobian := p045_l48

theorem p045_l38 : ¬ p045_l31 3 := by
  intro h
  obtain ⟨Q,hQ,_⟩ := h tripleMap (fun z => by rw [p045_l48.1]; norm_num)
  have he := hQ.injective (p045_l48.2.1.trans p045_l48.2.2.1.symm)
  have := congrFun he 0
  norm_num at this
abbrev FailureInDimensionThree := p045_l38

private lemma stabilize (P : Fin n → MvPolynomial (Fin n) ℂ)
    (hp : polyJac P = C (-2)) (hi : ¬ Injective (polyEval P)) :
    ∃ Q : Fin (n+1) → MvPolynomial (Fin (n+1)) ℂ, polyJac Q = C (-2) ∧
      ¬ Injective (polyEval Q) := by
  let Q : Fin (n+1) → MvPolynomial (Fin (n+1)) ℂ :=
    Fin.cons (X 0) (fun j => rename Fin.succ (P j))
  refine ⟨Q,?_,?_⟩
  · let A := Matrix.of (fun i j => pderiv j (Q i))
    have e : A.submatrix Fin.succ (0 : Fin (n+1)).succAbove =
        (rename (R := ℂ) (Fin.succ : Fin n → Fin (n+1))).toRingHom.mapMatrix
          (Matrix.of fun i j => pderiv j (P i)) := by
      apply Matrix.ext; intro i j
      simpa [A,Q] using pderiv_rename (Fin.succ_injective n) j (P i)
    change A.det = _
    rw [Matrix.det_succ_row_zero,Finset.sum_eq_single 0]
    · rw [e,← RingHom.map_det]
      have he : (Matrix.of fun i j => pderiv j (P i)).det = C (-2) := hp
      rw [he]; simp [A,Q]
    · intro j _ hj; simp [A,Q,pderiv_X_of_ne (Ne.symm hj)]
    · simp
  · intro h
    apply hi
    intro x y he
    have eq : polyEval Q (Fin.cons 0 x) = polyEval Q (Fin.cons 0 y) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [polyEval,Q]
      · simpa [polyEval,Q,eval_rename,comp_def] using congrFun he j
    exact funext fun j => by simpa using congrFun (h eq) j.succ

theorem p045_l39 (hn : 3 ≤ n) : ¬ p045_l31 n := by
  have h : ∃ P : Fin n → MvPolynomial (Fin n) ℂ, polyJac P = C (-2) ∧
      ¬ Injective (polyEval P) := by
    induction n,hn using Nat.le_induction with
    | base =>
      refine ⟨tripleMap,p045_l48.1,fun h => ?_⟩
      have e := congrFun (h (p045_l48.2.1.trans p045_l48.2.2.1.symm)) 0
      norm_num at e
    | succ n _ ih =>
      obtain ⟨P,hp,hi⟩ := ih
      exact stabilize P hp hi
  obtain ⟨P,hp,hi⟩ := h
  intro hj
  obtain ⟨Q,hQ,_⟩ := hj P (fun z => by rw [hp]; norm_num)
  exact hi hQ.injective
abbrev StabilizedPolynomialCollision := @p045_l39
end PolynomialMap

def p046_l04 {n : ℕ} (U : Set (Space n)) := U ≠ univ ∧ p032_l27 univ U
abbrev FatouBieberbachDomain := @p046_l04

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
