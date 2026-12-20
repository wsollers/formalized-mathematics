import Trench.IntroductionToRealAnalysis.Chapter05.Taylor
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Real
open scoped Topology
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial IteratedPartial)
variable {n : ℕ} {U : Set (E n)} {f : E n → ℝ}

theorem ridge {A : E n →L[ℝ] ℝ} {F : ℕ → ℝ → ℝ} (o : IsOpen U)
    (d : ∀ j, ∀ x ∈ U, HasDerivAt (F j) (F (j+1) (A x)) (A x))
    (k j : ℕ) (c : ℝ) (h : ∀ x ∈ U, f x = c*F j (A x)) (x : E n) (hx : x ∈ U) :
    through k f x ∧ ∀ v, definition_5_4_7 k f x v = c*F (j+k) (A x)*(A v)^k := by
  induction k generalizing f j c with
  | zero =>
    refine ⟨?_,fun v => by simp [definition_5_4_7,h _ hx]⟩
    exact (((d j x hx).differentiableAt.comp x A.differentiableAt).const_mul c).congr_of_eventuallyEq
      ((eventually_mem_set.mpr (o.mem_nhds hx)).mono h)
  | succ k ih =>
    have b (i : Fin n) (z) (hz : z ∈ U) :
        slice f i z = (c*A (axis i))*F (j+1) (A z) := by
      have w := ((d j z hz).comp_hasFDerivAt z A.hasFDerivAt).hasLineDerivAt (axis i)
      have q : HasLineDerivAt ℝ (fun y => c*F j (A y)) ((c*A (axis i))*F (j+1) (A z)) z
          (axis i) := by
        unfold HasLineDerivAt at *
        convert! w.const_mul c using 1 <;> simp <;> ring
      exact (q.congr_of_eventuallyEq ((eventually_mem_set.mpr (o.mem_nhds hz)).mono h)).lineDeriv
    have a (i) := ih _ _ (b i)
    refine ⟨⟨(((d j x hx).differentiableAt.comp x A.differentiableAt).const_mul c).congr_of_eventuallyEq
      ((eventually_mem_set.mpr (o.mem_nhds hx)).mono h),fun i => (a i).1⟩,fun v => ?_⟩
    have r : A v = ∑ i, A (axis i)*v i := by
      simpa [A.hasFDerivAt.fderiv,show ∀ i, part A x i = A (axis i) from fun i =>
        (A.hasFDerivAt.hasLineDerivAt (x := x) (axis i)).lineDeriv] using expand
          (show DifferentiableAt ℝ A x from A.differentiableAt) v
    rw [definition_5_4_7,pow_succ,← mul_assoc,r,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [(a i).2,show j+1+k = j+(k+1) by omega,r]; ring

def recipTower (j : ℕ) (t : ℝ) := (-1:ℝ)^j*j.factorial/(1+t)^(j+1)

theorem recipD (j : ℕ) (t : ℝ) (e : 1+t ≠ 0) :
    HasDerivAt (recipTower j) (recipTower (j+1) t) t := by
  have q := (hasDerivAt_const t ((-1:ℝ)^j*j.factorial)).div
    (((hasDerivAt_id' t).const_add 1).pow (j+1)) (pow_ne_zero _ e)
  convert! q using 1
  simp only [recipTower,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.add_sub_cancel,pow_succ,Pi.pow_def,Pi.mul_def]
  field_simp; ring

theorem example_5_4_6 (a b : ℝ) (x : E 2) (e : 1+a*x 0+b*x 1 ≠ 0) (k : ℕ) :
    let f := fun z : E 2 => 1/(1+a*z 0+b*z 1)
    through k f x ∧ ∀ v, definition_5_4_7 k f x v =
      (-1:ℝ)^k*k.factorial/(1+a*x 0+b*x 1)^(k+1)*(a*v 0+b*v 1)^k := by
  intro f
  let A := p335_l10 ![a,b]
  have s (z) : A z = a*z 0+b*z 1 := by simp [A,Fin.sum_univ_succ]
  let U := {z | 1+A z ≠ 0}
  have o : IsOpen U := isOpen_ne_fun (by fun_prop) continuous_const
  have l := ridge (f := f) (F := recipTower) (A := A) o
    (fun j z hz => recipD j _ hz) k 0 1 (fun z _ => by simp [f,recipTower,s,add_assoc])
    x (by simpa [U,s,add_assoc] using e)
  simpa [recipTower,s,add_assoc] using l

def waveExp (a : Fin n → ℝ) (x : E n) := exp (-p335_l10 a x)

theorem example_5_4_7 (a : Fin n → ℝ) (x : E n) (k : ℕ) :
    through k (waveExp a) x ∧ ∀ v, definition_5_4_7 k (waveExp a) x v =
      waveExp a x * (-p335_l10 a v)^k := by
  simpa [waveExp] using ridge (f := waveExp a) (A := -p335_l10 a)
    (F := fun _ => exp) isOpen_univ (fun _ _ _ => hasDerivAt_exp _) k 0 1
    (fun z _ => by simp [waveExp]) x (mem_univ _)

theorem example_5_4_8 (a b : ℝ) (x : E 2) (e : 0 < 1+a*x 0+b*x 1) (k : ℕ) :
    let s := a*x 0+b*x 1
    ∃ t ∈ Ioo (0:ℝ) 1, 1/(1+s) = (∑ j ∈ Finset.range (k+1), (-s)^j) +
      (-s)^(k+1)/(1+t*s)^(k+2) := by
  intro s
  have p (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : 1+t*s ≠ 0 := by
    have w : 0 < 1+s := by unfold s; linarith
    exact ne_of_gt (by nlinarith [h.1,h.2,mul_nonneg h.1 w.le])
  let F := fun j t => recipTower j (t*s)*s^j
  have d (j) (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (F j) (F (j+1) t) t := by
    convert! ((recipD j _ (p t ht)).comp t ((hasDerivAt_id' t).mul_const s)).mul_const
      (s^j) using 1 <;> simp [F,Function.comp_def,pow_succ] <;> ring
  obtain ⟨t,ht,h⟩ := endpointJet (k := k) (F := F) (fun j _ => d j)
  have r (j : ℕ) (u : ℝ) : F j u/(j.factorial:ℝ) = (-s)^j/(1+u*s)^(j+1) := by
    have jp : (j.factorial:ℝ) ≠ 0 := by positivity
    unfold F recipTower
    rw [show -s = (-1)*s by ring,mul_pow]
    rw [div_mul_eq_mul_div,div_right_comm,mul_right_comm,mul_div_cancel_right₀ _ jp]
  refine ⟨t,ht,?_⟩
  simp_rw [r] at h; simpa [F,recipTower] using h

theorem example_5_4_9 (a : Fin n → ℝ) (x : E n) (k : ℕ) :
    let s := -p335_l10 a x
    ∃ t ∈ Ioo (0:ℝ) 1, waveExp a x = (∑ j ∈ Finset.range (k+1), s^j/(j.factorial:ℝ)) +
      exp (t*s)*s^(k+1)/((k+1).factorial:ℝ) := by
  intro s
  obtain ⟨t,ht,h⟩ := theorem_5_4_8_corrected (f := waveExp a) (x := 0) (y := x)
    (k := k) (fun t _ => (example_5_4_7 a _ _).1)
  refine ⟨t,ht,?_⟩
  rw [p361_l57] at h
  simp_rw [show ∀ j z v, definition_5_4_7 j (waveExp a) z v =
    waveExp a z*(-p335_l10 a v)^j from fun j z => (example_5_4_7 a z j).2] at h
  simpa [s,waveExp,path,map_smul,smul_eq_mul] using h

theorem expSum (s : ℝ) : HasSum (fun j : ℕ => s^j/(j.factorial:ℝ)) (exp s) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

theorem exercise_5_4_24 (a : Fin n → ℝ) (x : E n) (k : ℕ) :
    (∀ i, HasSum (fun j : ℕ => (-a i*x i)^j/(j.factorial:ℝ)) (exp (-a i*x i))) ∧
    waveExp a x = ∏ i, exp (-a i*x i) ∧
    (∑ r ∈ Finset.univ.piAntidiag k, ∏ i, (-a i*x i)^(r i)/((r i).factorial:ℝ)) =
      definition_5_4_7 k (waveExp a) 0 x/(k.factorial:ℝ) := by
  refine ⟨fun i => expSum _,by simp [waveExp,← Real.exp_sum,Finset.sum_neg_distrib],?_⟩
  rw [(example_5_4_7 a 0 k).2,show waveExp a 0 = 1 by simp [waveExp],one_mul,
    show -p335_l10 a x = ∑ i, -a i*x i by simp [Finset.sum_neg_distrib],
    Finset.sum_pow_eq_sum_piAntidiag,Finset.sum_div]
  apply Finset.sum_congr rfl; intro r hr
  have u := Nat.multinomial_spec Finset.univ r
  rw [(Finset.mem_piAntidiag.mp hr).1] at u
  have v : (∏ i, ((r i).factorial : ℝ)) * Nat.multinomial Finset.univ r =
      (k.factorial:ℝ) := by exact_mod_cast u
  have p : (∏ i, ((r i).factorial : ℝ)) ≠ 0 := by positivity
  rw [Finset.prod_div_distrib,div_eq_div_iff p (by positivity),← v]; ring

theorem p369_l56 (a : Fin n → ℝ) (x v : E n) (k : ℕ) :
    waveExp a (x+v) = waveExp a x * ∏ i, exp (-a i*v i) ∧
    waveExp a x * (∑ r ∈ Finset.univ.piAntidiag k, ∏ i,
      (-a i*v i)^(r i)/((r i).factorial:ℝ)) =
        definition_5_4_7 k (waveExp a) x v/(k.factorial:ℝ) := by
  obtain ⟨_,p,b⟩ := exercise_5_4_24 a v k
  rw [← p,b,(example_5_4_7 a 0 k).2,(example_5_4_7 a x k).2]
  constructor
  · simp [waveExp,map_add,neg_add,Real.exp_add,mul_add,Finset.sum_add_distrib,mul_comm]
  · rw [show waveExp a 0 = 1 by simp [waveExp],one_mul,mul_div_assoc]

theorem exercise_5_4_25 (x : E 2) (k : ℕ) :
    let f := fun z : E 2 => exp (z 0+z 1)
    HasSum (fun j : ℕ => (x 0+x 1)^j/(j.factorial:ℝ)) (f x) ∧
    (∀ l, IteratedPartial f l 0 = 1) ∧
    definition_5_4_7 k f 0 x = ∑ j ∈ Finset.range (k+1),
      (k.choose j:ℝ)*IteratedPartial f (List.replicate j 0 ++ List.replicate (k-j) 1) 0 *
      x 0^j*x 1^(k-j) := by
  intro f
  have a (i : Fin 2) : (fun z => part f z i) = f := by
    funext z
    apply HasLineDerivAt.lineDeriv
    unfold HasLineDerivAt
    convert! ((ray z (axis i) 0).add (ray z (axis i) 1)).exp using 1
    fin_cases i <;> simp [f,axis,EuclideanSpace.single_apply]
  have r (l) : IteratedPartial f l = f := by
    induction l with
    | nil => rfl
    | cons i l ih => simpa only [IteratedPartial,Lebl.BasicAnalysis2.Chapter08.p060_l27,a] using ih
  have b : definition_5_4_7 k f 0 x = (x 0+x 1)^k := by
    induction k with
    | zero => simp [definition_5_4_7,f]
    | succ k ih => simp only [definition_5_4_7,show ∀ i, slice f i = f from a,ih,Fin.sum_univ_succ]; simp; ring
  refine ⟨expSum _,fun l => by rw [r]; simp [f],?_⟩
  rw [b,add_pow]; apply Finset.sum_congr rfl; intro i _
  rw [r]; simp [f]; ring

abbrev ReciprocalAffineDifferentials := @example_5_4_6 -- 359:40-65
abbrev NegativeLinearExponentialDifferentials := @example_5_4_7 -- 359:66-360:30
abbrev ReciprocalRemainderInsideThePositiveHalfPlane := @example_5_4_8 -- 361:8-22
abbrev ExponentialRemainderAtARealFraction := @example_5_4_9 -- 361:23-56
abbrev FormalProductByTotalDegree := @exercise_5_4_24 -- 369:55-67
abbrev TranslateFormalProductToAnyCenter := @p369_l56 -- 369:55-67
abbrev BinaryExponentialByTheBinomialTheorem := @exercise_5_4_25 -- 370:3-25

end Trench.IntroductionToRealAnalysis.Chapter05
