import Trench.IntroductionToRealAnalysis.Chapter04.Sparse
import Mathlib.Algebra.Polynomial.Degree.Operations

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open scoped Topology Polynomial

def representsUnit (u : ℕ → ℝ) (f : ℝ → ℝ) :=
  ∀ x : ℝ, |x| < 1 → OrderedSum (Power u x) (f x)
def stepCoeff (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => u k

namespace representsUnit
variable {u v : ℕ → ℝ} {f g : ℝ → ℝ}

lemma inner (h : representsUnit u f) : inside u 1 := by
  intro x hx
  obtain ⟨r,p,q⟩ := exists_between hx
  have z : |r| = r := abs_of_pos ((abs_nonneg _).trans_lt p)
  exact innerOfConv (z := r) ⟨_,h r (by rwa [z])⟩ x (by rwa [z])

lemma eq (h : representsUnit u f) {x : ℝ} (p : |x| < 1) :
    value u 0 =ᶠ[𝓝 x] f := by
  filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp p)] with y hy
  have t := (p240_l142 h.inner (show |y-0| < 1 by simpa using abs_lt.mpr hy)).2
  rw [sub_zero] at t
  exact theorem_4_3_2 t (h y (abs_lt.mpr hy))

lemma linear (h : representsUnit u f) (k : representsUnit v g) (a b : ℝ) :
    representsUnit (fun n => a*u n+b*v n) (fun x => a*f x+b*g x) := by
  intro x hx
  have t := theorem_4_5_10 h.inner k.inner (show |x-0| < 1 by simpa using hx) a b
  rw [sub_zero,(h.eq hx).eq_of_nhds,(k.eq hx).eq_of_nhds] at t
  exact t

lemma shift (h : representsUnit u f) :
    representsUnit (stepCoeff u) (fun x => x*f x) := by
  intro x hx
  have e : Tail (Power (stepCoeff u) x) 1 = fun n => x*Power u x n := by
    ext n; simp [Tail,definition_2_1_14,Power,p106_l65,stepCoeff,pow_succ]; ring
  have s := scaleOrdered x (h x hx)
  rw [← e] at s
  simpa [prefixSum,Power,p106_l65,stepCoeff] using (p089_l24 1).mp s

lemma diff (h : representsUnit u f) : representsUnit (dc u) (deriv f) := by
  intro x hx
  obtain ⟨d,t⟩ := theorem_4_5_4 h.inner (show |x-0| < 1 by simpa using hx)
  rw [sub_zero] at t
  rwa [← (h.eq hx).deriv_eq,d.deriv]

end representsUnit

def generator (t x : ℝ) := (1-2*t*x+x^2)^(-(1/2:ℝ))

lemma generatorODE {t : ℝ} (p : |t| < 1) (x : ℝ) :
    (1-2*t*x+x^2)*deriv (generator t) x = (t-x)*generator t x := by
  have z : 0 < 1-2*t*x+x^2 := by
    obtain ⟨i,j⟩ := abs_lt.mp p; nlinarith [sq_nonneg (x-t)]
  have k := (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).const_mul (2*t))).add
    ((hasDerivAt_id' x).pow 2)).rpow_const (p := -(1/2:ℝ)) (.inl z.ne')
  unfold generator
  erw [k.deriv,rpow_sub_one z.ne']
  field_simp; ring

-- @288:69-289:8 LegendreRecurrenceViaDifferentiation
theorem exercise_4_5_26_a {t : ℝ} {u : ℕ → ℝ} (p : |t| < 1)
    (e : representsUnit u (generator t)) :
    u 0 = 1 ∧ u 1 = t ∧ ∀ n : ℕ, 1 ≤ n →
      u (n+1) = (2*(n:ℝ)+1)/(n+1)*t*u n - n/(n+1:ℝ)*u (n-1) := by
  have h : u 0 = 1 := by
    have s := (e.eq (x := 0) (by norm_num)).eq_of_nhds
    simpa [centerValue,generator] using s
  have l := (e.diff.linear e.diff.shift 1 (-2*t)).linear e.diff.shift.shift 1 1
  have r := e.linear e.shift t (-1)
  have k := corollary_4_5_7 (a := 0) l.inner r.inner one_pos (by
    filter_upwards [l.eq (x := 0) (by norm_num),r.eq (x := 0) (by norm_num)] with x a b
    rw [a,b]; linear_combination generatorODE p x)
  have j : u 1 = t := by simpa [stepCoeff,dc,idx,h] using congrFun k 0
  refine ⟨h,j,?_⟩
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have s := congrFun k (m+1)
  cases m with
  | zero =>
    norm_num [stepCoeff,dc,idx] at s ⊢
    linarith
  | succ m =>
    simp [stepCoeff,dc,idx] at s ⊢
    field_simp
    linarith

-- @289:9-12 LegendrePolynomialOfExactDegree
theorem exercise_4_5_26_b {u : ℝ → ℕ → ℝ}
    (e : ∀ t : ℝ, |t| < 1 → representsUnit (u t) (generator t)) (n : ℕ) :
    ∃ P : ℝ[X], P.natDegree = n ∧ ∀ t : ℝ, |t| < 1 → P.eval t = u t n := by
  open Polynomial in
    induction n using Nat.twoStepInduction with
    | zero => exact ⟨1,by simp,fun t p => by simp [(exercise_4_5_26_a p (e t p)).1]⟩
    | one => exact ⟨X,by simp,fun t p => by simp [(exercise_4_5_26_a p (e t p)).2.1]⟩
    | more n a b =>
      obtain ⟨P,hP,v⟩ := a
      obtain ⟨Q,hQ,w⟩ := b
      let s := (2*((n:ℝ)+1)+1)/(n+1+1)
      let r := ((n:ℝ)+1)/(n+1+1)
      have z : Q ≠ 0 := fun h => by simp [h] at hQ
      have i : (C s*(X*Q)).natDegree = n+2 := by
        rw [natDegree_C_mul (by unfold s; positivity),natDegree_mul X_ne_zero z,natDegree_X,hQ]; omega
      have j : (C r*P).natDegree = n := by rw [natDegree_C_mul (by unfold r; positivity),hP]
      refine ⟨C s*(X*Q)-C r*P,?_,fun t p => ?_⟩
      · rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [i,j]; omega),i]
      rw [(exercise_4_5_26_a p (e t p)).2.2 (n+1) (by omega)]
      simp [v t p,w t p,r,s]; ring

abbrev LegendreRecurrenceViaDifferentiation := @exercise_4_5_26_a -- 288:69-289:8
abbrev LegendrePolynomialOfExactDegree := @exercise_4_5_26_b -- 289:9-12

end Trench.IntroductionToRealAnalysis.Chapter04
