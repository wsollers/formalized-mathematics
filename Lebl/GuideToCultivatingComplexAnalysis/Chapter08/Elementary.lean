import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Tails
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Modulus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Complex Filter Set Metric Chapter02 Chapter05
open scoped Topology

def correction (m : ℕ) (z : ℂ) := ∑ j ∈ Finset.range m, z^(j+1) / (j+1 : ℂ)
def definition_8_2_1 (m : ℕ) (z : ℂ) := (1-z) * exp (correction m z)
abbrev Elementary := definition_8_2_1

@[simp] lemma elementaryZero (z : ℂ) : Elementary 0 z = 1-z := by
  simp [Elementary,definition_8_2_1,correction]

lemma elementaryDiff (m : ℕ) : Differentiable ℂ (Elementary m) := by
  unfold Elementary definition_8_2_1 correction
  fun_prop

lemma elementaryZeroIff (m : ℕ) (z : ℂ) : Elementary m z = 0 ↔ z = 1 := by
  simp [Elementary,definition_8_2_1,exp_ne_zero,sub_eq_zero,eq_comm (a := z)]

theorem p200_l12 (m : ℕ) {a : ℂ} (v : a ≠ 0) :
    SimpleZero (fun z => Elementary m (z/a)) a ∧
      ∀ z, Elementary m (z/a) = 0 ↔ z = a := by
  have d : Differentiable ℂ (fun z => Elementary m (z/a)) :=
    (elementaryDiff m).comp (differentiable_id.div_const a)
  refine ⟨⟨one_pos,d.analyticAt _,(d.analyticAt _).analyticOrderAt_eq_natCast.mpr ?_⟩,
    fun z => by rw [elementaryZeroIff,div_eq_one_iff_eq v]⟩
  refine ⟨fun z => -(exp (correction m (z/a)) / a),by unfold correction; fun_prop,
    neg_ne_zero.mpr (div_ne_zero (exp_ne_zero _) v),Eventually.of_forall fun z => ?_⟩
  simp only [Elementary,definition_8_2_1,smul_eq_mul,pow_one]
  field_simp; ring
abbrev SimpleElementaryZero := @p200_l12

def onRay (z : ℂ) := ∃ r : ℝ, 0 ≤ r ∧ z = r

abbrev p200_l26 := @Chapter03.corollary_3_3_7
abbrev BoundaryMaximumPrinciple := @p200_l26

lemma raySum {s : Finset ℕ} {u : ℕ → ℂ} (h : ∀ i ∈ s, onRay (u i)) :
    onRay (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,p,v⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨b,q,w⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨a+b,add_nonneg p q,by rw [Finset.sum_insert hi,v,w,ofReal_add]⟩

theorem lemma_8_2_2 {f : ℂ → ℂ} {U : Set ℂ} (o : IsOpen U)
    (b : closedBall 0 1 ⊆ U) (d : Holomorphic f U)
    (h : ∀ n, onRay (iteratedDeriv n f 0)) :
    onRay (f 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ (f 1).re := by
  obtain ⟨δ,p,t⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open o b
  have a : ball 0 (1+δ) ⊆ U := by
    apply Subset.trans _ t
    rw [cthickening_closedBall p.le zero_le_one,add_comm]
    exact ball_subset_closedBall
  choose r v e using h
  let c := fun n => (n.factorial : ℝ)⁻¹ * r n
  have pos (n) : 0 ≤ c n := mul_nonneg (by positivity) (v n)
  have T z (hz : z ∈ closedBall (0:ℂ) 1) :
      Tendsto (fun N => ∑ n ∈ Finset.range N, (c n : ℂ)*z^n) atTop (𝓝 (f z)) := by
    have m : z ∈ ball (0:ℂ) (1+δ) :=
      closedBall_subset_ball (lt_add_of_pos_right _ p) hz
    simpa [c,e,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using
      (Complex.hasSum_taylorSeries_on_ball (((p027_l15 o).mp d).mono a) m).tendsto_sum_nat
  have L : Tendsto (fun N => ∑ n ∈ Finset.range N, c n) atTop (𝓝 (f 1).re) := by
    simpa [Function.comp_def,Complex.re_sum] using (continuous_re.tendsto _).comp (T 1 (by simp [mem_closedBall]))
  have E : f 1 = ((f 1).re : ℂ) := by
    apply tendsto_nhds_unique (T 1 (by simp [mem_closedBall]))
    simpa using L.ofReal
  refine ⟨⟨_,ge_of_tendsto L (Eventually.of_forall fun N =>
    Finset.sum_nonneg fun i _ => pos i),E⟩,fun z hz => ?_⟩
  have w : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
  apply le_of_tendsto_of_tendsto (T z hz).norm L
  refine Eventually.of_forall fun N => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,Complex.norm_of_nonneg (pos i),norm_pow]
  exact mul_le_of_le_one_right (pos i) (pow_le_one₀ (norm_nonneg _) w)
abbrev PositiveTaylorMaximum := @lemma_8_2_2

def geom (m : ℕ) (z : ℂ) := ∑ j ∈ Finset.range m, z^j
def weight (m : ℕ) (z : ℂ) := exp (correction m z)
def defect (m : ℕ) (z : ℂ) := 1 - Elementary m z

lemma diffCorrection (m : ℕ) (z : ℂ) : HasDerivAt (correction m) (geom m z) z := by
  apply HasDerivAt.fun_sum
  intro j _
  convert! ((hasDerivAt_pow (j+1) z).div_const (j+1 : ℂ)) using 1
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  have : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  field_simp

theorem p200_l70 (m : ℕ) :
    deriv (weight m) = (fun z => weight m z * geom m z) ∧
    deriv (defect m) = (fun z => z^m * weight m z) := by
  refine ⟨funext fun z => (diffCorrection m z).cexp.deriv,funext fun z => ?_⟩
  have t := ((((hasDerivAt_id' z).const_sub 1).mul (diffCorrection m z).cexp).const_sub 1).deriv
  change deriv (defect m) z = _ at t
  rw [t]
  unfold weight geom
  linear_combination -(exp (correction m z)) * geom_sum_mul_neg z m
abbrev ElementaryDerivative := p200_l70

lemma defectDiff (m) : Differentiable ℂ (defect m) :=
  (differentiable_const _).sub (elementaryDiff m)

theorem p200_l92 (m : ℕ) : ZeroOfOrder (defect m) 0 (m+1) ∧
    ∃ g, Holomorphic g univ ∧ g 0 ≠ 0 ∧ ∀ z, defect m z = z^(m+1)*g z := by
  have u := (defectDiff m).analyticAt 0
  have v : defect m 0 = 0 := by simp [defect,Elementary,definition_8_2_1,correction]
  have t : analyticOrderAt (deriv (defect m)) 0 = m := by
    apply u.deriv.analyticOrderAt_eq_natCast.mpr
    refine ⟨weight m,by unfold weight correction; fun_prop,exp_ne_zero _,?_⟩
    simp [(p200_l70 m).2,smul_eq_mul]
  have a : analyticOrderAt (defect m) 0 = ↑(m+1) := by
    simpa [v,t] using u.analyticOrderAt_deriv_add_one.symm
  obtain ⟨g,d,q,e⟩ := (factorIff isOpen_univ (fun z _ => defectDiff m z) (mem_univ 0)).mp a
  exact ⟨⟨Nat.succ_pos _,u,a⟩,g,d,q,fun z => by simpa using e z (mem_univ _)⟩
abbrev ExactDefectOrder := p200_l92

lemma rayPowerProduct {g : ℂ → ℂ} (d : AnalyticAt ℂ g 0) (k j : ℕ) :
    iteratedDeriv (k+j) (fun z => z^k*g z) 0 =
      (((k+j).choose k : ℂ) * k.factorial) * iteratedDeriv j g 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) d.contDiffAt,Finset.sum_eq_single k]
  · simp [iteratedDeriv_fun_pow_zero,Nat.descFactorial_self]
  · intro i _ hi; simp [iteratedDeriv_fun_pow_zero,hi] <;> left <;> right <;> omega
  · simp

lemma weightPositive (m n : ℕ) : onRay (iteratedDeriv n (weight m) 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨1,zero_le_one,by simp [weight,correction]⟩
    | succ n =>
      rw [iteratedDeriv_succ',(p200_l70 m).1,iteratedDeriv_fun_mul
        (by unfold weight correction; fun_prop) (by unfold geom; fun_prop)]
      apply raySum
      intro i hi
      obtain ⟨a,p,e⟩ := ih i (Finset.mem_range.mp hi)
      have b : onRay (iteratedDeriv (n-i) (geom m) 0) := by
        unfold geom
        rw [iteratedDeriv_fun_sum (by intros; fun_prop)]
        apply raySum
        intro j hj
        rw [iteratedDeriv_fun_pow_zero]
        split
        · exact ⟨_,Nat.cast_nonneg j.factorial,by push_cast; rfl⟩
        exact ⟨0,le_rfl,by simp⟩
      obtain ⟨b,q,v⟩ := b
      exact ⟨(n.choose i : ℝ)*a*b,by positivity,by rw [e,v]; push_cast; rfl⟩

theorem p200_l97 (m : ℕ) : ∃ g, Holomorphic g univ ∧ (∀ z, defect m z = z^(m+1)*g z) ∧
    (∀ n, onRay (iteratedDeriv n g 0)) ∧ g 1 = 1 := by
  obtain ⟨g,d,_,e⟩ := (p200_l92 m).2
  refine ⟨g,d,e,fun n => ?_,by simpa [defect,Elementary,definition_8_2_1] using (e 1).symm⟩
  have u : iteratedDeriv (m+1+n) (defect m) 0 =
      iteratedDeriv (m+n) (fun z => z^m * weight m z) 0 := by
    rw [show m+1+n = m+n+1 by omega,iteratedDeriv_succ',(p200_l70 m).2]
  rw [funext e,rayPowerProduct (analytic isOpen_univ d 0 trivial),
    rayPowerProduct (g := weight m) (by unfold weight correction; fun_prop)] at u
  obtain ⟨a,p,b⟩ := weightPositive m n
  rw [b] at u
  have v := Nat.choose_pos (show m+1 ≤ m+1+n by omega)
  refine ⟨((m+n).choose m : ℝ)*m.factorial*a /
    (((m+1+n).choose (m+1) : ℝ)*(m+1).factorial),by positivity,?_⟩
  push_cast
  exact (eq_div_iff (by exact mul_ne_zero (by exact_mod_cast v.ne') (by exact_mod_cast (Nat.factorial_pos (m+1)).ne'))).mpr (by rw [mul_comm]; exact u)
abbrev DefectQuotientCoefficients := p200_l97

theorem lemma_8_2_3 (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖1 - Elementary m z‖ ≤ ‖z‖^(m+1) := by
  obtain ⟨g,d,e,v,t⟩ := p200_l97 m
  have q := (lemma_8_2_2 isOpen_univ (subset_univ _) d v).2 z
    (by simpa [mem_closedBall] using hz)
  rw [t,one_re] at q
  change ‖defect m z‖ ≤ _
  rw [e z,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) q
abbrev ElementaryDiscEstimate := @lemma_8_2_3

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
