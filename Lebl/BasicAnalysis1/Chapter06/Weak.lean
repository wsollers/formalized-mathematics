import Lebl.BasicAnalysis1.Chapter06.Corners
import Lebl.BasicAnalysis1.Chapter06.Linear
import Lebl.BasicAnalysis1.Chapter04.Signs

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Real Chapter04 Chapter05
open scoped Topology

def radical : Law := fun t => 2*√|t.2|

theorem example_6_3_5 : Continuous radical ∧
    (∀ r : ℝ, 0 < r → ¬ Chapter03.Lip (fun t => radical (0,t)) (Icc 0 r)) ∧
    Solves radical univ univ 0 0 (fun x => x*|x|) ∧ Solves radical univ univ 0 0 (fun _ => 0) ∧
    (fun x : ℝ => x*|x|) ≠ (fun _ => 0) := by
  refine ⟨by unfold radical; fun_prop,fun r p h => ?_,
    ⟨fun _ _ => trivial,by simp,fun x _ => ?_⟩,
    ⟨fun _ _ => trivial,rfl,fun x _ => ?_⟩,fun h => ?_⟩
  · obtain ⟨L,k,w⟩ := Chapter03.p141_l24_corrected h
    let u := min (√r) (1/L)
    have a : 0 < u := by unfold u; positivity
    have b : u^2 ≤ r := (pow_le_pow_left₀ a.le (min_le_left ..) 2).trans_eq (sq_sqrt p.le)
    have t := w (u^2) ⟨sq_nonneg _,b⟩ 0 (left_mem_Icc.mpr p.le)
    simp only [radical,abs_of_nonneg (sq_nonneg u),sqrt_sq a.le,abs_zero,sqrt_zero,mul_zero,
      sub_zero,abs_of_pos (by positivity : (0:ℝ) < 2*u)] at t
    have l := (le_div_iff₀ k).mp (show u ≤ 1/L from min_le_right ..)
    nlinarith [mul_le_mul_of_nonneg_right l a.le]
  · simpa [along,radical,abs_mul,← sq,sqrt_sq (abs_nonneg x)] using
      (signedSquareD x).hasDerivWithinAt (s := univ)
  · simpa [along,radical] using (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt (s := univ)
  · simpa using congrFun h 1
abbrev ContinuousLawWithTwoSolutions := example_6_3_5

open scoped Classical in
def reverseDirichlet (x : ℝ) : ℝ := if Irrational x then 1 else 0

theorem p251_l45 {a b : ℝ} (i : a < b) :
    ∃ u ∈ Ioo a b, ∃ v ∈ Ioo a b, u < v ∧ reverseDirichlet u = 0 ∧
      reverseDirichlet v = 1 ∧ ∀ t, reverseDirichlet t ≠ 1/2 := by
  obtain ⟨q,l,r⟩ := exists_rat_btwn i
  obtain ⟨t,k,j,w⟩ := exists_irrational_btwn r
  have e : ¬Irrational (q:ℝ) := fun h => h ⟨q,rfl⟩
  refine ⟨q,⟨l,r⟩,t,⟨l.trans j,w⟩,j,if_neg e,if_pos k,fun x => ?_⟩
  unfold reverseDirichlet
  split <;> norm_num
abbrev MissingIntermediateSlope := @p251_l45

theorem example_6_3_6 {a b : ℝ} (i : a < b) :
    ¬ContinuousOn reverseDirichlet (Ioo a b) ∧
    ¬∃ f, DerivativesOn f reverseDirichlet (Ioo a b) := by
  obtain ⟨u,hu,v,hv,j,l,r,w⟩ := p251_l45 i
  have s := ordConnected_Ioo.out hu hv
  have h : reverseDirichlet u < 1/2 ∧ 1/2 < reverseDirichlet v := by rw [l,r]; norm_num
  constructor
  · intro c
    obtain ⟨t,_,e⟩ := intermediate_value_Icc j.le (c.mono s) (show (1:ℝ)/2 ∈
      Icc (reverseDirichlet u) (reverseDirichlet v) from ⟨h.1.le,h.2.le⟩)
    exact w t e
  · rintro ⟨f,k⟩
    obtain ⟨t,_,e⟩ := theorem_4_2_11 j (f := f) (F := reverseDirichlet)
      (fun t ht => (k t (s ht)).mono s) (.inl h)
    exact w t e
abbrev NoDerivativeWithDirichletValues := @example_6_3_6

theorem p246_l28_counterexample {a b : ℝ} (i : a < b) (c y : ℝ) :
    ¬∃ f, Solves (fun p => reverseDirichlet p.1) (Icc a b) univ c y f := by
  rintro ⟨f,h⟩
  exact (example_6_3_6 i).2 ⟨f,fun x hx =>
    (h.2.2 x (Ioo_subset_Icc_self hx)).mono Ioo_subset_Icc_self⟩
abbrev TimeOnlyFailure := @p246_l28_counterexample

theorem p246_l30 :
    (∃ F : Law, ¬∃ f, Solves F (Ioo (-1) 1) univ 0 0 f) ∧
    (∃ G : Law, Continuous G ∧ ∃ f g, Solves G univ univ 0 0 f ∧
      Solves G univ univ 0 0 g ∧ f ≠ g) := by
  constructor
  · refine ⟨fun p => reverseDirichlet p.1 + p.2,?_⟩
    rintro ⟨f,h⟩
    have d := primitiveOn ordConnected_Ioo (show (0:ℝ) ∈ Ioo (-1) 1 by norm_num)
      (HasDerivWithinAt.continuousOn h.2.2)
    refine (example_6_3_6 (show (-1:ℝ) < 1 by norm_num)).2
      ⟨fun t => f t - area f 0 t,fun t ht => ?_⟩
    simpa [along] using (h.2.2 t ht).sub (d t ht)
  · let G : Law := fun p => radical p + p.1*p.2*(p.2-p.1*|p.1|)
    obtain ⟨_,_,u,v,w⟩ := example_6_3_5
    refine ⟨G,by unfold G radical; fun_prop,fun t => t*|t|,fun _ => 0,
      ⟨u.1,u.2.1,?_⟩,⟨v.1,v.2.1,?_⟩,w⟩
    · intro t ht; simpa [along,G] using u.2.2 t ht
    · intro t ht; simpa [along,G] using v.2.2 t ht
abbrev MissingAndMultipleSolutions := p246_l30

def p252_l03 (F : Law) (I J : Set ℝ) (c y : ℝ) (f : ℝ → ℝ) :=
  c ∈ I ∧ MapsTo f I J ∧ ∀ x ∈ I, RI (along F f) (min c x) (max c x) ∧
    f x = advance F c y f x
abbrev IntegralSolution := p252_l03

def p252_l09 (t : ℝ) : ℝ := if t < 0 then 0 else 1
abbrev Heaviside := p252_l09

theorem remark_6_3_7 :
    (∀ x, RI Heaviside (min 0 x) (max 0 x)) ∧
    (∀ x, area Heaviside 0 x = max 0 x) ∧
    ¬ DifferentiableAt ℝ (fun x : ℝ => max 0 x) 0 := by
  have p (x : ℝ) (i : 0 ≤ x) : Has Heaviside 0 x x := by
    simpa using (Chapter05.flat i 1 (f := Heaviside) fun _ j => if_neg (not_lt.mpr j.1.le))
  have n (x : ℝ) (i : x ≤ 0) : Has Heaviside x 0 0 := by
    simpa using (Chapter05.flat i 0 (f := Heaviside) fun _ j => if_pos j.2)
  refine ⟨fun x => ?_,fun x => ?_,fun h => ?_⟩
  · rcases le_total 0 x with i|i
    · simpa [min_eq_left i,max_eq_right i] using (p x i).1
    · simpa [min_eq_right i,max_eq_left i] using (n x i).1
  · rcases le_total 0 x with i|i
    · rw [max_eq_right i,(p x i).2]
    · rw [max_eq_left i,(p188_l49 Heaviside 0 x).1,(n x i).2,neg_zero]
  · apply not_differentiableAt_abs_zero
    have e : (abs : ℝ → ℝ) = fun x => 2*max 0 x-x := by
      ext x
      rcases le_total 0 x with i|i
      · rw [abs_of_nonneg i,max_eq_right i]; ring
      · rw [abs_of_nonpos i,max_eq_left i]; ring
    rw [e]
    exact (h.const_mul 2).sub differentiableAt_id
abbrev HeavisideWeakSolution := remark_6_3_7

theorem p252_l11 : IntegralSolution (fun p => Heaviside p.1) univ univ 0 0 (fun x => max 0 x) ∧
    ¬ Solves (fun p => Heaviside p.1) univ univ 0 0 (fun x => max 0 x) := by
  obtain ⟨i,k,h⟩ := remark_6_3_7
  refine ⟨⟨trivial,fun _ _ => trivial,fun x _ => ⟨i x,?_⟩⟩,fun w =>
    h ((w.2.2 0 trivial).hasDerivAt univ_mem).differentiableAt⟩
  change max 0 x = 0 + area Heaviside 0 x
  rw [zero_add,k]
abbrev StrictlyWeakerIntegralEquation := p252_l11

end Lebl.BasicAnalysis1.Chapter06
