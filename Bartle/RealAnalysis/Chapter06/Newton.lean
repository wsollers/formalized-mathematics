import Bartle.RealAnalysis.Chapter06.Convexity
import Bartle.RealAnalysis.Chapter05.Intermediate

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Filter Topology Real Chapter05
variable {f D E : ℝ → ℝ} {I : Set ℝ} {a b r m M K x y δ : ℝ}

def p201_l18 (f D : ℝ → ℝ) (x : ℝ) := x-f x/D x

theorem figure_6_4_2 (h : D x ≠ 0) : f x+D x*(y-x) = 0 ↔ y = p201_l18 f D x := by
  unfold p201_l18
  field_simp
  constructor <;> intro <;> linarith

abbrev runNewton (f D : ℝ → ℝ) (x : ℝ) (n : ℕ) := (p201_l18 f D)^[n] x

theorem stepError (i : OrdConnected I) (u : x ∈ I) (v : r ∈ I) (h : f r = 0)
    (A : Relative f D I) (B : Relative D E I) (q : D x ≠ 0) (z : x ≠ r) :
    ∃ c ∈ uIoo x r, p201_l18 f D x-r = E c/(2*D x)*(x-r)^2 := by
  have S := segmentSubset i u v
  have H : SmoothSegment (jet₂ f D E) 1 (min x r) (max x r) := by
    constructor
    · intro k p t ht
      interval_cases k
      · exact ((A t (S ht)).mono S).continuousWithinAt
      exact ((B t (S ht)).mono S).continuousWithinAt
    intro k p t ht
    have w := S (Ioo_subset_Icc_self ht)
    have W := mem_of_superset (Icc_mem_nhds ht.1 ht.2) S
    interval_cases k
    · exact (A _ w).hasDerivAt W
    exact (B _ w).hasDerivAt W
  obtain ⟨c,p,e⟩ := lagrange z H
  norm_num [p196_l30,p196_l21,Finset.sum_range_succ,jet₂,Nat.factorial,h] at e
  refine ⟨c,p,?_⟩
  unfold p201_l18; field_simp; linarith

theorem p202_l38 (i : OrdConnected I) (A : Relative f D I) (B : Relative D E I)
    (u : x ∈ I) (v : r ∈ I) (h : f r = 0) (p : 0 < m)
    (L : m ≤ |D x|) (U : ∀ t ∈ I, |E t| ≤ M) :
    |p201_l18 f D x-r| ≤ M/(2*m)*|x-r|^2 := by
  by_cases z : x = r
  · simp [z,p201_l18,h]
  obtain ⟨c,hc,e⟩ := stepError i u v h A B (abs_pos.mp (p.trans_le L)) z
  have t := U c (segmentSubset i u v (uIoo_subset_uIcc_self hc))
  rw [e,abs_mul,abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (div_le_div₀ ((abs_nonneg _).trans t) t
    (by positivity) (by linarith)) (sq_nonneg _)

theorem contractOrbit {g : ℝ → ℝ} (p : 0 ≤ K) (q : K < 1)
    (init : x ∈ I) (step : ∀ y ∈ I, g y ∈ I ∧ |g y-r| ≤ K*|y-r|) :
    (∀ n : ℕ, g^[n] x ∈ I ∧ |g^[n] x-r| ≤ K^n*|x-r|) ∧
    Tendsto (fun n => g^[n] x) atTop (𝓝 r) := by
  have A (n : ℕ) : g^[n] x ∈ I ∧ |g^[n] x-r| ≤ K^n*|x-r| := by
    induction n with
    | zero => simpa using init
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact ⟨(step _ ih.1).1,(step _ ih.1).2.trans (mul_le_mul_of_nonneg_left ih.2 p)⟩
  refine ⟨A,Metric.tendsto_nhds.mpr (fun ε e => ?_)⟩
  have T := (tendsto_pow_atTop_nhds_zero_of_lt_one p q).mul_const |x-r|
  rw [zero_mul] at T
  exact (T.eventually (gt_mem_nhds e)).mono fun n hn => by
    rw [Real.dist_eq]; exact (A n).2.trans_lt hn

theorem p202_l44_corrected (P : 0 ≤ K) (d : 0 < δ) (q : K*δ < 1)
    (S : ∀ t, |t-r| ≤ δ → |p201_l18 f D t-r| ≤ K*|t-r|^2) (h : |x-r| ≤ δ) :
    (∀ n, |runNewton f D x n-r| ≤ δ ∧ |runNewton f D x n-r| ≤ (K*δ)^n*|x-r|) ∧
    Tendsto (runNewton f D x) atTop (𝓝 r) := by
  apply contractOrbit (I := {t | |t-r| ≤ δ}) (mul_nonneg P d.le) q h
  intro t ht
  change |t-r| ≤ δ at ht
  have W := (S t ht).trans (show K*|t-r|^2 ≤ K*δ*|t-r| by
    rw [sq,← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht P) (abs_nonneg _))
  exact ⟨W.trans ((mul_le_of_le_one_left (abs_nonneg _) q.le).trans ht),W⟩

theorem p202_l44_counterexample :
    Relative id (fun _ => 1) (Icc (-1) 1) ∧ Relative (fun _ => 1) (fun _ => 0) (Icc (-1) 1) ∧
    (id (-1:ℝ))*id 1 < 0 ∧ id (0:ℝ) = 0 ∧
    (∀ x ∈ Icc (-1:ℝ) 1, (1:ℝ) ≤ |(fun _ : ℝ => (1:ℝ)) x| ∧ |(fun _ : ℝ => (0:ℝ)) x| ≤ 1) ∧
    (1:ℝ)/2*(1/2) < 1 ∧
      (0:ℝ) ∈ Icc (-(1/2)) (1/2) ∧
      ¬ |runNewton id (fun _ => 1) 0 1-0| < (1/2)*(1/2)*|(0:ℝ)-0| := by
  refine ⟨fun t _ => (hasDerivAt_id t).hasDerivWithinAt,
    fun t _ => (hasDerivAt_const t (1:ℝ)).hasDerivWithinAt,?_⟩
  norm_num [runNewton,p201_l18]

theorem theorem_6_4_7 (l : a ≤ b) (A : Relative f D (Icc a b)) (B : Relative D E (Icc a b))
    (s : f a*f b < 0) (p : 0 < m) (L : ∀ x ∈ Icc a b, m ≤ |D x|)
    (U : ∀ x ∈ Icc a b, |E x| ≤ M) :
    ∃ r ∈ Ioo a b, f r = 0 ∧ (∀ t ∈ Icc a b, f t = 0 → t = r) ∧
      ∃ δ > 0, Icc (r-δ) (r+δ) ⊆ Icc a b ∧ ∀ x ∈ Icc (r-δ) (r+δ),
        Tendsto (runNewton f D x) atTop (𝓝 r) ∧ ∀ n, runNewton f D x n ∈ Icc (r-δ) (r+δ) ∧
          |runNewton f D x (n+1)-r| ≤ M/(2*m)*|runNewton f D x n-r|^2 := by
  obtain ⟨r,w,h⟩ := theorem_5_3_5 l (f := f) (fun _ hx => (A _ hx).continuousWithinAt)
    (by rcases mul_neg_iff.mp s with u|u <;> tauto)
  have v := Ioo_subset_Icc_self w
  refine ⟨r,w,h,?_,?_⟩
  · intro t ht e
    by_contra z
    rcases lt_or_gt_of_ne z with u|u
    · obtain ⟨c,k,j⟩ := segment ordConnected_Icc A ht v u
      exact mul_ne_zero (abs_pos.mp (p.trans_le (L _ k))) (sub_ne_zero.mpr u.ne')
        (by rw [← j,h,e,sub_zero])
    obtain ⟨c,k,j⟩ := segment ordConnected_Icc A v ht u
    exact mul_ne_zero (abs_pos.mp (p.trans_le (L _ k))) (sub_ne_zero.mpr u.ne')
      (by rw [← j,h,e,sub_zero])
  let K := M/(2*m)
  have P : 0 ≤ K := div_nonneg ((abs_nonneg _).trans (U r v)) (by positivity)
  let δ := min (min (r-a) (b-r)) (1/(K+1))
  have d : 0 < δ := lt_min (lt_min (sub_pos.mpr w.1) (sub_pos.mpr w.2)) (by positivity)
  have q : K*δ < 1 := by
    have W := (le_div_iff₀ (show 0 < K+1 by positivity)).mp (show δ ≤ 1/(K+1) from min_le_right _ _)
    nlinarith
  have S : Icc (r-δ) (r+δ) ⊆ Icc a b :=
    Icc_subset_Icc (by linarith [show δ ≤ r-a from (min_le_left _ _).trans (min_le_left _ _)])
      (by linarith [show δ ≤ b-r from (min_le_left _ _).trans (min_le_right _ _)])
  have R (t : ℝ) : t ∈ Icc (r-δ) (r+δ) ↔ |t-r| ≤ δ := by rw [mem_Icc,abs_le]; constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  have J (t : ℝ) (ht : |t-r| ≤ δ) := p202_l38 ordConnected_Icc A B (S ((R _).mpr ht)) v h p
    (L _ (S ((R _).mpr ht))) U
  refine ⟨δ,d,S,fun x hx => ?_⟩
  obtain ⟨w,T⟩ := p202_l44_corrected P d q J ((R _).mp hx)
  exact ⟨T,fun n => ⟨(R _).mpr (w n).1,by rw [runNewton,Function.iterate_succ_apply']; exact J _ (w n).1⟩⟩

theorem example_6_4_8 :
    let F := fun x : ℝ => x^2-2
    let G := fun x : ℝ => 2*x
    let u := runNewton F G 1
    (∀ x, HasDerivAt F (G x) x) ∧ F (√2) = 0 ∧ (∀ x ≠ 0, p201_l18 F G x = (x+2/x)/2) ∧
      u 1 = 3/2 ∧ u 2 = 17/12 ∧ u 3 = 577/408 ∧ u 4 = 665857/470832 ∧ |u 4-√2| < 0.000000000005 := by
  dsimp
  refine ⟨fun x => (p170_l55 x).sub_const 2,by norm_num,fun x p => by unfold p201_l18; field_simp; ring,?_⟩
  norm_num [runNewton,Function.iterate_succ_apply',p201_l18,abs_lt]
  constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]

theorem p202_l65 (p : 0 ≤ K) (w : |y-r| ≤ K*|x-r|^2) (m : ℕ)
    (h : |K*(x-r)| < (1/10:ℝ)^m) : |K*(y-r)| < (1/10:ℝ)^(2*m) := by
  rw [mul_comm 2,pow_mul]
  apply lt_of_le_of_lt _ (pow_lt_pow_left₀ h (abs_nonneg _) (by decide : 2 ≠ 0))
  rw [abs_mul,abs_mul,abs_of_nonneg p,mul_pow, sq K,mul_assoc]
  exact mul_le_mul_of_nonneg_left w p

theorem figure_6_4_3 :
    let F := fun x : ℝ => x*exp (-x)
    let G := fun x : ℝ => (1-x)*exp (-x)
    F 0 = 0 ∧ (∀ x, HasDerivAt F (G x) x) ∧ Tendsto (runNewton F G 2) atTop atTop := by
  intro F G
  refine ⟨by simp [F],fun x => ?_,?_⟩
  · convert (hasDerivAt_id' x).mul (hasDerivAt_id' x).neg.exp using 1 <;> first | rfl | (unfold G; simp only [Pi.neg_apply]; ring)
  have U (n : ℕ) : (n:ℝ)+2 ≤ runNewton F G 2 n := by
    induction n with
    | zero => norm_num [runNewton]
    | succ n ih =>
      let x := runNewton F G 2 n
      have z : 1 < x := by unfold x; linarith [(Nat.cast_nonneg (α := ℝ) n)]
      have W : F x/G x ≤ -1 := by
        unfold F G; rw [mul_div_mul_right _ _ (exp_pos _).ne']
        exact (div_le_iff_of_neg (by linarith)).mpr (by linarith)
      rw [runNewton,Function.iterate_succ_apply',Nat.cast_succ]
      change (n:ℝ)+1+2 ≤ x-F x/G x
      change (n:ℝ)+2 ≤ x at ih
      linarith
  exact tendsto_atTop_mono (fun n => (le_add_of_nonneg_right (show (0:ℝ) ≤ 2 by norm_num)).trans
    (U n)) tendsto_natCast_atTop_atTop

theorem figure_6_4_4 :
    let F := fun x : ℝ => 5*x-x^3
    let G := fun x : ℝ => 5-3*x^2
    F 0 = 0 ∧ (∀ x, HasDerivAt F (G x) x) ∧
      ∀ n : ℕ, runNewton F G 1 (2*n) = 1 ∧ runNewton F G 1 (2*n+1) = -1 := by
  intro F G
  refine ⟨by simp [F],fun t => by simpa [F,G,Pi.sub_def] using
    ((hasDerivAt_id' t).const_mul 5).sub (p174_l11 t),fun n => ?_⟩
  unfold runNewton
  induction n with
  | zero => norm_num [Function.iterate_succ_apply',p201_l18,F,G]
  | succ n ih =>
    have h : (p201_l18 F G)^[2*(n+1)] 1 = 1 := by
      rw [show 2*(n+1) = 2*n+1+1 by omega,Function.iterate_succ_apply',ih.2]
      norm_num [p201_l18,F,G]
    refine ⟨h,?_⟩
    rw [Function.iterate_succ_apply',h]
    norm_num [p201_l18,F,G]

abbrev NewtonStep := @p201_l18
abbrev NewtonIntercept := @figure_6_4_2
abbrev NewtonQuadraticError := @p202_l38
abbrev NewtonSmallInterval := @p202_l44_corrected
abbrev NewtonStrictObstruction := @p202_l44_counterexample
abbrev NewtonConvergence := @theorem_6_4_7
abbrev SquareRootNewton := @example_6_4_8
abbrev QuadraticDigits := @p202_l65
abbrev EscapingTangents := @figure_6_4_3
abbrev OscillatingTangents := @figure_6_4_4

end
end Bartle.RealAnalysis.Chapter06
