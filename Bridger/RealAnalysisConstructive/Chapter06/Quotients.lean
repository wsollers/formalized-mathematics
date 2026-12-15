import Bridger.RealAnalysisConstructive.Chapter06.Inequalities
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Real Filter Topology Chapter04
variable {f g F G H J P Q : ℝ → ℝ} {a b c x L : ℝ}

theorem p223_l04 (a b : ℝ) (k : x ≠ c) : a*(x-c)/(b*(x-c)) = a/b :=
  mul_div_mul_right _ _ (sub_ne_zero.mpr k)

lemma interiorD {S : Set ℝ} (u : UD f F S) (i : S ∈ 𝓝 x) : HasDerivAt f (F x) x :=
  (withinD u (mem_of_mem_nhds i)).hasDerivAt i

theorem corollary_6_4_11_right (o : a < b) (u : UD f F (Ioc a b)) (v : UD g G (Ioc a b))
    (k : ∀ r > a, Away G (Icc r b)) (i : Tendsto f (𝓝[>] a) (𝓝 0))
    (j : Tendsto g (𝓝[>] a) (𝓝 0)) (h : Tendsto (fun x => F x/G x) (𝓝[>] a) (𝓝 L)) :
    Tendsto (fun x => f x/g x) (𝓝[>] a) (𝓝 L) := by
  refine HasDerivAt.lhopital_zero_right_on_Ioo o
    (fun _ t => interiorD u (Ioc_mem_nhds t.1 t.2))
    (fun _ t => interiorD v (Ioc_mem_nhds t.1 t.2)) ?_ i j h
  intro x t
  obtain ⟨_,q,w⟩ := k x t.1
  exact abs_pos.mp (q.trans (w x ⟨le_rfl,t.2.le⟩))

theorem proposition_6_4_10 (o : 0 < b) (u : UD f F (Ioc 0 b)) (v : UD g G (Ioc 0 b))
    (k : ∀ r > 0, Away G (Icc r b)) (i : Tendsto f (𝓝[>] 0) (𝓝 0))
    (j : Tendsto g (𝓝[>] 0) (𝓝 0)) (h : Tendsto (fun x => F x/G x) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun x => f x/g x) (𝓝[>] 0) (𝓝 L) := corollary_6_4_11_right o u v k i j h

theorem corollary_6_4_11_left (o : a < b) (u : UD f F (Ico a b)) (v : UD g G (Ico a b))
    (k : ∀ r < b, Away G (Icc a r)) (i : Tendsto f (𝓝[<] b) (𝓝 0))
    (j : Tendsto g (𝓝[<] b) (𝓝 0)) (h : Tendsto (fun x => F x/G x) (𝓝[<] b) (𝓝 L)) :
    Tendsto (fun x => f x/g x) (𝓝[<] b) (𝓝 L) := by
  refine HasDerivAt.lhopital_zero_left_on_Ioo o
    (fun _ t => interiorD u (Ico_mem_nhds t.1 t.2))
    (fun _ t => interiorD v (Ico_mem_nhds t.1 t.2)) ?_ i j h
  intro x t
  obtain ⟨_,q,w⟩ := k x t.2
  exact abs_pos.mp (q.trans (w x ⟨t.1.le,le_rfl⟩))

theorem p223_l40 (a b : ℝ) (h : x ≠ 0) :
    -a/ -b = a/b ∧ a*(-1/x^2)/(b*(-1/x^2)) = a/b :=
  ⟨neg_div_neg_eq _ _,mul_div_mul_right _ _ (by positivity)⟩

theorem corollary_6_4_11_top (u : UD f F (Ici a)) (v : UD g G (Ici a))
    (k : ∀ᶠ x in atTop, G x ≠ 0) (i : Tendsto f atTop (𝓝 0)) (j : Tendsto g atTop (𝓝 0))
    (h : Tendsto (fun x => F x/G x) atTop (𝓝 L)) : Tendsto (fun x => f x/g x) atTop (𝓝 L) :=
  HasDerivAt.lhopital_zero_atTop ((eventually_gt_atTop a).mono fun _ l => interiorD u (Ici_mem_nhds l))
    ((eventually_gt_atTop a).mono fun _ l => interiorD v (Ici_mem_nhds l)) k i j h

theorem corollary_6_4_11_bot (u : UD f F (Iic a)) (v : UD g G (Iic a))
    (k : ∀ᶠ x in atBot, G x ≠ 0) (i : Tendsto f atBot (𝓝 0)) (j : Tendsto g atBot (𝓝 0))
    (h : Tendsto (fun x => F x/G x) atBot (𝓝 L)) : Tendsto (fun x => f x/g x) atBot (𝓝 L) :=
  HasDerivAt.lhopital_zero_atBot ((eventually_lt_atBot a).mono fun _ l => interiorD u (Iic_mem_nhds l))
    ((eventually_lt_atBot a).mono fun _ l => interiorD v (Iic_mem_nhds l)) k i j h

theorem proposition_6_4_12 (u : ∀ᶠ x in atTop, HasDerivAt f (F x) x)
    (v : ∀ᶠ x in atTop, HasDerivAt g (G x) x) (k : ∀ᶠ x in atTop, G x ≠ 0)
    (j : Tendsto g atTop atTop) (h : Tendsto (fun x => F x/G x) atTop (𝓝 L)) :
    Tendsto (fun x => f x/g x) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro e p
  obtain ⟨y,w⟩ := eventually_atTop.1
    (u.and (v.and (k.and (Metric.tendsto_nhds.mp h (e/4) (by positivity)))))
  have A : Tendsto (fun x => (f y-L*g y)/g x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop j
  filter_upwards [eventually_gt_atTop y,j.eventually (eventually_gt_atTop |g y|),
    Metric.tendsto_nhds.mp A (e/2) (by positivity)] with x o l d
  obtain ⟨z,m,r⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f F o
    (fun _ t => (w _ t.1).1.continuousAt.continuousWithinAt) (fun _ t => (w _ t.1.le).1)
    g G (fun _ t => (w _ t.1).2.1.continuousAt.continuousWithinAt) (fun _ t => (w _ t.1.le).2.1)
  obtain ⟨n,t⟩ := (w z m.1.le).2.2
  have X := (abs_nonneg _).trans_lt l
  have B : |1-g y/g x| ≤ 2 := by
    have R : |g y/g x| < 1 := by rw [abs_div,abs_of_pos X,div_lt_one X]; exact l
    obtain ⟨m,n⟩ := abs_lt.mp R
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  simp only [Real.dist_eq,sub_zero] at d t ⊢
  rw [show f x/g x-L = (f y-L*g y)/g x+(F z/G z-L)*(1-g y/g x) by
    field_simp; linear_combination -r]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul]
  linarith [mul_le_mul t.le B (abs_nonneg _) (by positivity)]

theorem p225_l04 (b : ℝ) (k : b ≠ 0)
    (u : ∀ᶠ x in atTop, HasDerivAt f (F (c+b/x)) (c+b/x))
    (v : ∀ᶠ x in atTop, HasDerivAt g (G (c+b/x)) (c+b/x))
    (n : ∀ᶠ x in atTop, G (c+b/x) ≠ 0) (j : Tendsto (fun x => g (c+b/x)) atTop atTop)
    (l : Tendsto (fun x => F (c+b/x)/G (c+b/x)) atTop (𝓝 L)) :
    Tendsto (fun x => f (c+b/x)/g (c+b/x)) atTop (𝓝 L) := by
  have D (x : ℝ) (p : 0 < x) : HasDerivAt (fun x => c+b/x) (-(b/x^2)) x := by
    apply (((hasDerivAt_const x b).div (hasDerivAt_id' x) p.ne').const_add c).congr_deriv
    ring
  apply proposition_6_4_12 (F := fun x => F (c+b/x)* -(b/x^2)) (G := fun x => G (c+b/x)* -(b/x^2))
    _ _ _ j
  · exact l.congr' ((eventually_gt_atTop 0).mono fun x p => (mul_div_mul_right _ _
      (neg_ne_zero.mpr (div_ne_zero k (pow_ne_zero _ p.ne')))).symm)
  · filter_upwards [u,eventually_gt_atTop 0] with x i p using i.comp x (D x p)
  · filter_upwards [v,eventually_gt_atTop 0] with x i p using i.comp x (D x p)
  · filter_upwards [n,eventually_gt_atTop 0] with x i p using
      mul_ne_zero i (neg_ne_zero.mpr (div_ne_zero k (pow_ne_zero _ p.ne')))

def filled (f g : ℝ → ℝ) (c r x : ℝ) := if x = c then r else f x/g x

lemma fillD (r : ℝ) (l : Tendsto (fun x => (f x-r*g x)/(g x*(x-c))) (𝓝[≠] c) (𝓝 L))
    (k : ∀ᶠ x in 𝓝[≠] c, g x ≠ 0) : HasDerivAt (filled f g c r) L c := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin,k] with x n t
  have m : x ≠ c := n
  simp only [slope_def_field,filled,if_neg m,if_true]
  have := sub_ne_zero.mpr m
  field_simp <;> ring

lemma twiceZero (u : ∀ᶠ x in 𝓝 c, HasDerivAt f (F x) x)
    (v : ∀ᶠ x in 𝓝 c, HasDerivAt g (G x) x)
    (i : HasDerivAt F a c) (j : HasDerivAt G b c) (n : b ≠ 0)
    (z : f c = 0) (w : g c = 0) (r : F c = 0) (s : G c = 0) :
    Tendsto (fun x => f x/g x) (𝓝[≠] c) (𝓝 (a/b)) ∧ ∀ᶠ x in 𝓝[≠] c, g x ≠ 0 := by
  have m := j.eventually_ne (c := 0) n
  have t := (hasDerivAt_iff_tendsto_slope.mp i).div (hasDerivAt_iff_tendsto_slope.mp j) n
  have L : Tendsto (fun x => F x/G x) (𝓝[≠] c) (𝓝 (a/b)) := by
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with x h
    change slope F c x / slope G c x = _
    simp only [slope_def_field,r,s,sub_zero]
    exact div_div_div_cancel_right₀ (sub_ne_zero.mpr (show x ≠ c from h)) _ _
  have W := HasDerivAt.lhopital_zero_nhdsNE (u.filter_mono nhdsWithin_le_nhds)
    (v.filter_mono nhdsWithin_le_nhds) m (by simpa [z] using (u.self_of_nhds.continuousAt.continuousWithinAt (s := {c}ᶜ)).tendsto)
    (by simpa [w] using (v.self_of_nhds.continuousAt.continuousWithinAt (s := {c}ᶜ)).tendsto) L
  refine ⟨W,?_⟩
  obtain ⟨d,p,D⟩ := Metric.eventually_nhds_iff.mp
    (v.and (eventually_nhdsWithin_iff.mp m))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c p),self_mem_nhdsWithin] with x k h
  have M := convex_ball c d |>.ordConnected.uIcc_subset (Metric.mem_ball_self p) k
  intro e
  rcases lt_or_gt_of_ne (show x ≠ c from h) with o|o
  · rw [uIcc_comm,uIcc_of_le o.le] at M
    obtain ⟨y,t,Y⟩ := exists_hasDerivAt_eq_zero o
      (fun _ l => (D (M l)).1.continuousAt.continuousWithinAt)
      (e.trans w.symm) (fun _ l => (D (M (Ioo_subset_Icc_self l))).1)
    exact (D (M (Ioo_subset_Icc_self t))).2 t.2.ne Y
  · rw [uIcc_of_le o.le] at M
    obtain ⟨y,t,Y⟩ := exists_hasDerivAt_eq_zero o
      (fun _ l => (D (M l)).1.continuousAt.continuousWithinAt)
      (w.trans e.symm) (fun _ l => (D (M (Ioo_subset_Icc_self l))).1)
    exact (D (M (Ioo_subset_Icc_self t))).2 t.1.ne' Y

theorem exercise_6_4_9_counterexample :
    UD id (fun _ => 1) univ ∧ UD (fun _ => 1) (fun _ => 0) univ ∧
    UD (fun _ => 0) (fun _ => 0) univ ∧ id (0:ℝ) = 0 ∧ (0:ℝ)<1 ∧
    (¬ DifferentiableAt ℝ (fun x : ℝ => x/x) 0) ∧
    UD (fun x => x^2) (fun x => 2*x) univ ∧ UD (fun x => 2*x) (fun _ => 2) univ ∧
    UD (fun _ => 2) (fun _ => 0) univ ∧ (0:ℝ)^2 = 0 ∧ (2:ℝ)*0 = 0 ∧ (0:ℝ)<2 ∧
    ¬ DifferentiableAt ℝ (fun x : ℝ => x^2/x^2) 0 := by
  have A (f : ℝ → ℝ) (z : f 0 = 0) (v : ∀ x ≠ 0, f x ≠ 0) :
      ¬ DifferentiableAt ℝ (fun x => f x/f x) 0 := by
    intro h
    have t : Tendsto (fun x => f x/f x) (𝓝[≠] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun x i => (div_self (v x i)).symm)
    exact (one_ne_zero : (1:ℝ) ≠ 0) (by
      simpa [z] using tendsto_nhds_unique t (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  exact ⟨by change UD (fun x => x) _ _; simpa using exercise_6_1_1_b 1,exercise_6_1_1_a _,exercise_6_1_1_a _,rfl,one_pos,
    A id rfl (fun _ h => h),example_6_1_5,exercise_6_1_1_b 2,exercise_6_1_1_a 2,
    by norm_num,by norm_num,by norm_num,A (fun x => x^2) (by norm_num) (fun _ h => pow_ne_zero _ h)⟩

theorem exercise_6_4_9_corrected (u : ∀ᶠ x in 𝓝 c, HasDerivAt f (F x) x)
    (v : ∀ᶠ x in 𝓝 c, HasDerivAt g (G x) x) (i : HasDerivAt F a c) (j : HasDerivAt G b c)
    (n : 0 < G c) (z : f c = 0) (w : g c = 0) :
    HasDerivAt (filled f g c (F c/G c)) ((a*G c-F c*b)/(2*(G c)^2)) c := by
  let r := F c/G c
  have A := u.and v |>.mono fun x t => t.1.sub (t.2.const_mul r)
  have B := v.mono fun x t => t.mul ((hasDerivAt_id' x).sub_const c)
  have H := twiceZero A B (i.sub (j.const_mul r))
    ((j.mul ((hasDerivAt_id' c).sub_const c)).add (v.self_of_nhds.mul_const 1))
    (by simp; linarith) (by simp [z,w]) (by simp) (by unfold r; field_simp <;> ring) (by simp [w])
  have k := v.self_of_nhds.eventually_ne (c := 0) n.ne'
  apply fillD _ _ k
  simpa only [Pi.sub_apply,Pi.mul_apply,show (a-r*b)/(b*(c-c)+G c*1+G c*1) = (a*G c-F c*b)/(2*(G c)^2) by unfold r; field_simp [n.ne']; ring] using H.1

theorem exercise_6_4_9_double (u : ∀ᶠ x in 𝓝 c, HasDerivAt f (F x) x)
    (v : ∀ᶠ x in 𝓝 c, HasDerivAt g (G x) x) (i : ∀ᶠ x in 𝓝 c, HasDerivAt F (H x) x)
    (j : ∀ᶠ x in 𝓝 c, HasDerivAt G (J x) x) (A : HasDerivAt H a c) (B : HasDerivAt J b c)
    (n : 0 < J c) (z : f c = 0) (w : g c = 0) (l : F c = 0) (k : G c = 0) :
    HasDerivAt (filled f g c (H c/J c)) ((a*J c-H c*b)/(3*(J c)^2)) c := by
  let r := H c/J c
  have R := twiceZero u v i.self_of_nhds j.self_of_nhds n.ne' z w l k
  have U := (u.and v).mono fun x t => t.1.sub (t.2.const_mul r)
  have V := v.mono fun x t => t.mul ((hasDerivAt_id' x).sub_const c)
  have I := (i.and j).mono fun x t => t.1.sub (t.2.const_mul r)
  have D := (j.and v).mono fun x t =>
    (t.1.mul ((hasDerivAt_id' x).sub_const c)).add (t.2.mul_const 1)
  have T := twiceZero I D (A.sub (B.const_mul r))
    (((B.mul ((hasDerivAt_id' c).sub_const c)).add (j.self_of_nhds.mul_const 1)).add
      (j.self_of_nhds.mul_const 1)) (by simp; linarith) (by simp [l,k]) (by simp [w,k])
      (by unfold r; field_simp <;> ring) (by simp [k])
  apply fillD _ _ R.2
  refine HasDerivAt.lhopital_zero_nhdsNE (U.filter_mono nhdsWithin_le_nhds)
    (V.filter_mono nhdsWithin_le_nhds) T.2 ?_ ?_ ?_
  · simpa [show f - (fun y => r*g y) = (fun y => f y-r*g y) from rfl,z,w,r] using (U.self_of_nhds.continuousAt.continuousWithinAt (s := {c}ᶜ)).tendsto
  · simpa [show g * (fun y => y-c) = (fun y => g y*(y-c)) from rfl] using (V.self_of_nhds.continuousAt.continuousWithinAt (s := {c}ᶜ)).tendsto
  · simpa only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply,show (a-r*b)/(b*(c-c)+J c*1+J c*1+J c*1) = (a*J c-H c*b)/(3*(J c)^2) by unfold r; rw [sub_self,mul_zero]; field_simp [n.ne'] <;> ring] using T.1

theorem exercise_6_4_10_small (h : 0 < a) (k : a < 1) :
    Tendsto (fun x : ℝ => ((a^x-1)/(x*(a-1)))^(1/x)) atTop (𝓝 1) := by
  have t := ((tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_rpow_atTop_of_base_lt_one a (by linarith) k)).div_const (1-a)
  have A := (t.rpow (show Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) from tendsto_const_nhds.div_atTop tendsto_id)
    (.inl (show (1-0)/(1-a:ℝ) ≠ 0 by have := sub_pos.mpr k; positivity))).div tendsto_rpow_div one_ne_zero
  simp only [rpow_zero,div_one] at A
  apply A.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x i
  change (((1-a^x)/(1-a))^(1/x)) / x^(1/x) = _
  rw [← div_rpow (div_nonneg (sub_nonneg.mpr (rpow_le_one h.le k.le i.le)) (by linarith)) i.le]
  congr 1; field_simp [sub_ne_zero.mpr k.ne,sub_ne_zero.mpr k.ne',i.ne'] <;> ring

theorem exercise_6_4_10_large (k : 1 < a) :
    Tendsto (fun x : ℝ => ((a^x-1)/(x*(a-1)))^(1/x)) atTop (𝓝 a) := by
  have p : 0 < a := by linarith
  have t := ((tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_rpow_atTop_of_base_gt_one a k).inv_tendsto_atTop).div_const (a-1)
  have A := (t.rpow (show Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) from tendsto_const_nhds.div_atTop tendsto_id)
    (.inl (show (1-0)/(a-1:ℝ) ≠ 0 by have := sub_pos.mpr k; positivity))).div tendsto_rpow_div one_ne_zero
  simp only [rpow_zero,div_one] at A
  apply (show Tendsto (fun x : ℝ => a*(((1-(a^x)⁻¹)/(a-1))^(1/x)/x^(1/x))) atTop (𝓝 a)
    by simpa using A.const_mul a).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x i
  have q := rpow_pos_of_pos p x
  have n := div_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_rpow k.le i.le))) (sub_nonneg.mpr k.le)
  rw [← div_rpow n i.le]
  calc
    _ = (a^x)^(1/x)*(((1-(a^x)⁻¹)/(a-1))/x)^(1/x) := by
      rw [← rpow_mul p.le,mul_one_div_cancel i.ne',rpow_one]
    _ = _ := by rw [← mul_rpow q.le (div_nonneg n i.le)]; congr 1; field_simp <;> ring

theorem exercise_6_4_11_hint (u : UD f F (Ioi 0)) (v : ∀ᶠ x in atTop, HasDerivAt g (G x) x)
    (j : Tendsto g atTop atTop) (k : ∀ᶠ x in atTop, G x ≠ 0)
    (l : Tendsto (fun x => (G x*f x+g x*F x)/G x) atTop (𝓝 L)) : Tendsto f atTop (𝓝 L) := by
  have A := proposition_6_4_12 (f := fun x => g x*f x)
    ((v.and (eventually_gt_atTop 0)).mono fun _ i => i.1.mul (interiorD u (Ioi_mem_nhds i.2))) v k j l
  exact A.congr' ((j.eventually (eventually_gt_atTop 0)).mono fun _ i => mul_div_cancel_left₀ _ i.ne')

theorem exercise_6_4_11_a (u : UD f F (Ioi 0)) (p : 0 < a)
    (l : Tendsto (fun x => a*f x+F x) atTop (𝓝 L)) : Tendsto f atTop (𝓝 (L/a)) := by
  refine exercise_6_4_11_hint u (Eventually.of_forall fun x => ((hasDerivAt_id' x).const_mul a).exp)
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop p)) (Eventually.of_forall fun _ => by positivity) ?_
  exact (l.div_const a).congr' (Eventually.of_forall fun x => by simp only [mul_one]; field_simp <;> ring)

theorem exercise_6_4_11_b (u : UD f F (Ioi 0)) (p : 0 < a)
    (l : Tendsto (fun x => a*f x+2*√x*F x) atTop (𝓝 L)) : Tendsto f atTop (𝓝 (L/a)) := by
  have T : Tendsto sqrt atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b^2)] with x i using
      (le_abs_self b).trans ((sqrt_sq_eq_abs b) ▸ sqrt_le_sqrt i)
  refine exercise_6_4_11_hint u ((eventually_gt_atTop 0).mono fun x i =>
    ((hasDerivAt_sqrt i.ne').const_mul a).exp) (tendsto_exp_atTop.comp (T.const_mul_atTop p)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x i; positivity
  · apply (l.div_const a).congr'
    filter_upwards [eventually_gt_atTop 0] with x i
    have := sqrt_pos.2 i
    field_simp <;> ring

theorem exercise_6_4_12 (q : ℝ) :
    Tendsto (fun x : ℝ => x*(1-(x-1)^q/x^q)) atTop (𝓝 q) := by
  have D : HasDerivAt (fun x : ℝ => x^q) q 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).rpow_const (p := q) (Or.inl one_ne_zero)
  have T : Tendsto (fun x : ℝ => -x⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg,
      (eventually_gt_atTop 0).mono fun x k => neg_ne_zero.mpr (inv_ne_zero k.ne')⟩
  apply ((p202_l04.mp D).comp T).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x k
  have i : 0 < x := by linarith
  simp only [Function.comp_apply,one_rpow,← div_rpow (sub_nonneg.mpr k.le) i.le,
    show 1+ -x⁻¹ = (x-1)/x by field_simp; ring]
  field_simp; ring

abbrev LinearizedQuotient := @p223_l04
abbrev RightZeroRule := @corollary_6_4_11_right
abbrev ZeroOverZero := @proposition_6_4_10
abbrev LeftZeroRule := @corollary_6_4_11_left
abbrev ReflectedReciprocalSlopes := @p223_l40
abbrev ZeroRulePositiveInfinity := @corollary_6_4_11_top
abbrev ZeroRuleNegativeInfinity := @corollary_6_4_11_bot
abbrev InfiniteDenominator := @proposition_6_4_12
abbrev FinitePoleReduction := @p225_l04
abbrev LiteralQuotientFailure := @exercise_6_4_9_counterexample
abbrev FirstOrderRemovable := @exercise_6_4_9_corrected
abbrev SecondOrderRemovable := @exercise_6_4_9_double
abbrev SmallBaseRoot := @exercise_6_4_10_small
abbrev LargeBaseRoot := @exercise_6_4_10_large
abbrev ExponentialMultiplier := @exercise_6_4_11_hint
abbrev LinearExponentialLimit := @exercise_6_4_11_a
abbrev RootExponentialLimit := @exercise_6_4_11_b
abbrev PowerDifferenceLimit := @exercise_6_4_12

end
end Bridger.RealAnalysisConstructive.Chapter06
