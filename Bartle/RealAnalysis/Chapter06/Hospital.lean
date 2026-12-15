import Bartle.RealAnalysis.Chapter06.Secants
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Filter Topology Real Chapter04
variable {f g D E : ℝ → ℝ} {a b d e L : ℝ} {F G : Filter ℝ}

theorem p189_l03 (k : ℝ) :
    Tendsto (fun x => k*x) (𝓝[≠] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun x => k*x/x) (𝓝[≠] (0:ℝ)) (𝓝 k) := by
  have T : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨by simpa using T.const_mul k,?_⟩
  exact tendsto_nhds_of_eventually_eq (eventually_mem_nhdsWithin.mono fun _ h => mul_div_cancel_right₀ k h)

theorem p189_l16 (x y : ℝ) (h : 0 < x) (q : y ≠ 0) :
    x-y = (1/y-1/x)/(1/(x*y)) ∧ x*y = x/(1/y) ∧ x^y = exp (y*log x) := by
  refine ⟨by field_simp,by simp,?_⟩
  rw [rpow_def_of_pos h,mul_comm]

theorem quotientPoint (u : f a = 0) (v : g a = 0) (h : HasDerivAt f d a)
    (k : HasDerivAt g e a) (p : e ≠ 0) :
    Tendsto (fun x => f x/g x) (𝓝[≠] a) (𝓝 (d/e)) := by
  apply ((hasDerivAt_iff_tendsto_slope.mp h).div (hasDerivAt_iff_tendsto_slope.mp k) p).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Pi.div_apply,slope_def_field,slope_def_field,u,v,sub_zero,sub_zero,div_div_div_cancel_right₀ (sub_ne_zero.mpr hx)]

theorem theorem_6_3_1 (l : a < b) (u : f a = 0) (v : g a = 0)
    (_ : ∀ x ∈ Ioo a b, g x ≠ 0) (h : HasDerivWithinAt f d (Icc a b) a)
    (k : HasDerivWithinAt g e (Icc a b) a) (p : e ≠ 0) :
    Tendsto (fun x => f x/g x) (𝓝[>] a) (𝓝 (d/e)) := by
  have T : 𝓝[>] a ≤ approach (Icc a b) a := by
    apply nhdsWithin_le_of_mem
    exact mem_of_superset (Ioo_mem_nhdsGT l) (fun x hx => ⟨Ioo_subset_Icc_self hx,hx.1.ne'⟩)
  refine (((p170_l39.mp h).div (p170_l39.mp k) p).mono_left T).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  dsimp only [Pi.div_apply]
  rw [u,v,sub_zero,sub_zero,div_div_div_cancel_right₀ (sub_ne_zero.mpr (ne_of_gt hx))]

theorem p189_l56 :
    HasDerivAt (fun x : ℝ => x+17) 1 0 ∧ HasDerivAt (fun x : ℝ => 2*x+3) 2 0 ∧
    Tendsto (fun x : ℝ => (x+17)/(2*x+3)) (𝓝[≠] 0) (𝓝 (17/3)) ∧ (17:ℝ)/3 ≠ 1/2 := by
  refine ⟨(hasDerivAt_id' _).add_const 17,by simpa using ((hasDerivAt_id' (0:ℝ)).const_mul 2).add_const 3,
    ?_,by norm_num⟩
  have h : ContinuousAt (fun x : ℝ => (x+17)/(2*x+3)) 0 := by fun_prop (disch := norm_num)
  simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}:Set ℝ)ᶜ))

theorem p189_l63 : Tendsto (fun x : ℝ => (x^2+x)/sin (2*x)) (𝓝[≠] 0) (𝓝 (1/2)) := by
  simpa using quotientPoint (by simp) (by simp) ((p170_l55 0).add (hasDerivAt_id' 0))
    ((hasDerivAt_id' (0:ℝ)).const_mul 2).sin (by norm_num)

theorem theorem_6_3_2 (l : a < b) (C : ContinuousOn f (Icc a b)) (H : Slopes f D a b)
    (K : ContinuousOn g (Icc a b)) (J : Slopes g E a b) (q : ∀ x ∈ Ioo a b, E x ≠ 0) :
    g b ≠ g a ∧ ∃ t ∈ Ioo a b, (f b-f a)/(g b-g a) = D t/E t := by
  obtain ⟨z,hz,u⟩ := theorem_6_2_4 l K J
  have p : g b-g a ≠ 0 := by rw [u]; exact mul_ne_zero (q _ hz) (sub_ne_zero.mpr l.ne')
  obtain ⟨t,ht,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f D l C H g E K J
  exact ⟨sub_ne_zero.mp p,t,ht,(div_eq_div_iff p (q _ ht)).mpr (by linarith)⟩

theorem p190_l36_counterexample :
    (∀ x : ℝ, HasDerivAt (fun _ => (0:ℝ)) 0 x ∧ HasDerivAt id 1 x) ∧
    ¬ (∃ m : ℝ, id (1:ℝ)-id 0 = m*((0:ℝ)-0)) ∧
    ¬ ∃ t ∈ Ioo (0:ℝ) 1, ∃ m : ℝ, deriv id t = m * deriv (fun _ : ℝ => (0:ℝ)) t := by
  refine ⟨fun _ => ⟨hasDerivAt_const _ _,hasDerivAt_id _⟩,by simp,?_⟩
  rintro ⟨t,_,m,e⟩
  rw [(hasDerivAt_id t).deriv,(hasDerivAt_const t (0:ℝ)).deriv,mul_zero] at e
  exact one_ne_zero e

theorem p190_l36_corrected (l : a < b) (C : ContinuousOn f (Icc a b)) (H : Slopes f D a b)
    (K : ContinuousOn g (Icc a b)) (J : Slopes g E a b) (q : ∀ x ∈ Ioo a b, E x ≠ 0) :
    ∃ t ∈ Ioo a b, (g b-g a)*D t = (f b-f a)*E t ∧
      (f b ≠ f a → D t ≠ 0 ∧ E t/D t = (g b-g a)/(f b-f a)) := by
  obtain ⟨t,ht,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f D l C H g E K J
  have h (p : f b ≠ f a) : D t ≠ 0 := fun z =>
    mul_ne_zero (sub_ne_zero.mpr p) (q t ht) (by rw [← e,z,mul_zero])
  exact ⟨t,ht,e,fun p => ⟨h p,(div_eq_div_iff (h p) (sub_ne_zero.mpr p)).mpr (by linarith)⟩⟩

theorem p190_l43 (l : a < b) (C : ContinuousOn f (Icc a b)) (H : Slopes f D a b) :
    ∃ t ∈ Ioo a b, (f b-f a)/(b-a) = D t := by
  simpa using (theorem_6_3_2 l C H continuous_id.continuousOn (E := fun _ => 1)
    (fun _ _ => hasDerivAt_id _) (fun _ _ => one_ne_zero)).2

def Side (F : Filter ℝ) := F = atTop ∨ F = atBot ∨ (∃ a, F = 𝓝[>] a) ∨ ∃ a, F = 𝓝[<] a
abbrev Regular (F : Filter ℝ) (f D g E : ℝ → ℝ) :=
  ∀ᶠ x in F, HasDerivAt f (D x) x ∧ HasDerivAt g (E x) x ∧ E x ≠ 0

theorem zeroRule (s : Side F) (h : Regular F f D g E)
    (u : Tendsto f F (𝓝 0)) (v : Tendsto g F (𝓝 0))
    (t : Tendsto (fun x => D x/E x) F G) : Tendsto (fun x => f x/g x) F G := by
  have A := h.mono fun _ p => p.1
  have B := h.mono fun _ p => p.2.1
  have C := h.mono fun _ p => p.2.2
  rcases s with rfl|rfl|⟨a,rfl⟩|⟨a,rfl⟩
  · exact HasDerivAt.lhopital_zero_atTop A B C u v t
  · exact HasDerivAt.lhopital_zero_atBot A B C u v t
  · exact HasDerivAt.lhopital_zero_nhdsGT A B C u v t
  exact HasDerivAt.lhopital_zero_nhdsLT A B C u v t

abbrev Infinite (F : Filter ℝ) := F = atTop ∨ F = atBot
theorem theorem_6_3_3_a (s : Side F) (h : Regular F f D g E)
    (u : Tendsto f F (𝓝 0)) (v : Tendsto g F (𝓝 0))
    (t : Tendsto (fun x => D x/E x) F (𝓝 L)) : Tendsto (fun x => f x/g x) F (𝓝 L) :=
  zeroRule s h u v t

theorem theorem_6_3_3_b (s : Side F) (_ : Infinite G) (h : Regular F f D g E)
    (u : Tendsto f F (𝓝 0)) (v : Tendsto g F (𝓝 0))
    (t : Tendsto (fun x => D x/E x) F G) : Tendsto (fun x => f x/g x) F G := zeroRule s h u v t

theorem p190_l50 (h : Regular (𝓝[≠] a) f D g E)
    (u : Tendsto f (𝓝[≠] a) (𝓝 0)) (v : Tendsto g (𝓝[≠] a) (𝓝 0))
    (t : Tendsto (fun x => D x/E x) (𝓝[≠] a) G) : Tendsto (fun x => f x/g x) (𝓝[≠] a) G :=
  HasDerivAt.lhopital_zero_nhdsNE (h.mono fun _ h => h.1) (h.mono fun _ h => h.2.1)
    (h.mono fun _ h => h.2.2) u v t

theorem inside (s : Side F) {P : ℝ → Prop} (h : ∀ᶠ x in F, P x) :
    ∃ I ∈ F, OrdConnected I ∧ ∀ x ∈ I, P x := by
  rcases s with rfl|rfl|⟨a,rfl⟩|⟨a,rfl⟩
  · obtain ⟨a,u⟩ := eventually_atTop.mp h
    exact ⟨Ici a,eventually_ge_atTop a,ordConnected_Ici,u⟩
  · obtain ⟨a,u⟩ := eventually_atBot.mp h
    exact ⟨Iic a,eventually_le_atBot a,ordConnected_Iic,u⟩
  · obtain ⟨b,l,u⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    exact ⟨Ioo a b,Ioo_mem_nhdsGT l,ordConnected_Ioo,fun _ hx => u hx⟩
  obtain ⟨b,l,u⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  exact ⟨Ioo b a,Ioo_mem_nhdsLT l,ordConnected_Ioo,fun _ hx => u hx⟩

theorem offsetRatio [F.NeBot] (s : Side F) (h : Regular F f D g E)
    (v : Tendsto g F atTop ∨ Tendsto g F atBot)
    {P : ℝ → Prop} (t : ∀ᶠ x in F, P (D x/E x)) :
    ∃ c, ∀ᶠ x in F, g x ≠ g c ∧ P ((f x-f c)/(g x-g c)) := by
  obtain ⟨I,m,i,u⟩ := inside s (h.and t)
  obtain ⟨c,hc⟩ := Filter.nonempty_of_mem m
  have M (x y : ℝ) (a : x ∈ I) (b : y ∈ I) (l : x < y) : P ((f y-f x)/(g y-g x)) := by
    have A := i.out a b
    obtain ⟨_,z,hz,e⟩ := theorem_6_3_2 l (D := D) (E := E)
      (fun t ht => (u t (A ht)).1.1.continuousAt.continuousWithinAt)
      (fun t ht => (u t (A (Ioo_subset_Icc_self ht))).1.1)
      (fun t ht => (u t (A ht)).1.2.1.continuousAt.continuousWithinAt)
      (fun t ht => (u t (A (Ioo_subset_Icc_self ht))).1.2.1)
      (fun t ht => (u t (A (Ioo_subset_Icc_self ht))).1.2.2)
    rw [e]; exact (u z (A (Ioo_subset_Icc_self hz))).2
  have N : ∀ᶠ x in F, g x ≠ g c := v.elim
    (fun r => (r.eventually (eventually_gt_atTop _)).mono fun _ e => e.ne')
    (fun r => (r.eventually (eventually_lt_atBot _)).mono fun _ e => e.ne)
  refine ⟨c,?_⟩
  filter_upwards [m,N] with x hx z
  refine ⟨z,?_⟩
  rcases (ne_of_apply_ne g z).lt_or_gt with l|l
  · rw [← neg_sub (f c),← neg_sub (g c),neg_div_neg_eq]; exact M x c hx hc l
  exact M c x hc hx l

theorem vanishingConstant (v : Tendsto g F atTop ∨ Tendsto g F atBot) (k : ℝ) :
    Tendsto (fun x => k/g x) F (𝓝 0) :=
  v.elim (fun t => tendsto_const_nhds.div_atTop t) (fun t => tendsto_const_nhds.div_atBot t)

theorem offZero (v : Tendsto g F atTop ∨ Tendsto g F atBot) : ∀ᶠ x in F, g x ≠ 0 :=
  v.elim (fun t => (t.eventually (eventually_gt_atTop 0)).mono fun _ l => l.ne')
    (fun t => (t.eventually (eventually_lt_atBot 0)).mono fun _ l => l.ne)

theorem theorem_6_3_5_a [F.NeBot] (s : Side F) (h : Regular F f D g E)
    (v : Tendsto g F atTop ∨ Tendsto g F atBot) (t : Tendsto (fun x => D x/E x) F (𝓝 L)) :
    Tendsto (fun x => f x/g x) F (𝓝 L) := by
  refine removeOffset (offZero v) (vanishingConstant v) (fun ε p => ?_)
  exact offsetRatio s h v (P := fun y => |y-L| < ε)
    (by simpa [Real.dist_eq] using Metric.tendsto_nhds.mp t ε p)

theorem p192_l81 {ε δ z : ℝ} (p : 0 < L) (q : 0 < ε) (e : δ = min (min 1 ε) (ε/(|L|+1)))
    (u : (L-ε)*(1-δ)-δ < z) (v : z < L+ε+δ) : L-2*ε ≤ z ∧ z ≤ L+2*ε := by
  rw [abs_of_pos p] at e
  have B : δ*(L+1) ≤ ε := (le_div_iff₀ (by positivity)).mp (e.trans_le (min_le_right _ _))
  have A : 0 < δ := by rw [e]; positivity
  have C : δ ≤ ε := e.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  constructor <;> nlinarith [mul_pos q A]

theorem offsetInfinity [F.NeBot] (s : Side F) (h : Regular F f D g E)
    (v : Tendsto g F atTop ∨ Tendsto g F atBot)
    (t : Tendsto (fun x => D x/E x) F atTop) : Tendsto (fun x => f x/g x) F atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨z,w⟩ := offsetRatio s h v (P := fun y => 2*(|M|+1) < y)
    (t.eventually (eventually_gt_atTop _))
  filter_upwards [w,offZero v,(vanishingConstant v (g z)).eventually (gt_mem_nhds
    (show (0:ℝ) < 1/2 by norm_num)),(vanishingConstant v (f z)).eventually
    (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with x hx p u r
  have q := sub_ne_zero.mpr hx.1
  have B : (f x-f z)/(g x-g z)*(1-g z/g x) = f x/g x-f z/g x := by field_simp
  have C := mul_lt_mul_of_pos_right hx.2 (show 0 < 1-g z/g x by linarith)
  rw [B] at C
  nlinarith [le_abs_self M,abs_nonneg M]

theorem theorem_6_3_5_b [F.NeBot] (s : Side F) (h : Regular F f D g E)
    (v : Tendsto g F atTop ∨ Tendsto g F atBot) (i : Infinite G)
    (t : Tendsto (fun x => D x/E x) F G) : Tendsto (fun x => f x/g x) F G := by
  rcases i with rfl|rfl
  · exact offsetInfinity s h v t
  have u := offsetInfinity (f := -f) (D := -D) (E := E) s
    (h.mono fun _ h => ⟨h.1.neg,h.2⟩) v
    (by simpa [Function.comp_def,neg_div] using tendsto_neg_atBot_atTop.comp t)
  simpa [Function.comp_def,neg_div] using tendsto_neg_atTop_atBot.comp u

theorem p192_l31 (h : Regular (𝓝[≠] a) f D g E)
    (v : Tendsto g (𝓝[≠] a) atTop ∨ Tendsto g (𝓝[≠] a) atBot)
    (i : (∃ b, G = 𝓝 b) ∨ Infinite G)
    (t : Tendsto (fun x => D x/E x) (𝓝[≠] a) G) : Tendsto (fun x => f x/g x) (𝓝[≠] a) G := by
  have W (F : Filter ℝ) [F.NeBot] (s : Side F) (u : F ≤ 𝓝[≠] a) : Tendsto (fun x => f x/g x) F G := by
    have V := v.imp (fun w => w.mono_left u) (fun w => w.mono_left u)
    rcases i with ⟨b,rfl⟩|j
    · exact theorem_6_3_5_a s (h.filter_mono u) V (t.mono_left u)
    exact theorem_6_3_5_b s (h.filter_mono u) V j (t.mono_left u)
  rw [← nhdsLT_sup_nhdsGT]
  exact tendsto_sup.mpr ⟨W _ (.inr (.inr (.inr ⟨a,rfl⟩))) (nhdsWithin_mono _ fun _ u => ne_of_lt u),
    W _ (.inr (.inr (.inl ⟨a,rfl⟩))) (nhdsWithin_mono _ fun _ u => ne_of_gt u)⟩

abbrev ArbitraryZeroQuotient := @p189_l03
abbrev IndeterminateReductions := @p189_l16
abbrev EndpointQuotient := @theorem_6_3_1
abbrev AffineWarning := @p189_l56
abbrev QuadraticOverSine := @p189_l63
abbrev CauchyMeanValue := @theorem_6_3_2
abbrev VerticalCauchy := @p190_l36_counterexample
abbrev ParallelParametricTangents := @p190_l36_corrected
abbrev IdentityDenominator := @p190_l43
abbrev ZeroOverZero := @theorem_6_3_3_a
abbrev ZeroOverZeroInfinite := @theorem_6_3_3_b
abbrev BothSidesZero := @p190_l50
abbrev InfiniteDenominator := @theorem_6_3_5_a
abbrev OffsetTolerance := @p192_l81
abbrev InfiniteRatio := @theorem_6_3_5_b

abbrev TwoSidedInfiniteDenominator := @p192_l31

end
end Bartle.RealAnalysis.Chapter06
