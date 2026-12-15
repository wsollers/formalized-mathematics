import Bartle.RealAnalysis.Chapter08.Convergence
import Bartle.RealAnalysis.Chapter03.Approximations

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Set Filter Topology Chapter03

variable {A : Set ℝ} {F : Family} {f g : ℝ → ℝ} {x e : ℝ}
abbrev p242_l48 := Chapter05.Bounded
abbrev BoundedOnDomain := @p242_l48

def definition_8_1_7 (A : Set ℝ) (f : ℝ → ℝ) := sSup ((fun x => |f x|) '' A)
abbrev SupNorm := @definition_8_1_7

lemma bv (h : ∀ x ∈ A, |f x| ≤ e) : B f A :=
  ⟨max 1 e,by positivity,fun x hx => (h x hx).trans (le_max_right _ _)⟩

lemma bsub (h : B f A) (k : B g A) : B (f-g) A := by
  obtain ⟨a,_,ha⟩ := h
  obtain ⟨b,_,hb⟩ := k
  exact bv (e := a+b) fun x hx => (abs_sub _ _).trans (add_le_add (ha x hx) (hb x hx))

lemma leSup (h : B f A) (hx : x ∈ A) : |f x| ≤ SupNorm A f := by
  obtain ⟨M,_,m⟩ := h
  exact le_csSup ⟨M,by rintro _ ⟨y,hy,rfl⟩; exact m y hy⟩ ⟨x,hx,rfl⟩

lemma supNonneg (h : B f A) : 0 ≤ SupNorm A f := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp [SupNorm,definition_8_1_7]
  exact (abs_nonneg _).trans (leSup h hx)

theorem p242_l53 (h : B f A) (p : 0 ≤ e) :
    SupNorm A f ≤ e ↔ ∀ x ∈ A, |f x| ≤ e := by
  refine ⟨fun q _ hx => (leSup h hx).trans q,fun m => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | a
  · simpa [SupNorm,definition_8_1_7] using p
  exact csSup_le (a.image _) (by rintro _ ⟨y,hy,rfl⟩; exact m y hy)
abbrev SupremumBoundTest := @p242_l53

lemma peak (hx : x ∈ A) (h : ∀ y ∈ A, |f y| ≤ f x) : SupNorm A f = f x := by
  have b := bv h
  exact le_antisymm ((p242_l53 b ((abs_nonneg _).trans (h x hx))).2 h)
    ((le_abs_self _).trans (leSup b hx))

lemma boundedLimit (h : UniformLimit F f A) (b : ∀ n ≥ 1, B (F n) A) : B f A := by
  obtain ⟨k,p,l⟩ := p241_l60.mp h 1 one_pos
  obtain ⟨M,_,m⟩ := b k p
  apply bv (e := M+1)
  intro x hx
  have a := abs_le.mp (m x hx)
  have c := abs_lt.mp (l k le_rfl x hx)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem lemma_8_1_8 (b : ∀ n ≥ 1, B (F n) A) :
    UniformLimit F f A ↔ B f A ∧ Lim (fun n => SupNorm A (F n-f)) 0 := by
  constructor
  · intro h
    have c := boundedLimit h b
    refine ⟨c,definition_3_1_3.mpr fun ε p => ?_⟩
    obtain ⟨k,q,r⟩ := p241_l60.mp h (ε/2) (by positivity)
    refine ⟨k,q,fun n hn => ?_⟩
    have d := bsub (b n (q.trans hn)) c
    rw [sub_zero,abs_of_nonneg (supNonneg d)]
    exact ((p242_l53 d (show 0 ≤ ε/2 by positivity)).2 fun x hx =>
      (r n hn x hx).le).trans_lt (by linarith)
  · rintro ⟨c,h⟩
    exact majorize h ((eventually_ge_atTop 1).mono fun n hn _ hx =>
      leSup (bsub (b n hn) c) hx)
abbrev UniformNormCriterion := @lemma_8_1_8

def PairControl (F : Family) (A : Set ℝ) :=
  ∀ ε > 0, ∃ k : ℕ, 1 ≤ k ∧ ∀ m ≥ k, ∀ n ≥ k, ∀ x ∈ A, |F m x - F n x| ≤ ε

theorem p244_l21 : (∃ f, UniformLimit F f A) ↔ PairControl F A := by
  constructor
  · rintro ⟨f,h⟩ ε p
    obtain ⟨k,q,r⟩ := p241_l60.mp h (ε/2) (by positivity)
    refine ⟨k,q,fun m hm n hn x hx => ?_⟩
    have u := abs_lt.mp (r m hm x hx)
    have v := abs_lt.mp (r n hn x hx)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro h
  have l : ∀ x ∈ A, ∃ y, Lim (p239_l35 F x) y := by
    intro x hx
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε p
    obtain ⟨k,_,r⟩ := h (ε/2) (by positivity)
    refine ⟨k,fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    exact (r m hm n hn x hx).trans_lt (by linarith)
  choose! f hf using l
  refine ⟨f,p241_l60.mpr fun ε p => ?_⟩
  obtain ⟨k,q,r⟩ := h (ε/2) (by positivity)
  refine ⟨k,q,fun m hm x hx => lt_of_le_of_lt ?_ (half_lt_self p)⟩
  exact le_of_tendsto ((hf x hx).const_sub (F m x)).abs
    ((eventually_ge_atTop k).mono fun n hn => r m hm n hn x hx)
abbrev UniformCauchyByValues := @p244_l21

theorem theorem_8_1_10 (b : ∀ n ≥ 1, B (F n) A) :
    (∃ f, B f A ∧ UniformLimit F f A) ↔
      ∀ ε > 0, ∃ k : ℕ, 1 ≤ k ∧ ∀ m ≥ k, ∀ n ≥ k, SupNorm A (F m-F n) ≤ ε := by
  constructor
  · rintro ⟨f,_,h⟩ ε p
    obtain ⟨k,q,r⟩ := p244_l21.mp ⟨f,h⟩ ε p
    exact ⟨k,q,fun m hm n hn =>
      (p242_l53 (bsub (b m (q.trans hm)) (b n (q.trans hn))) p.le).mpr (r m hm n hn)⟩
  intro h
  have t : PairControl F A := by
    intro ε p
    obtain ⟨k,q,r⟩ := h ε p
    exact ⟨k,q,fun m hm n hn =>
      (p242_l53 (bsub (b m (q.trans hm)) (b n (q.trans hn))) p.le).mp (r m hm n hn)⟩
  obtain ⟨f,hf⟩ := p244_l21.mpr t
  exact ⟨f,boundedLimit hf b,hf⟩
abbrev SupremumCauchyCriterion := @theorem_8_1_10

theorem example_8_1_9_a :
    (∀ n : ℕ, 1 ≤ n → ¬ B (fun x => x/n) univ ∧
      SupNorm (Icc 0 1) (fun x => x/n) = 1/n) ∧
    UniformLimit (fun n x => x/n) (fun _ => 0) (Icc 0 1) := by
  have t (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |x/n| ≤ 1/n := by
    rw [abs_of_nonneg (div_nonneg hx.1 (Nat.cast_nonneg n))]
    gcongr; exact hx.2
  refine ⟨fun n p => ⟨?_,peak (right_mem_Icc.mpr zero_le_one) (t n)⟩,
    majorize example_3_1_6_a (Eventually.of_forall fun n x hx => by rw [sub_zero]; exact t n x hx)⟩
  rintro ⟨M,_,m⟩
  have h := (le_abs_self _).trans (m ((M+1)*n) (mem_univ _))
  dsimp only at h
  rw [mul_div_cancel_right₀ _ (by positivity)] at h; linarith
abbrev RestrictedLineNorm := @example_8_1_9_a

theorem example_8_1_9_b :
    (∀ n : ℕ, SupNorm (Icc 0 1) (powers n-tip) = 1) ∧
    ¬ UniformLimit powers tip (Icc 0 1) := by
  refine ⟨fun n => ?_,example_8_1_6_b Ioo_subset_Icc_self⟩
  have h : ∀ x ∈ Icc (0:ℝ) 1, |(powers n-tip) x| ≤ 1 := by
    intro x hx
    by_cases t : x = 1
    · simp [powers,tip,t]
    simp only [Pi.sub_apply,powers,tip,if_neg t,sub_zero,abs_of_nonneg (pow_nonneg hx.1 n)]
    exact pow_le_one₀ hx.1 hx.2
  refine le_antisymm ((p242_l53 (bv h) zero_le_one).mpr h) ?_
  have l : Tendsto (fun x : ℝ => x^n) (𝓝[<] 1) (𝓝 1) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Iio (1:ℝ)) ((tendsto_id : Tendsto id (𝓝 (1:ℝ)) (𝓝 1)).pow n))
  apply le_of_tendsto l
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with x hx hp
  have t := leSup (bv h) (show x ∈ Icc (0:ℝ) 1 from ⟨le_of_lt hp, le_of_lt hx⟩)
  simp only [Pi.sub_apply,powers,tip,if_neg (mem_Iio.mp hx).ne,sub_zero] at t
  exact (le_abs_self _).trans t
abbrev UnattainedPowerError := @example_8_1_9_b

theorem example_8_1_9_c :
    (∀ n ≥ 1, ¬ B (parabola n-id) univ ∧ SupNorm (Icc 0 8) (parabola n-id) = 64/n) ∧
    UniformLimit parabola id (Icc 0 8) := by
  have t (n : ℕ) (p : 1 ≤ n) (x : ℝ) : (parabola n-(id : ℝ → ℝ)) x = x^2/n := by
    simp [(figure_8_1_3 n p x).1]
  have r (n : ℕ) (p : 1 ≤ n) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 8) :
      |(parabola n-(id : ℝ → ℝ)) x| ≤ 64/n := by
    rw [t n p,abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by nlinarith [hx.1,hx.2]) (by positivity)
  refine ⟨fun n p => ⟨?_,?_⟩,majorize (exercise_3_1_4 64)
    ((eventually_ge_atTop 1).mono fun n p => r n p)⟩
  · rintro ⟨M,h,m⟩
    have a := (le_abs_self _).trans (m (M*n+1) (mem_univ _))
    rw [t n p,div_le_iff₀ (by positivity)] at a
    nlinarith [show 0 ≤ M*n by positivity]
  · have z : (parabola n-(id : ℝ → ℝ)) 8 = 64/n := by rw [t n p]; norm_num
    exact (peak (f := parabola n-id) (right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 8))
      (by rw [z]; exact r n p)).trans z
abbrev RestrictedParabolaNorm := @example_8_1_9_c

theorem example_8_1_9_d (n : ℕ) :
    SupNorm univ (wave n) ≤ 1/n ∧ UniformLimit wave (fun _ => 0) univ :=
  ⟨(p242_l53 (bv (fun x _ => (figure_8_1_4 n x).1)) (by positivity)).mpr
    (fun x _ => (figure_8_1_4 n x).1),example_8_1_2_d.2⟩
abbrev UniformWaveNorm := @example_8_1_9_d

abbrev cap : Family := fun n x => x^n*(1-x)
theorem p243_l54 (n : ℕ) (p : 1 ≤ n) (x : ℝ) :
    HasDerivAt (cap n) (x^(n-1)*(n-((n:ℝ)+1)*x)) x := by
  convert ((hasDerivAt_pow n x).mul ((hasDerivAt_id' x).const_sub 1)) using 1
  all_goals first | rfl | (rw [show x^n = x^(n-1)*x by rw [← pow_succ,Nat.sub_add_cancel p]]; ring)
abbrev PowerCapDerivative := @p243_l54

theorem example_8_1_9_e :
    (∀ n : ℕ, 1 ≤ n → let c := (n:ℝ)/(n+1)
      c ∈ Ioo (0:ℝ) 1 ∧ SupNorm (Icc 0 1) (cap n) = cap n c ∧
      cap n c = ((1+1/(n:ℝ))^n)⁻¹*(1/(n+1:ℝ))) ∧
    UniformLimit cap (fun _ => 0) (Icc 0 1) := by
  have H (n : ℕ) (p : 1 ≤ n) :
      let c := (n:ℝ)/(n+1)
      c ∈ Ioo (0:ℝ) 1 ∧ SupNorm (Icc 0 1) (cap n) = cap n c := by
    let c := (n:ℝ)/(n+1)
    have a : 0 < c := by unfold c; positivity
    have b : c < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have q := fun x => p243_l54 n p x
    have v : MonotoneOn (cap n) (Icc 0 c) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (by unfold cap; fun_prop) (fun x _ => (q x).hasDerivWithinAt)
      rw [interior_Icc]
      intro x hx
      exact mul_nonneg (pow_nonneg hx.1.le _) (sub_nonneg.mpr (by
        rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp hx.2.le))
    have w : AntitoneOn (cap n) (Icc c 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (by unfold cap; fun_prop) (fun x _ => (q x).hasDerivWithinAt)
      rw [interior_Icc]
      intro x hx
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (a.trans hx.1).le _) (sub_nonpos.mpr (by
        rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hx.1.le))
    refine ⟨⟨a,b⟩,peak ⟨a.le,b.le⟩ fun x hx => ?_⟩
    rw [abs_of_nonneg (show 0 ≤ cap n x from mul_nonneg (pow_nonneg hx.1 _) (sub_nonneg.mpr hx.2))]
    rcases le_total x c with l|l
    · exact v ⟨hx.1,l⟩ ⟨a.le,le_rfl⟩ l
    exact w ⟨le_rfl,b.le⟩ ⟨l,hx.2⟩ l
  refine ⟨fun n p => ⟨(H n p).1,(H n p).2,?_⟩,?_⟩
  · unfold cap
    rw [← inv_pow,show (1+1/(n:ℝ))⁻¹ = n/(n+1:ℝ) by field_simp]
    congr 1; field_simp; ring
  apply majorize example_3_1_6_a
  filter_upwards [eventually_ge_atTop 1] with n p x hx
  rw [sub_zero]
  have l := leSup (Chapter05.theorem_5_3_2 (f := cap n) (by unfold cap; fun_prop)) hx
  rw [(H n p).2] at l
  apply l.trans
  have u := (H n p).1
  apply (mul_le_of_le_one_left (sub_nonneg.mpr u.2.le) (pow_le_one₀ u.1.le u.2.le)).trans
  field_simp; linarith

abbrev PeakOfPowerCap := @example_8_1_9_e

theorem p243_l61 : Pointwise cap (fun _ => 0) (Icc 0 1) ∧
    Lim (fun n => (eu n)⁻¹) (1/Real.exp 1) ∧ Lim (fun n => SupNorm (Icc 0 1) (cap n)) 0 := by
  have t : Lim (fun n => (eu n)⁻¹) (1/Real.exp 1) := by
    rw [one_div]; exact example_3_3_6.2.2.1.inv₀ (Real.exp_pos _).ne'
  refine ⟨p242_l08 example_8_1_9_e.2,t,?_⟩
  have u := t.mul (example_3_1_6_a.comp (tendsto_add_atTop_nat 1))
  rw [mul_zero] at u
  apply u.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨_,a,b⟩ := example_8_1_9_e.1 n hn
  simpa [eu] using (a.trans b).symm
abbrev PowerCapNormLimit := @p243_l61

end
end Bartle.RealAnalysis.Chapter08
