import Bartle.RealAnalysis.Chapter08.UniformOperations
import Bartle.RealAnalysis.Chapter06.Lacunary
import Bartle.RealAnalysis.Chapter07.Fundamental
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Set Filter Topology Chapter03 Chapter06 Chapter07 MeasureTheory
variable {I : Set ℝ} {F G : Family} {f g : ℝ → ℝ} {a b c x ε : ℝ}

theorem figure_8_2_2 {u v y z : ℝ} (h : |u-v| < ε/3) (k : |v-y| < ε/3)
    (l : |y-z| < ε/3) : |u-z| < ε := by
  rw [abs_lt] at *
  constructor <;> linarith
abbrev ThreeVerticalErrors := @figure_8_2_2

theorem theorem_8_2_2 (h : ∀ n ≥ 1, ContinuousOn (F n) I) (l : UniformLimit F f I) :
    ContinuousOn f I := l.continuousOn ((eventually_ge_atTop 1).mono h).frequently
abbrev UniformContinuityTransfer := @theorem_8_2_2

abbrev partialRough : Family := fun n x => ∑ k ∈ Finset.range n, roughTerm k x
theorem p247_l43 : (∀ n, Differentiable ℝ (partialRough n)) ∧
    UniformLimit partialRough rough univ ∧ Continuous rough ∧ ∀ x, ¬ DifferentiableAt ℝ rough x := by
  refine ⟨fun n => by unfold partialRough roughTerm; fun_prop,?_,p171_l35.2,p171_l33⟩
  apply tendstoUniformlyOn_tsum_nat (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  intro k x _
  rw [roughTerm,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
abbrev SmoothPartialSumsRoughLimit := @p247_l43

lemma secant (o : OrdConnected I) (d : Relative f g I) (u : c ∈ I) (v : x ∈ I) :
    ∃ y ∈ I, f x - f c = g y * (x-c) := by
  have H (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) (p : a < b) :
      ∃ y ∈ I, f b - f a = g y * (b-a) := by
    have s : Icc a b ⊆ I := o.out ha hb
    obtain ⟨y,hy,q⟩ := theorem_6_2_4 (f := f) (D := g) p
      (fun t ht => ((d t (s ht)).mono s).continuousWithinAt)
      (fun t ht => (d t (s (Ioo_subset_Icc_self ht))).hasDerivAt
        (mem_of_superset (Icc_mem_nhds ht.1 ht.2) s))
    exact ⟨y,s (Ioo_subset_Icc_self hy),q⟩
  rcases lt_trichotomy c x with h|h|h
  · exact H c x u v h
  · subst c; exact ⟨x,v,by ring⟩
  obtain ⟨y,hy,q⟩ := H x c v u h
  exact ⟨y,hy,by linarith⟩

theorem p248_l10_counterexample :
    ∃ F G : Family, (∀ n ≥ 1, Relative (F n) (G n) (Ioc 0 1)) ∧
      Lim (fun n => F n 1) 0 ∧ UniformLimit G (fun _ => 0) (Ioc 0 1) ∧
      ¬ B (G 1-G 2) (Ioc 0 1) := by
  refine ⟨fun n x => if n = 1 then Real.log x else 0,
    fun n x => if n = 1 then x⁻¹ else 0,?_,?_,?_,?_⟩
  · intro n _ x hx
    by_cases e : n = 1
    · simpa only [if_pos e] using (Real.hasDerivAt_log hx.1.ne').hasDerivWithinAt (s := Ioc 0 1)
    simpa only [if_neg e] using (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt (s := Ioc 0 1)
  · simp [Lim]
  · exact p241_l60.mpr fun ε p => ⟨2,by decide,fun n hn _ _ => by
      simp [show n ≠ 1 by omega,p]⟩
  rintro ⟨M,p,h⟩
  have t := h (1/(M+1)) ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  norm_num [abs_of_pos (show 0 < M+1 by positivity)] at t
abbrev UnboundedEarlyDerivativeDifference := @p248_l10_counterexample

theorem p248_l10_corrected (o : OrdConnected I) (s : I ⊆ Icc a b) (u : c ∈ I)
    (d : Relative f g I) (w : ∀ y ∈ I, |g y| ≤ ε) :
    B f I ∧ SupNorm I f ≤ |f c|+(b-a)*ε := by
  have p : 0 ≤ ε := (abs_nonneg _).trans (w c u)
  have l := (s u).1.trans (s u).2
  have t (x) (hx : x ∈ I) : |f x| ≤ |f c|+(b-a)*ε := by
    obtain ⟨y,hy,e⟩ := secant o d u hx
    have v : |x-c| ≤ b-a := abs_le.mpr ⟨by linarith [(s hx).1,(s u).2],
      by linarith [(s hx).2,(s u).1]⟩
    rw [show f x = f c + (x-c)*g y by linarith]
    apply (abs_add_le _ _).trans
    rw [abs_mul]; exact add_le_add le_rfl (mul_le_mul v (w y hy) (abs_nonneg _) (sub_nonneg.mpr l))
  exact ⟨bv t,(p242_l53 (bv t) (by positivity)).2 t⟩
abbrev AnchoredDerivativeBound := @p248_l10_corrected

theorem p248_l36 (o : OrdConnected I) (u : c ∈ I) (v : x ∈ I) (r : x ≠ c)
    (d : ∀ n ≥ 1, Relative (F n) (G n) I) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (w : ∀ y ∈ I, |G m y - G n y| ≤ ε) :
    |(F m x-F m c)/(x-c) - (F n x-F n c)/(x-c)| ≤ ε := by
  obtain ⟨y,hy,e⟩ := secant (f := F m-F n) (g := G m-G n) o
    (fun t ht => (d m hm t ht).sub (d n hn t ht)) u v
  simp only [Pi.sub_apply] at e
  rw [← sub_div,show F m x-F m c-(F n x-F n c) = (G m y-G n y)*(x-c) by linarith,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr r)]
  exact w y hy
abbrev UniformSecantDifference := @p248_l36

theorem theorem_8_2_3 (o : OrdConnected I) (bnd : Bornology.IsBounded I)
    (u : c ∈ I) (l : Lim (fun n => F n c) a)
    (d : ∀ n ≥ 1, Relative (F n) (G n) I) (h : UniformLimit G g I) :
    ∃ f, UniformLimit F f I ∧ ContinuousOn f I ∧ Relative f g I := by
  have pair := p244_l21.mp ⟨g,h⟩
  obtain ⟨L,Lh⟩ := bnd.bddBelow
  obtain ⟨U,Uh⟩ := bnd.bddAbove
  have w : I ⊆ Icc L U := fun _ i => ⟨Lh i,Uh i⟩
  have t : L ≤ U := (w u).1.trans (w u).2
  have pf : PairControl F I := by
    intro ε p
    obtain ⟨i,r,s⟩ := pair (ε/(2*(U-L+1))) (by positivity)
    obtain ⟨j,k⟩ := Metric.cauchySeq_iff.mp l.cauchySeq (ε/2) (by positivity)
    refine ⟨max i j,r.trans (le_max_left _ _),fun m hm n hn x hx => ?_⟩
    obtain ⟨mi,mj⟩ := max_le_iff.mp hm
    obtain ⟨ni,nj⟩ := max_le_iff.mp hn
    have v := p248_l10_corrected (f := F m-F n) (g := G m-G n) o w u
      (fun y hy => (d m (r.trans mi) y hy).sub (d n (r.trans ni) y hy)) (s m mi n ni)
    have z := k m mj n nj
    rw [Real.dist_eq] at z
    apply ((leSup v.1 hx).trans v.2).trans
    simp only [Pi.sub_apply]
    have q : (U-L+1)*(ε/(2*(U-L+1))) = ε/2 := by field_simp [show U-L+1 ≠ 0 by linarith]
    linarith [show 0 < ε/(2*(U-L+1)) by positivity]
  obtain ⟨f,hf⟩ := p244_l21.mpr pf
  refine ⟨f,hf,theorem_8_2_2 (fun n p x hx => (d n p x hx).continuousWithinAt) hf,?_⟩
  intro z hz
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨i,hi,si⟩ := pair (ε/4) (by positivity)
  obtain ⟨j,_,sj⟩ := p241_l60.mp h (ε/4) (by positivity)
  let k := max i j
  have hk : 1 ≤ k := hi.trans (le_max_left _ _)
  have q := hasDerivWithinAt_iff_tendsto_slope.mp (d k hk z hz)
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp q (ε/4) (by positivity)] with x hx tx
  have v : |slope f z x - slope (F k) z x| ≤ ε/4 := by
    rw [slope_def_field,slope_def_field]
    apply le_of_tendsto ((((hf.tendsto_at hx.1).sub (hf.tendsto_at hz)).div_const (x-z)).sub_const
      ((F k x-F k z)/(x-z))).abs
    filter_upwards [eventually_ge_atTop i] with m hm
    exact p248_l36 o hz hx.1 hx.2 d (hi.trans hm) hk (si m hm k (le_max_left _ _))
  rw [Real.dist_eq] at tx ⊢
  exact figure_8_2_2 (v.trans_lt (by linarith)) (tx.trans (by linarith))
    ((sj k (le_max_right _ _) z hz).trans (by linarith))
abbrev UniformDerivativeInterchange := @theorem_8_2_3

theorem p249_l16 (l : a < b) (r : R f a b) (s : R g a b)
    (h : ∀ x ∈ Icc a b, |f x-g x| ≤ ε) : |J f a b-J g a b| ≤ ε*(b-a) := by
  have d := (value l r).sub (value l s)
  refine abs_le.mpr ⟨?_,theorem_7_1_4_c l d (example_7_1_3_a ε a b)
    (fun x hx => (abs_le.mp (h x hx)).2)⟩
  rw [← neg_mul]
  exact theorem_7_1_4_c l (example_7_1_3_a (-ε) a b) d (fun x hx => (abs_le.mp (h x hx)).1)
abbrev IntegralErrorByWidth := @p249_l16

theorem p249_l30 {P : Chapter05.Panels} (q : Chapter05.Chain a b P)
    (h : ∀ x ∈ Icc a b, |f x-g x| ≤ ε) : |S f P-S g P| ≤ ε*(b-a) := by
  have m := sMono (f := f) (g := fun x => g x+ε) q fun i hi =>
    sub_le_iff_le_add'.mp (abs_le.mp (h _ (Chapter05.tagIn q hi))).2
  have n := sMono (f := g) (g := fun x => f x+ε) q fun i hi => by
    linarith [(abs_le.mp (h _ (Chapter05.tagIn q hi))).1]
  rw [sAdd g (fun _ => ε),sConst q] at m
  rw [sAdd f (fun _ => ε),sConst q] at n
  exact abs_le.mpr ⟨by linarith,by linarith⟩
abbrev TaggedErrorByWidth := @p249_l30

theorem p249_l49 {P : Chapter05.Panels} {L K : ℝ} (q : Chapter05.Chain a b P)
    (h : ∀ x ∈ Icc a b, |f x-g x| ≤ ε) (r : |S g P-K| < ε) (u : |K-L| < ε) :
    |S f P-L| ≤ ε*(b-a+2) := by
  have v := abs_le.mp (p249_l30 q h)
  rw [abs_lt] at r u
  rw [abs_le]; constructor <;> linarith
abbrev ThreeTaggedIntegralErrors := @p249_l49

theorem theorem_8_2_4 (l : a < b) (r : ∀ n ≥ 1, R (F n) a b)
    (h : UniformLimit F f (Icc a b)) :
    R f a b ∧ Lim (fun n => J (F n) a b) (J f a b) := by
  have q : R f a b := by
    apply (theorem_7_2_3 l).mpr
    intro ε p
    let δ := ε/(4*(b-a))
    obtain ⟨k,t,u⟩ := p241_l60.mp h δ (by unfold δ; positivity)
    have v := value l (r k t)
    have z := example_7_1_3_a δ a b
    refine ⟨_,_,_,_,v.sub z,theorem_7_1_4_b v z,fun x hx => ?_,?_⟩
    · have w := abs_lt.mp (u k le_rfl x hx)
      constructor <;> linarith
    have e : δ*(b-a) = ε/4 := by unfold δ; field_simp [sub_ne_zero.mpr l.ne']
    linarith
  refine ⟨q,definition_3_1_3.mpr fun ε p => ?_⟩
  obtain ⟨k,t,u⟩ := p241_l60.mp h (ε/(2*(b-a))) (by positivity)
  refine ⟨k,t,fun n hn => (p249_l16 l (r n (t.trans hn)) q (fun x hx => (u n hn x hx).le)).trans_lt ?_⟩
  field_simp [sub_ne_zero.mpr l.ne']; linarith
abbrev UniformRiemannInterchange := @theorem_8_2_4

theorem p249_l19 (l : a < b) (r : ∀ n ≥ 1, R (F n) a b)
    (h : UniformLimit F f (Icc a b)) : CauchySeq (fun n => J (F n) a b) :=
  (theorem_8_2_4 l r h).2.cauchySeq
abbrev CauchySequenceOfIntegrals := @p249_l19

theorem theorem_8_2_5 (l : a < b) (r : ∀ n ≥ 1, R (F n) a b)
    (q : R f a b) (h : Pointwise F f (Icc a b)) {M : ℝ} (p : 0 < M)
    (w : ∀ n ≥ 1, ∀ x ∈ Icc a b, |F n x| ≤ M) :
    HasR f a b (J f a b) ∧ Lim (fun n => J (F n) a b) (J f a b) := by
  refine ⟨value l q,intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => M) ?_ ?_ intervalIntegrable_const ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (intervalIntegrable_iff.mp (ii l (r n hn))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le l.le] at hx
    exact (Real.norm_eq_abs _).trans_le (w n hn x (Ioc_subset_Icc_self hx))
  refine Eventually.of_forall fun x hx => ?_
  rw [uIoc_of_le l.le] at hx
  exact h x (Ioc_subset_Icc_self hx)
abbrev BoundedRiemannConvergence := @theorem_8_2_5

end
end Bartle.RealAnalysis.Chapter08
