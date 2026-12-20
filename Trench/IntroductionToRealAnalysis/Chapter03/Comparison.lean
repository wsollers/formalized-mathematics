import Trench.IntroductionToRealAnalysis.Chapter03.Ends

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter
open Lebl.BasicAnalysis1.Chapter04 (DerivativesOn)
open scoped Topology
variable {a x y c M L : ℝ} {f g u : ℝ → ℝ} {s : Set ℝ} {r : Filter ℝ} [r.NeBot]

theorem scaled (E : RightEnd a s r) (h : LocalOn f s) (k : Conv f a r) (c : ℝ) :
    Conv (fun x => c*f x) a r := by
  obtain ⟨L,t⟩ := k
  refine ⟨c*L,(t.const_mul c).congr' ?_⟩
  filter_upwards [E.mem] with x hx using ((h _ E.start _ hx (E.lower x hx)).scale c).2.symm

theorem compare_late (E : RightEnd a s r) (h : LocalOn f s) (i : LocalOn g s)
    (w : ∀ᶠ t in r, |f t| ≤ g t) (k : Conv g a r) : Conv f a r := by
  apply (exercise_3_4_7 E h).mpr
  intro ε t
  obtain ⟨b,hb,B,v⟩ := (exercise_3_4_7 E i).mp k ε t
  obtain ⟨c,hc,C,W⟩ := E.base _ w
  have A : max b c ∈ s := by rcases max_choice b c with z|z <;> rwa [z]
  refine ⟨_,A,B.trans_le (le_max_left _ _),?_⟩
  have p {x y} (hx : x ∈ s) (X : max b c ≤ x) (hy : y ∈ s) (l : x ≤ y) :
      |area f x y| < ε := by
    obtain ⟨l₁,l₂⟩ := max_le_iff.mp X
    exact (p216_l116 (h x hx y hy l) (i x hx y hy l)
      (fun z hz => W z (E.segment.out hx hy hz) (l₂.trans hz.1))).trans_lt
        ((le_abs_self _).trans_lt (v _ hx l₁ _ hy (l₁.trans l)))
  intro x hx X y hy Y
  rcases le_total x y with e|e
  · exact p hx X hy e
  rw [(p188_l49 f x y).1,abs_neg]; exact p hy Y hx e

theorem theorem_3_4_6_a (E : RightEnd a s r) (h : LocalOn f s) (i : LocalOn g s)
    (w : ∀ᶠ t in r, 0 ≤ f t ∧ f t ≤ g t) : Conv g a r → Conv f a r :=
  compare_late E h i (w.mono fun _ e => by rw [abs_of_nonneg e.1]; exact e.2)
abbrev ConvergenceByEventualComparison := @theorem_3_4_6_a -- 166:38-167:27

theorem theorem_3_4_6_b (E : RightEnd a s r) (h : LocalOn f s) (i : LocalOn g s)
    (w : ∀ᶠ t in r, f t ≤ g t) (k : Tendsto (area f a) r atTop) :
    Tendsto (area g a) r atTop := by
  obtain ⟨c,hc,_,W⟩ := E.base _ w
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [E.mem,E.late c hc,k.eventually (eventually_ge_atTop
    (M+area f a c-area g a c))] with x hx e t
  have z := (h c hc x hx e.le).mono (i c hc x hx e.le) (fun y hy =>
    W y (E.segment.out hc hx hy) hy.1)
  rw [h.split E.start hc hx] at t
  rw [i.split E.start hc hx]; linarith
abbrev EscapeByEventualComparison := @theorem_3_4_6_b -- 166:53-167:32

theorem p168_l10 (E : RightEnd a s r) (h : LocalOn f s) (w : ∀ᶠ t in r, 0 ≤ f t) :
    ¬ Conv f a r ↔ Tendsto (area f a) r atTop := by
  refine ⟨fun k => ?_,fun t ⟨L,l⟩ => not_tendsto_nhds_of_tendsto_atTop t L l⟩
  obtain ⟨c,hc,_,W⟩ := E.base _ w
  have A : s ∩ Ici c ∈ r := inter_mem E.mem ((E.late _ hc).mono fun _ z => z.le)
  have H := endpointLaw (area f a) A (by
    rintro x ⟨hx,X⟩
    filter_upwards [E.mem,E.late x hx] with y hy e
    rw [h.split E.start hx hy]
    exact le_add_of_nonneg_right ((h _ hx _ hy e.le).nonneg
      (fun z hz => W z (E.segment.out hx hy hz) (le_trans X hz.1))))
  exact H.2.1 fun b => k ⟨_,(H.1 _).mpr (isLUB_csSup ⟨_,c,⟨hc,mem_Ici.mpr le_rfl⟩,rfl⟩ b)⟩
abbrev EventualPositivityLeavesOnlyPositiveEscape := @p168_l10 -- 168:3-16

theorem p166_l29 (E : RightEnd a s r) (h : LocalOn f s) (w : ∀ᶠ t in r, f t ≤ 0) :
    ¬ Conv f a r ↔ Tendsto (area f a) r atBot := by
  have i : LocalOn (fun x => -f x) s := fun _ X _ Y e => (exercise_5_2_1 (h _ X _ Y e)).1
  refine ⟨fun k => ?_,fun t ⟨L,l⟩ => not_tendsto_nhds_of_tendsto_atBot t L l⟩
  have e : (fun x => -area (fun y => -f y) a x) =ᶠ[r] area f a := by
    filter_upwards [E.mem] with x hx
    rw [(exercise_5_2_1 (h _ E.start _ hx (E.lower x hx))).2,neg_neg]
  have t : ¬ Conv (fun x => -f x) a r := fun ⟨_,t⟩ => k ⟨_,t.neg.congr' e⟩
  exact (tendsto_neg_atTop_atBot.comp
    ((p168_l10 E i (w.mono fun _ hx => neg_nonneg.mpr hx)).mp t)).congr' e
abbrev EventuallyNegativeDivergenceGoesDown := @p166_l29 -- 166:29-37

theorem p172_l15 (E : RightEnd a s r) :
    ¬ Nonoscillatory f r ↔ ∀ c ∈ s, (∃ x ∈ s, c ≤ x ∧ f x < 0) ∧
      ∃ y ∈ s, c ≤ y ∧ 0 < f y := by
  constructor
  · intro h c hc
    have W : ∀ᶠ x in r, x ∈ s ∧ c < x := inter_mem E.mem (E.late c hc)
    constructor
    · by_contra! t
      exact h (.inl (W.mono fun x hx => t x hx.1 hx.2.le))
    by_contra! t
    exact h (.inr (W.mono fun x hx => t x hx.1 hx.2.le))
  intro h k
  rcases k with k|k
  · obtain ⟨c,hc,_,w⟩ := E.base _ k
    obtain ⟨x,hx,e,t⟩ := (h c hc).1
    exact t.not_ge (w _ hx e)
  obtain ⟨c,hc,_,w⟩ := E.base _ k
  obtain ⟨x,hx,e,t⟩ := (h c hc).2
  exact t.not_ge (w _ hx e)
abbrev BothSignsOnEveryFinalSegment := @p172_l15 -- 172:12-16

theorem theorem_3_4_7_a (E : RightEnd a s r) (h : LocalOn f s) (i : LocalOn g s)
    (w : ∀ᶠ t in r, 0 < g t) (p : 0 < M)
    (T : Tendsto (fun x => f x/g x) r (𝓝 M)) :
    (Conv f a r ↔ Conv g a r) ∧ (Tendsto (area f a) r atTop ↔ Tendsto (area g a) r atTop) := by
  have B : ∀ᶠ x in r, M/2*g x < f x ∧ f x < (3*M/2)*g x := by
    filter_upwards [w,T.eventually (lt_mem_nhds (half_lt_self p)),
      T.eventually (gt_mem_nhds (show M < 3*M/2 by linarith))] with x hx l u
    exact ⟨(lt_div_iff₀ hx).mp l,(div_lt_iff₀ hx).mp u⟩
  have N : ∀ᶠ t in r, 0 ≤ f t :=
    (w.and B).mono fun x hx => (mul_pos (half_pos p) hx.1).le.trans hx.2.1.le
  have A : Conv f a r ↔ Conv g a r := by
    constructor
    · intro k
      refine theorem_3_4_6_a E i (g := fun x => (2/M)*f x)
        (fun _ X _ Y e => ((h _ X _ Y e).scale _).1) ?_ (scaled E h k _)
      filter_upwards [w,B] with x hx z
      exact ⟨hx.le,by rw [div_mul_eq_mul_div]; apply (le_div_iff₀ p).mpr; linarith [z.1]⟩
    intro k
    exact theorem_3_4_6_a E h (g := fun t => (3*M/2)*g t)
      (fun _ X _ Y e => ((i _ X _ Y e).scale _).1)
      ((N.and B).mono fun _ l => ⟨l.1,l.2.2.le⟩) (scaled E i k _)
  exact ⟨A,by rw [← p168_l10 E h N,← p168_l10 E i (w.mono fun _ z => z.le),A]⟩
abbrev FinitePositiveRatioComparison := @theorem_3_4_7_a -- 168:30-169:16

theorem theorem_3_4_7_b (E : RightEnd a s r) (h : LocalOn f s) (i : LocalOn g s)
    (w : ∀ᶠ t in r, 0 < g t) (T : Tendsto (fun x => f x/g x) r atTop) :
    Tendsto (area g a) r atTop → Tendsto (area f a) r atTop := by
  apply theorem_3_4_6_b E i h
  filter_upwards [w,T.eventually (eventually_ge_atTop 1)] with x hx e
  simpa using (le_div_iff₀ hx).mp e
abbrev InfiniteRatioDivergence := @theorem_3_4_7_b -- 168:42-169:21

theorem theorem_3_4_7_c (E : RightEnd a s r) (h : LocalOn f s) (i : LocalOn g s)
    (w : ∀ᶠ t in r, 0 < g t ∧ 0 ≤ f t) (T : Tendsto (fun x => f x/g x) r (𝓝 0)) :
    Conv g a r → Conv f a r := by
  apply theorem_3_4_6_a E h i
  filter_upwards [w,T.eventually (gt_mem_nhds zero_lt_one)] with x hx e
  exact ⟨hx.2,by simpa using ((div_lt_iff₀ hx.1).mp e).le⟩
abbrev ZeroRatioConvergence := @theorem_3_4_7_c -- 168:48-169:26

theorem example_3_4_12 (E : RightEnd a s r) (h : LocalOn f s) (w : ∀ x ∈ s, 0 ≤ f x)
    (k : Conv f a r) : Absolute f a s r :=
  ⟨h,compare_late E (local_abs h) h (by
    filter_upwards [E.mem] with x hx; rw [abs_abs,abs_of_nonneg (w x hx)]) k⟩
abbrev NonnegativeConvergenceIsAbsolute := @example_3_4_12 -- 170:43-44

theorem theorem_3_4_9 (E : RightEnd a s r) (h : Absolute f a s r) : Conv f a r :=
  compare_late E h.1 (local_abs h.1) (Eventually.of_forall fun _ => le_rfl) h.2
abbrev AbsoluteImpliesOrdinaryConvergence := @theorem_3_4_9 -- 171:99-172:9

theorem exercise_3_4_16 (E : RightEnd a s r) (h : LocalOn f s) (w : Nonoscillatory f r) :
    Conv f a r ↔ Absolute f a s r := by
  refine ⟨fun t => ⟨h,?_⟩,theorem_3_4_9 E⟩
  rcases w with l|l
  · exact compare_late E (local_abs h) h
      (l.mono fun x hx => by rw [abs_abs,abs_of_nonneg hx]) t
  exact compare_late E (local_abs h) (g := fun x => (-1)*f x)
    (fun _ i _ j e => ((h _ i _ j e).scale _).1)
    (l.mono fun x hx => by rw [abs_abs,abs_of_nonpos hx,neg_one_mul]) (scaled E h t _)
abbrev OneSignTailEquivalence := @exercise_3_4_16 -- 178:10-15

theorem p177_l96 (x y : ℝ) : 2*|x*y| ≤ x^2+y^2 := by
  rw [mul_comm,← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_mul,abs_le]
  constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y)]
abbrev TwoSquaresDominateTheAbsoluteProduct := p177_l96 -- 177:96-97

theorem exercise_3_4_13 (E : RightEnd a s r) (h : LocalOn f s) (i : LocalOn g s)
    (u : Conv (fun x => (f x)^2) a r) (v : Conv (fun x => (g x)^2) a r) :
    Absolute (fun x => f x*g x) a s r := by
  have t : LocalOn (fun x => f x*g x) s := fun _ X _ Y e => (h _ X _ Y e).mul (i _ X _ Y e)
  have K {x y} (X : x ∈ s) (Y : y ∈ s) (e : x ≤ y) :=
    theorem_3_3_1 (h _ X _ Y e).sq (i _ X _ Y e).sq
  obtain ⟨L,U⟩ := u; obtain ⟨M,V⟩ := v
  refine ⟨t,compare_late E (local_abs t) (g := fun x => (f x)^2+(g x)^2)
    (fun _ X _ Y e => (K X Y e).1) (Eventually.of_forall fun x => ?_)
    ⟨L+M,(U.add V).congr' ?_⟩⟩
  · rw [abs_abs]; linarith [p177_l96 (f x) (g x),abs_nonneg (f x*g x)]
  filter_upwards [E.mem] with x hx using (K E.start hx (E.lower _ hx)).2.symm
abbrev ProductOfSquareIntegrableFunctions := @exercise_3_4_13 -- 177:90-97

theorem bounded_factor (E : RightEnd a s r) (h : Absolute f a s r) (i : LocalOn g s)
    (w : ∀ x ∈ s, |g x| ≤ M) : Absolute (fun x => f x*g x) a s r := by
  have t : LocalOn (fun x => f x*g x) s := fun _ X _ Y e => (h.1 _ X _ Y e).mul (i _ X _ Y e)
  refine ⟨t,compare_late E (local_abs t) (g := fun x => M*|f x|)
    (fun _ X _ Y e => ((local_abs h.1 _ X _ Y e).scale M).1) ?_
    (scaled E (local_abs h.1) h.2 M)⟩
  filter_upwards [E.mem] with x hx
  rw [abs_abs,abs_mul,mul_comm M]; exact mul_le_mul_of_nonneg_left (w _ hx) (abs_nonneg _)

theorem exercise_3_4_14 (E : RightEnd a s r) (h : LocalOn f s) (i : LocalOn g s)
    (w : ∀ x ∈ s, |g x| ≤ M) (k : Nonoscillatory f r) (u : ∀ x ∈ s, |area f a x| ≤ L) :
    Absolute (fun x => f x*g x) a s r := by
  apply bounded_factor E _ i w
  apply (exercise_3_4_16 E h k).mp
  rcases k with z|z
  · by_contra n
    obtain ⟨x,hx,l⟩ := ((eventually_mem_set.mpr E.mem).and
      (((p168_l10 E h z).mp n).eventually (eventually_gt_atTop L))).exists
    exact l.not_ge ((le_abs_self _).trans (u _ hx))
  have H : LocalOn (fun t => -f t) s := fun _ X _ Y e => (exercise_5_2_1 (h _ X _ Y e)).1
  have t : Conv (fun t => -f t) a r := by
    by_contra n
    have D := (p168_l10 E H (z.mono fun _ q => neg_nonneg.mpr q)).mp n
    obtain ⟨x,hx,l⟩ := ((eventually_mem_set.mpr E.mem).and
      (D.eventually (eventually_gt_atTop L))).exists
    rw [(exercise_5_2_1 (h _ E.start _ hx (E.lower _ hx))).2] at l
    exact l.not_ge ((neg_le_abs _).trans (u _ hx))
  simpa using scaled E H t (-1)
abbrev BoundedWeightAgainstOneSignTail := @exercise_3_4_14 -- 177:98-105
abbrev p173_l35 := @exercise_3_4_14
abbrev NoDerivativeNeededOnAnEventuallySignedTail := @p173_l35 -- 173:35-38

theorem exercise_3_4_15 (E : RightEnd a s r) (h : Absolute f a s r)
    (p : ∀ x ∈ s, 0 < g x) (w : AntitoneOn g s) :
    ∃ L, Tendsto (area (fun t => f t*g t) a) r (𝓝 L) ∧
      Tendsto (fun x => (L-area (fun t => f t*g t) a x)/g x) r (𝓝 0) := by
  have i : LocalOn g s := fun _ X _ Y e =>
    exercise_5_2_14_b e (w.mono (E.segment.out X Y))
  have k := bounded_factor E h i (M := g a)
    (fun x hx => by rw [abs_of_pos (p _ hx)]; exact w E.start hx (E.lower _ hx))
  obtain ⟨L,t⟩ := theorem_3_4_9 E k
  obtain ⟨M,U⟩ := h.2
  have D := exercise_3_4_6 E k.1 t
  have B := exercise_3_4_6 E (local_abs h.1) U
  refine ⟨L,t,p202_l118 (fun ε H => ?_)⟩
  filter_upwards [E.mem,B.2.eventually (gt_mem_nhds H)] with x hx l
  rw [sub_zero,abs_div,abs_of_pos (p _ hx)]
  apply le_trans _ (le_of_lt l)
  rw [div_le_iff₀ (p _ hx),mul_comm _ (g x)]
  apply le_of_tendsto_of_tendsto (D.1 _ hx).abs ((B.1 _ hx).const_mul (g x))
  filter_upwards [E.mem,E.late x hx] with y hy e
  have A := (local_abs h.1 x hx y hy e.le).scale (g x)
  rw [← A.2]; apply p216_l116 (k.1 _ hx _ hy e.le) A.1
  intro z hz
  have Z := E.segment.out hx hy hz
  rw [abs_mul,abs_of_pos (p z Z),mul_comm]
  exact mul_le_mul_of_nonneg_right (w hx Z hz.1) (abs_nonneg _)
abbrev NormalizedTailForDecreasingWeights := @exercise_3_4_15 -- 177:106-178:9

theorem p177_l107 {b : ℝ} (e : a < b) (h : RI f a b)
    (p : ∀ x ∈ Ico a b, 0 < g x) (w : AntitoneOn g (Ico a b)) :
    ∃ L, AtRight (fun t => f t*g t) a b L ∧
      Tendsto (fun x => (L-area (fun t => f t*g t) a x)/g x) (𝓝[<] b) (𝓝 0) := by
  obtain ⟨L,t,k⟩ := exercise_3_4_15 (finiteEnd e) (p162_l28 e h).2.2 p w
  refine ⟨L,⟨e,fun x hx => ?_,t⟩,k⟩
  exact (corollary_5_2_3 h le_rfl hx.1 hx.2.le).mul
    (exercise_5_2_14_b hx.1 (w.mono (fun _ hy => ⟨hy.1,hy.2.trans_lt hx.2⟩)))
abbrev ProperInputWithADecreasingWeight := @p177_l107 -- 177:106-178:9

end Trench.IntroductionToRealAnalysis.Chapter03
