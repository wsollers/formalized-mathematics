import Trench.IntroductionToRealAnalysis.Chapter03.Fundamental
import Trench.IntroductionToRealAnalysis.Chapter02.Envelopes
import Lebl.BasicAnalysis1.Chapter05.Endpoints
import Lebl.BasicAnalysis1.Chapter05.PowerTest

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open scoped Topology
variable {a b c d L M : ℝ} {f g : ℝ → ℝ} {s : Set ℝ} {l r : Filter ℝ}

abbrev p162_l08 := LocalOn
abbrev LocalRiemann := p162_l08 -- 162:8-9

theorem local_cont (o : s.OrdConnected) (h : ContinuousOn f s) : LocalOn f s :=
  fun _ i _ j e => lemma_5_2_7 e (h.mono (o.out i j))

theorem p162_l10 :
    LocalOn sin univ ∧ LocalOn sqrt (Ici 0) ∧
    let u := fun x : ℝ => 1/(x*(x-1))
    LocalOn u (Iio 0) ∧ LocalOn u (Ioo 0 1) ∧ LocalOn u (Ioi 1) := by
  refine ⟨local_cont ordConnected_univ continuous_sin.continuousOn,
    local_cont ordConnected_Ici continuous_sqrt.continuousOn,?_⟩
  intro u
  have w (s : Set ℝ) (o : s.OrdConnected) (k : ∀ x ∈ s, x ≠ 0 ∧ x ≠ 1) : LocalOn u s :=
    local_cont o (continuousOn_const.div (continuousOn_id.mul (continuousOn_id.sub continuousOn_const))
      fun x hx => mul_ne_zero (k x hx).1 (sub_ne_zero.mpr (k x hx).2))
  exact ⟨w _ ordConnected_Iio (fun x hx => ⟨ne_of_lt hx,ne_of_lt (lt_trans hx zero_lt_one)⟩),
    w _ ordConnected_Ioo (fun x hx => ⟨hx.1.ne',hx.2.ne⟩),
    w _ ordConnected_Ioi (fun x hx => ⟨(zero_lt_one.trans hx).ne',ne_of_gt hx⟩)⟩
abbrev SineRootAndTwoPoleDomains := p162_l10 -- 162:10-17

def definition_3_4_1 := (AtRight,HasTail)
abbrev RightTruncationLimits := definition_3_4_1 -- 162:18-27
def p162_l38 (F : ℝ → ℝ) (r : Filter ℝ) :=
  (¬ ∃ L, Tendsto F r (𝓝 L), Tendsto F r atTop,Tendsto F r atBot)
abbrev DivergenceAndSignedEscape := p162_l38 -- 162:33-53
def definition_3_4_2 := (AtLeft,HasHead)
abbrev LeftTruncationLimits := definition_3_4_2 -- 163:3-12

def definition_3_4_3 (f : ℝ → ℝ) (s : Set ℝ) (l r : Filter ℝ) (c L : ℝ) :=
  c ∈ s ∧ LocalOn f s ∧ ∃ u v, Tendsto (fun x => area f x c) l (𝓝 u) ∧
    Tendsto (area f c) r (𝓝 v) ∧ L = u+v
abbrev SplitLimit := definition_3_4_3 -- 163:13-23

theorem exercise_3_4_1_a (e : a < b) (h : Bd f a b) (j : LocalOn f (Ico a b)) :
    RI f a b ∧ AtRight f a b (area f a b) ∧
      ∀ g, EqOn f g (Ico a b) → Has g a b (area f a b) := by
  obtain ⟨i,t⟩ := p214_l42 e h (fun x hx => j a ⟨le_rfl,e⟩ x hx hx.1)
  refine ⟨i,t,fun g w => ?_⟩
  have z := flat e.le 0 (f := fun x => g x-f x)
    (fun x hx => sub_eq_zero.mpr (w ⟨hx.1.le,hx.2⟩).symm)
  have r := exercise_5_2_2 z.1 i
  have k := p188_l43 r.1 (g := g) (fun _ _ => by ring)
  exact ⟨k.1,by rw [k.2,r.2,z.2,zero_mul,zero_add]⟩
abbrev ArbitraryRightEndpointValue := @exercise_3_4_1_a -- 175:45-56

theorem exercise_3_4_1_b (e : a < b) (h : Bd f a b) (j : LocalOn f (Ioc a b)) :
    RI f a b ∧ AtLeft f a b (area f a b) ∧
      ∀ g, EqOn f g (Ioc a b) → Has g a b (area f a b) := by
  have k : ∀ x ∈ Ioc a b, RI f x b := fun x hx => j x hx b ⟨e,le_rfl⟩ hx.2
  obtain ⟨u,_,w,l,_⟩ := exhaust e
  have i := (lemma_5_2_8 h (u := u) (v := fun _ => b)
    (fun n => ⟨(w n).1.le,((w n).2.1.trans (w n).2.2).le,le_rfl⟩)
    l tendsto_const_nhds (fun n => k _ ⟨(w n).1,((w n).2.1.trans (w n).2.2).le⟩)).1
  refine ⟨i,⟨e,k,((exercise_3_3_15 i (right_mem_Icc.mpr e.le)).1 a
    (left_mem_Icc.mpr e.le)).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Icc_mem_nhdsGT_of_mem ⟨le_rfl,e⟩)))⟩,fun g w => ?_⟩
  have z := flat e.le 0 (f := fun x => g x-f x)
    (fun x hx => sub_eq_zero.mpr (w ⟨hx.1,hx.2.le⟩).symm)
  have r := exercise_5_2_2 z.1 i
  have k := p188_l43 r.1 (g := g) (fun _ _ => by ring)
  exact ⟨k.1,by rw [k.2,r.2,z.2,zero_mul,zero_add]⟩
abbrev ArbitraryLeftEndpointValue := @exercise_3_4_1_b -- 175:57-65

theorem p162_l29 (e : a < b) (h : LocalOn f (Ico a b))
    (k : ∃ M, ∀ x ∈ Ico a b, |f x| ≤ M) :
    AtRight f a b (area f a b) ∧ ∀ g, EqOn f g (Ico a b) → Has g a b (area f a b) := by
  obtain ⟨K,t⟩ := k
  have B : Bd f a b := by
    refine ⟨-max K |f b|,max K |f b|,fun x hx => abs_le.mp ?_⟩
    rcases hx.2.eq_or_lt with rfl|w
    · exact le_max_right _ _
    exact le_max_of_le_left (t x ⟨hx.1,w⟩)
  exact (exercise_3_4_1_a e B h).2
abbrev AHalfOpenBoundSufficesForAllEndpointValues := @p162_l29 -- 162:28-31

theorem p175_l58 (e : a < b) (h : LocalOn f (Ioc a b))
    (k : ∃ M, ∀ x ∈ Ioc a b, |f x| ≤ M) :
    AtLeft f a b (area f a b) ∧ ∀ g, EqOn f g (Ioc a b) → Has g a b (area f a b) := by
  obtain ⟨K,t⟩ := k
  have B : Bd f a b := by
    refine ⟨-max K |f a|,max K |f a|,fun x hx => abs_le.mp ?_⟩
    rcases hx.1.eq_or_lt with rfl|w
    · exact le_max_right _ _
    exact le_max_of_le_left (t x ⟨w,hx.2⟩)
  exact (exercise_3_4_1_b e B h).2
abbrev FillALeftEndpointUsingOnlyAnInteriorBound := @p175_l58 -- 175:57-65

abbrev p167_l65 := @p215_l24
abbrev ShiftFiniteBasePoint := @p167_l65 -- 167:65-168:16
theorem exercise_3_4_2 (i : c ∈ s) (j : d ∈ s) (u : s ∈ l) (v : s ∈ r) :
    SplitLimit f s l r c L ↔ SplitLimit f s l r d L := by
  have W {x y : ℝ} (hy : y ∈ s) (h : SplitLimit f s l r x L) :
      SplitLimit f s l r y L := by
    obtain ⟨hx,k,A,B,t,w,rfl⟩ := h
    exact ⟨hy,k,A+area f x y,B-area f x y,
      (t.add_const _).congr' (by filter_upwards [u] with z hz using (k.split hz hx hy).symm),
      (p215_l24 k hx hy v).1.mp w,by ring⟩
  exact ⟨W j,W i⟩
abbrev SplitPointDoesNotAffectEitherLimit := @exercise_3_4_2 -- 175:66-68
abbrev p163_l24 := @exercise_3_4_2
abbrev IndependenceOfTheInteriorCut := @p163_l24 -- 163:24-26
abbrev p163_l27 := definition_3_1_1
abbrev ProperIntegralByFineSamples := p163_l27 -- 163:27-28

theorem exercise_3_4_3 (i : c ∈ s) (u : s ∈ l) (v : s ∈ r) (h : LocalOn f s) :
    ((a ∈ s ∧ l ≤ 𝓝[Icc a c] a ∧ a ≤ c ∧ Tendsto (area f a) r (𝓝 L)) ∨
     (b ∈ s ∧ r ≤ 𝓝[Icc c b] b ∧ c ≤ b ∧ Tendsto (fun x => area f x b) l (𝓝 L))) →
      SplitLimit f s l r c L := by
  rintro (⟨j,k,e,t⟩|⟨j,k,e,t⟩)
  · exact ⟨i,h,area f a c,L-area f a c,
      ((exercise_3_3_15 (h _ j _ i e) (right_mem_Icc.mpr e)).1 _
        (left_mem_Icc.mpr e)).tendsto.mono_left k,(p215_l24 h j i v).1.mp t,by ring⟩
  exact ⟨i,h,L-area f c b,area f c b,(p215_l24 h i j u).2.mp t,
    ((theorem_5_3_3 (h _ i _ j e)).1 _ (right_mem_Icc.mpr e)).tendsto.mono_left k,by ring⟩
abbrev RegularEndpointCanAlsoBeTruncated := @exercise_3_4_3 -- 176:3-9

-- A common interface for [a,b) at b− and [a,∞) at infinity. The final
-- field supplies actual interval tails, not a choice of cutoff sequence.
structure RightEnd (a : ℝ) (s : Set ℝ) (r : Filter ℝ) : Prop where
  start : a ∈ s
  lower : ∀ x ∈ s, a ≤ x
  segment : s.OrdConnected
  mem : s ∈ r
  late : ∀ x ∈ s, ∀ᶠ y in r, x < y
  base : ∀ t ∈ r, ∃ c ∈ s, a < c ∧ ∀ x ∈ s, c ≤ x → x ∈ t

theorem infEnd (a : ℝ) : RightEnd a (Ici a) atTop := by
  refine ⟨mem_Ici.mpr le_rfl,fun _ hx => hx,ordConnected_Ici,Ici_mem_atTop _,
    fun x _ => eventually_gt_atTop _,fun s k => ?_⟩
  obtain ⟨c,hc⟩ := mem_atTop_sets.mp k
  have z : a < max a c+1 := by linarith [le_max_left a c]
  exact ⟨_,z.le,z,fun x _ hx => hc x (by linarith [le_max_right a c])⟩

theorem finiteEnd (e : a < b) : RightEnd a (Ico a b) (𝓝[<] b) := by
  refine ⟨⟨le_rfl,e⟩,fun x hx => hx.1,ordConnected_Ico,Ico_mem_nhdsLT e,
    fun _ hx => nhdsWithin_le_nhds (lt_mem_nhds hx.2),fun t ht => ?_⟩
  obtain ⟨d,hd,k⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  obtain ⟨c,i,j⟩ := exists_between (max_lt e hd)
  obtain ⟨p,q⟩ := max_lt_iff.mp i
  exact ⟨c,⟨p.le,j⟩,p,fun x hx w => k ⟨q.trans_le w,hx.2⟩⟩

def Conv (f : ℝ → ℝ) (a : ℝ) (r : Filter ℝ) := ∃ L, Tendsto (area f a) r (𝓝 L)
def definition_3_4_8 (f : ℝ → ℝ) (a : ℝ) (s : Set ℝ) (r : Filter ℝ) :=
  LocalOn f s ∧ Conv (fun x => |f x|) a r
abbrev Absolute := definition_3_4_8 -- 170:36-42

theorem p162_l28 (e : a < b) (h : RI f a b) :
    LocalOn f (Ico a b) ∧ Tendsto (area f a) (𝓝[<] b) (𝓝 (area f a b)) ∧
      Absolute f a (Ico a b) (𝓝[<] b) := by
  have W {u : ℝ → ℝ} (i : RI u a b) :
      LocalOn u (Ico a b) ∧ Tendsto (area u a) (𝓝[<] b) (𝓝 (area u a b)) := by
    have k : LocalOn u (Ico a b) := fun _ hx _ hy z => corollary_5_2_3 i hx.1 z hy.2.le
    exact ⟨k,(exercise_3_4_1_a e i.2.1 k).2.1.2.2⟩
  exact ⟨(W h).1,(W h).2,(W h).1,_,(W (exercise_5_2_15 h).1).2⟩
abbrev ProperIntegralsAlsoHaveAbsoluteTruncationLimits := @p162_l28 -- 162:28-31

theorem p176_l11_unbounded (a : ℝ) : ¬ ∃ b, Ici a ⊆ Icc a b := by
  rintro ⟨b,h⟩
  have k := h (show max a b + 1 ∈ Ici a from
    mem_Ici.mpr ((le_max_left _ _).trans (lt_add_one _).le))
  exact (lt_add_one _).not_ge (k.2.trans (le_max_right a b))
abbrev NoFiniteProperIntervalContainsARay := p176_l11_unbounded -- 176:11-13
def p172_l10 (f : ℝ → ℝ) (r : Filter ℝ) :=
  (∀ᶠ t in r, 0 ≤ f t) ∨ (∀ᶠ t in r, f t ≤ 0)
abbrev Nonoscillatory := p172_l10 -- 172:10-17
def p172_l20 (f : ℝ → ℝ) (a : ℝ) (s : Set ℝ) (r : Filter ℝ) :=
  LocalOn f s ∧ Conv f a r ∧ ¬ Conv (fun t => |f t|) a r
abbrev Conditional := p172_l20 -- 172:18-25

variable [r.NeBot]
theorem exercise_3_4_6 (E : RightEnd a s r) (h : LocalOn f s) (w : Tendsto (area f a) r (𝓝 L)) :
    (∀ c ∈ s, Tendsto (area f c) r (𝓝 (L-area f a c))) ∧
    Tendsto (fun x => L-area f a x) r (𝓝 0) :=
  ⟨fun _ i => (p215_l24 h E.start i E.mem).1.mp w,by simpa using w.const_sub L⟩
abbrev ConvergentIntegralHasVanishingRemainder := @exercise_3_4_6 -- 176:84-90

theorem p176_l85 (e : a < b) (h : RI f a b) :
    Tendsto (fun x => area f x b) (𝓝[<] b) (𝓝 0) := by
  have T := (exercise_3_4_6 (finiteEnd e) (p162_l28 e h).1 (p162_l28 e h).2.1).2
  apply T.congr'
  filter_upwards [Ico_mem_nhdsLT e] with x hx
  exact p155_l30_corrected h ⟨hx.1,hx.2.le⟩
abbrev VanishingSuffixForProperIntegrals := @p176_l85 -- 176:84-90

theorem exercise_3_4_7 (E : RightEnd a s r) (h : LocalOn f s) :
    Conv f a r ↔ ∀ ε : ℝ, 0 < ε → ∃ c ∈ s, a < c ∧
      ∀ x ∈ s, c ≤ x → ∀ y ∈ s, c ≤ y → |area f x y| < ε := by
  unfold Conv
  rw [Chapter02.exercise_2_1_38]
  constructor
  · intro k ε t
    obtain ⟨S,i,j⟩ := k ε t
    obtain ⟨c,hc,u,v⟩ := E.base S i
    refine ⟨c,hc,u,fun x hx X y hy Y => ?_⟩
    have H := j y (v y hy Y) x (v x hx X)
    rwa [h.split E.start hx hy,add_sub_cancel_left] at H
  intro k ε t
  obtain ⟨c,hc,_,v⟩ := k ε t
  refine ⟨s ∩ Ioi c,inter_mem E.mem (E.late _ hc),?_⟩
  rintro x ⟨hx,X⟩ y ⟨hy,Y⟩
  rw [h.split E.start hy hx,add_sub_cancel_left]
  exact v _ hy (le_of_lt Y) _ hx (le_of_lt X)
abbrev CauchyTestForAllLateCutoffs := @exercise_3_4_7 -- 176:91-101

theorem theorem_3_4_4 (E : RightEnd a s r) (n : ℕ) (u : ℕ → ℝ → ℝ) (w V : ℕ → ℝ)
    (h : ∀ i < n, LocalOn (u i) s ∧ Tendsto (area (u i) a) r (𝓝 (V i))) :
    let F := fun x => ∑ i ∈ Finset.range n, w i*u i x
    LocalOn F s ∧ Tendsto (area F a) r (𝓝 (∑ i ∈ Finset.range n, w i*V i)) := by
  intro F
  refine ⟨fun x hx y hy e => (theorem_3_3_3 e n w u (fun i hi => (h i hi).1 x hx y hy e)).1,?_⟩
  apply (tendsto_finsetSum (Finset.range n) (fun i hi =>
    (h i (Finset.mem_range.mp hi)).2.const_mul (w i))).congr'
  filter_upwards [E.mem] with x hx
  exact (theorem_3_3_3 (E.lower _ hx) n w u
    (fun i hi => (h i hi).1 _ E.start _ hx (E.lower _ hx))).2.symm
abbrev ImproperFiniteLinearity := @theorem_3_4_4 -- 165:60-95

theorem theorem_3_4_5 (E : RightEnd a s r) (h : LocalOn f s) (w : ∀ x ∈ s, 0 ≤ f x) :
    EndpointLaw (area f a) s r ∧ (Conv f a r ↔ BddAbove (area f a '' s)) := by
  have R := (p215_l63 h E.start E.mem (fun _ i _ j _ z => w _ (E.segment.out i j z))).1
    (fun x hx => (E.late _ hx).mono fun _ i => i.le)
  exact ⟨R,⟨by rintro ⟨L,t⟩; exact ⟨L,((R.1 _).mp t).1⟩,fun k =>
    ⟨_,(R.1 _).mpr (isLUB_csSup ⟨_,a,E.start,rfl⟩ k)⟩⟩⟩
abbrev PositivePrimitiveSupremumOrEscape := @theorem_3_4_5 -- 166:5-26

theorem local_abs (h : LocalOn f s) : LocalOn (fun x => |f x|) s :=
  fun _ i _ j e => (exercise_5_2_15 (h _ i _ j e)).1

theorem exercise_3_4_30 (E : RightEnd a s r) (h : ContinuousOn f s) (i : LocalOn g s)
    {ρ : ℝ} (p : 0 < ρ) (w : ∀ x ∈ s, ρ ≤ f x) (q : 0 < M)
    (k : ∀ c ∈ s, ∃ x ∈ s, ∃ y ∈ s, c < x ∧ x < y ∧
      ((∀ t ∈ Icc x y, 0 ≤ g t) ∨ (∀ t ∈ Icc x y, g t ≤ 0)) ∧
      M ≤ area (fun t => |g t|) x y) :
    ¬ Conv (fun t => f t*g t) a r := by
  intro l
  have u := local_cont E.segment h
  have v : LocalOn (fun t => f t*g t) s := fun _ X _ Y e => (u _ X _ Y e).mul (i _ X _ Y e)
  obtain ⟨c,hc,_,H⟩ := (exercise_3_4_7 E v).mp l _ (mul_pos p q)
  obtain ⟨x,hx,y,hy,X,Y,Z,A⟩ := k c hc
  have t := H x hx X.le y hy (X.trans Y).le
  obtain ⟨z,hz,B⟩ := theorem_3_3_7 (h.mono (E.segment.out hx hy))
    (local_abs i _ hx _ hy Y.le) (fun _ _ => abs_nonneg _)
  have D := mul_le_mul (w z (E.segment.out hx hy hz)) A q.le
    (p.le.trans (w z (E.segment.out hx hy hz)))
  rw [← B] at D
  rcases Z with Z|Z
  · rw [(p188_l43 (v _ hx _ hy Y.le) (g := fun t => f t*|g t|)
      (fun t ht => by dsimp only; rw [abs_of_nonneg (Z _ ht)])).2] at D
    exact t.not_ge (D.trans (le_abs_self _))
  have N := exercise_5_2_1 (v _ hx _ hy Y.le)
  rw [(p188_l43 N.1 (g := fun t => f t*|g t|)
    (fun t ht => by dsimp only; rw [abs_of_nonpos (Z _ ht),mul_neg])).2,N.2] at D
  exact t.not_ge (D.trans (neg_le_abs _))
abbrev FixedMassOnArbitrarilyLateSignIntervals := @exercise_3_4_30 -- 181:32-39

end Trench.IntroductionToRealAnalysis.Chapter03
