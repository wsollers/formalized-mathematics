import Lebl.BasicAnalysis1.Chapter03.UniformExercises
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter03
open Filter Set Real
open scoped Topology
variable {S A B : Set ℝ} {f g h : ℝ → ℝ} {c L M : ℝ}

inductive EndPoint where
  | finite (x : ℝ)
  | plus
  | minus

def target : EndPoint → Filter ℝ
  | .finite x => 𝓝 x
  | .plus => atTop
  | .minus => atBot
def allowed (S : Set ℝ) : EndPoint → Set ℝ
  | .finite x => S \ {x}
  | .plus | .minus => S
abbrev approach (S : Set ℝ) (a : EndPoint) := target a ⊓ 𝓟 (allowed S a)
abbrev active (S : Set ℝ) (a : EndPoint) := (approach S a).NeBot
abbrev TailTop (S : Set ℝ) := (atTop : Filter ℝ) ⊓ 𝓟 S
abbrev TailBot (S : Set ℝ) := (atBot : Filter ℝ) ⊓ 𝓟 S

theorem definition_3_5_1 (S : Set ℝ) :
    (active S .plus ↔ ∀ M, ∃ x ∈ S, M ≤ x) ∧ (active S .minus ↔ ∀ M, ∃ x ∈ S, x ≤ M) := by
  constructor
  · change (TailTop S).NeBot ↔ _
    constructor
    · intro u M
      haveI := u
      obtain ⟨x,l,k⟩ := ((show ∀ᶠ x in TailTop S, M ≤ x from
        (eventually_ge_atTop M).filter_mono inf_le_left).and
        (eventually_inf_principal.mpr (Eventually.of_forall fun _ hx => hx : ∀ᶠ x in atTop, x ∈ S → x ∈ S))).exists
      exact ⟨x,k,l⟩
    · intro h
      refine ⟨fun eq => ?_⟩
      have w : ∀ᶠ _ in TailTop S, False := by simp [eq]
      obtain ⟨M,k⟩ := eventually_atTop.mp (eventually_inf_principal.mp w)
      obtain ⟨x,m,l⟩ := h M
      exact k x l m
  · change (TailBot S).NeBot ↔ _
    constructor
    · intro u M
      haveI := u
      obtain ⟨x,l,k⟩ := ((show ∀ᶠ x in TailBot S, x ≤ M from
        (eventually_le_atBot M).filter_mono inf_le_left).and
        (eventually_inf_principal.mpr (Eventually.of_forall fun _ hx => hx : ∀ᶠ x in atBot, x ∈ S → x ∈ S))).exists
      exact ⟨x,k,l⟩
    · intro h
      refine ⟨fun eq => ?_⟩
      have w : ∀ᶠ _ in TailBot S, False := by simp [eq]
      obtain ⟨M,k⟩ := eventually_atBot.mp (eventually_inf_principal.mp w)
      obtain ⟨x,m,l⟩ := h M
      exact k x l m
abbrev InfiniteAccumulation := definition_3_5_1
theorem p145_l14 (_ : active S .plus) : Tendsto f (TailTop S) (𝓝 L) ↔
    ∀ ε : ℝ, 0 < ε → ∃ M, ∀ x, M ≤ x → x ∈ S → |f x-L| < ε := by
  simp only [Metric.tendsto_nhds,TailTop,eventually_inf_principal,eventually_atTop,Real.dist_eq]
abbrev UpperTailLimit := @p145_l14
theorem p145_l27 (_ : active S .minus) : Tendsto f (TailBot S) (𝓝 L) ↔
    ∀ ε : ℝ, 0 < ε → ∃ M, ∀ x, x ≤ M → x ∈ S → |f x-L| < ε := by
  simp only [Metric.tendsto_nhds,TailBot,eventually_inf_principal,eventually_atBot,Real.dist_eq]
abbrev LowerTailLimit := @p145_l27
theorem proposition_3_5_2 {a : EndPoint} (k : active S a)
    (u : Tendsto f (approach S a) (𝓝 L)) (v : Tendsto f (approach S a) (𝓝 M)) : L = M := by
  haveI : (approach S a).NeBot := k
  exact tendsto_nhds_unique u v
abbrev TailUniqueness := @proposition_3_5_2

theorem example_3_5_3 : Tendsto (fun x : ℝ => 1/(|x|+1)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => 1/(|x|+1)) atBot (𝓝 0) := by
  have h {l : Filter ℝ} (t : Tendsto (fun x : ℝ => |x|) l atTop) :
      Tendsto (fun x : ℝ => 1/(|x|+1)) l (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (g := fun x : ℝ => |x|+1) (fun x => le_add_of_nonneg_right zero_le_one) t)
  exact ⟨h (tendsto_atTop_mono le_abs_self tendsto_id),
    h (tendsto_atTop_mono neg_le_abs tendsto_neg_atBot_atTop)⟩
abbrev BothTailsDecay := example_3_5_3
theorem example_3_5_4 :
    (∀ n : ℕ, sin (π*(2*(n:ℝ)+1/2)) = 1 ∧ sin (π*(2*(n:ℝ)+3/2)) = -1) ∧
    ¬∃ L, Tendsto (fun x => sin (π*x)) atTop (𝓝 L) := by
  have q (n : ℕ) : sin (π*(2*(n:ℝ)+1/2)) = 1 ∧ sin (π*(2*(n:ℝ)+3/2)) = -1 := by
    rw [show π*(2*(n:ℝ)+1/2) = π/2+n*(2*π) by ring,
      show π*(2*(n:ℝ)+3/2) = π/2+π+n*(2*π) by ring, sin_add_nat_mul_two_pi,
      sin_add_nat_mul_two_pi,sin_add_pi,sin_pi_div_two]
    exact ⟨rfl,rfl⟩
  refine ⟨q,?_⟩
  rintro ⟨L,t⟩
  obtain ⟨B,k⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp t 1 zero_lt_one)
  obtain ⟨n,w⟩ := exists_nat_gt |B|
  have l := k (2*(n:ℝ)+1/2) (by linarith [le_abs_self B,abs_nonneg B])
  have r := k (2*(n:ℝ)+3/2) (by linarith [le_abs_self B,abs_nonneg B])
  rw [Real.dist_eq,(q n).1,abs_lt] at l
  rw [Real.dist_eq,(q n).2,abs_lt] at r
  linarith
abbrev SineTailOscillation := example_3_5_4
theorem p146_l03 : Tendsto (fun n : ℕ => sin (π*n)) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' (Eventually.of_forall fun n => by dsimp only; rw [mul_comm,sin_nat_mul_pi])
abbrev IntegerSineTrace := p146_l03

theorem seqApproach {a : EndPoint} {l : Filter ℝ} :
    Tendsto f (approach S a) l ↔ ∀ u : ℕ → ℝ, (∀ n, u n ∈ allowed S a) →
      Tendsto u atTop (target a) → Tendsto (f ∘ u) atTop l := by
  haveI : (target a).IsCountablyGenerated := by cases a <;> simp only [target] <;> infer_instance
  constructor
  · intro t u m h
    exact t.comp (tendsto_inf.mpr ⟨h,tendsto_principal.mpr (Eventually.of_forall m)⟩)
  intro k
  refine tendsto_iff_seq_tendsto.mpr fun u t => ?_
  obtain ⟨w,v⟩ := tendsto_inf.mp t
  obtain ⟨N,m⟩ := eventually_atTop.mp (tendsto_principal.mp v)
  exact (tendsto_add_atTop_iff_nat N).mp
    (k (fun i => u (i+N)) (fun i => m _ (by omega)) (w.comp (tendsto_add_atTop_nat N)))
theorem lemma_3_5_5 (_ : active S .plus) : Tendsto f (TailTop S) (𝓝 L) ↔
    ∀ u : ℕ → ℝ, (∀ n, u n ∈ S) → Tendsto u atTop atTop →
      Tendsto (f ∘ u) atTop (𝓝 L) := seqApproach (a := .plus)
abbrev UpperTailBySequences := @lemma_3_5_5
theorem p146_l34 (_ : active S .minus) : Tendsto f (TailBot S) (𝓝 L) ↔
    ∀ u : ℕ → ℝ, (∀ n, u n ∈ S) → Tendsto u atTop atBot →
      Tendsto (f ∘ u) atTop (𝓝 L) := seqApproach (a := .minus)
abbrev LowerTailBySequences := @p146_l34

theorem p146_l68 {a : EndPoint} (k : active S a) (u : Tendsto f (approach S a) (𝓝 L))
    (v : Tendsto g (approach S a) (𝓝 M)) :
    ((∀ x ∈ allowed S a, f x ≤ g x) → L ≤ M) ∧
    (∀ b c, (∀ x ∈ allowed S a, f x ∈ Icc b c) → L ∈ Icc b c) ∧
    (L = M → (∀ x ∈ allowed S a, f x ≤ h x ∧ h x ≤ g x) → Tendsto h (approach S a) (𝓝 L)) ∧
    Tendsto (f+g) (approach S a) (𝓝 (L+M)) ∧ Tendsto (f-g) (approach S a) (𝓝 (L-M)) ∧
    Tendsto (f*g) (approach S a) (𝓝 (L*M)) ∧
    (M ≠ 0 → (∀ x ∈ allowed S a, g x ≠ 0) → Tendsto (f/g) (approach S a) (𝓝 (L/M))) ∧
    Tendsto (fun x => |f x|) (approach S a) (𝓝 |L|) := by
  haveI : (approach S a).NeBot := k
  have m : ∀ᶠ x in approach S a, x ∈ allowed S a :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  refine ⟨fun w => le_of_tendsto_of_tendsto u v (m.mono w),
    fun _ _ w => isClosed_Icc.mem_of_tendsto u (m.mono w),?_,u.add v,u.sub v,u.mul v,
    fun e _ => u.div v e,u.abs⟩
  rintro rfl w
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' u v (m.mono fun x hx => (w x hx).1)
    (m.mono fun x hx => (w x hx).2)
abbrev ExtendedSourceLaws := @p146_l68
theorem strictTop {l : Filter ℝ} : Tendsto f l atTop ↔ ∀ b, ∀ᶠ x in l, b < f x :=
  ⟨fun t b => t.eventually (eventually_gt_atTop b),
   fun t => tendsto_atTop.mpr fun b => (t b).mono fun _ h => h.le⟩
theorem strictBot {l : Filter ℝ} : Tendsto f l atBot ↔ ∀ b, ∀ᶠ x in l, f x < b :=
  ⟨fun t b => t.eventually (eventually_lt_atBot b),
   fun t => tendsto_atBot.mpr fun b => (t b).mono fun _ h => h.le⟩
theorem definition_3_5_6 (_ : active S .plus) : Tendsto f (TailTop S) atTop ↔
    ∀ b, ∃ M, ∀ x, M ≤ x → x ∈ S → b < f x := by
  simp only [strictTop,TailTop,eventually_inf_principal,eventually_atTop]
abbrev EscapeToPositiveInfinity := @definition_3_5_6
theorem example_3_5_7 : Tendsto (fun x : ℝ => (1+x^2)/(1+x)) atTop atTop ∧
    ∀ b x : ℝ, max (2*b+1) 1 ≤ x → b < x/2 ∧ x/2 ≤ (1+x^2)/(1+x) := by
  have k (b x : ℝ) (e : max (2*b+1) 1 ≤ x) : b < x/2 ∧ x/2 ≤ (1+x^2)/(1+x) := by
    obtain ⟨l,r⟩ := max_le_iff.mp e
    exact ⟨by linarith,(le_div_iff₀ (by linarith : 0 < 1+x)).mpr (by nlinarith)⟩
  exact ⟨strictTop.mpr fun b => eventually_atTop.mpr ⟨_,fun x hx => (k b x hx).1.trans_le
    (k b x hx).2⟩,k⟩
abbrev RationalGrowth := example_3_5_7

theorem proposition_3_5_8 {a b d : EndPoint} (_ : active A a) (_ : active B b)
    (m : MapsTo f A B) (u : Tendsto f (approach A a) (target b))
    (v : Tendsto g (approach B b) (target d))
    (eq : ∀ x ∈ B, b = .finite x → d = .finite (g x)) :
    Tendsto (g ∘ f) (approach A a) (target d) := by
  apply tendsto_def.mpr
  intro U hU
  have w := u.eventually (eventually_inf_principal.mp (v.eventually_mem hU))
  have s : ∀ᶠ x in approach A a, x ∈ A := by
    apply eventually_inf_principal.mpr
    exact Eventually.of_forall fun _ hx => by cases a; exact hx.1; exact hx; exact hx
  filter_upwards [w,s] with x hx k
  have r := m k
  cases b with
  | plus => exact hx r
  | minus => exact hx r
  | finite y =>
    by_cases e : f x = y
    · subst y
      rw [eq _ r rfl] at hU
      change g (f x) ∈ U
      exact mem_of_mem_nhds (show U ∈ 𝓝 (g (f x)) from hU)
    exact hx ⟨r,e⟩
abbrev ComposeExtendedLimits := @proposition_3_5_8
abbrev p147_l45 := exercise_3_1_14
abbrev CenterCompatibilityNeeded := p147_l45
theorem example_3_5_9 : Tendsto (fun x : ℝ => -(x^2)+x) atTop atBot ∧
    Tendsto exp atBot (𝓝 0) ∧ Tendsto (fun x => exp (-(x^2)+x)) atTop (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => -(x^2)+x) atTop atBot := by
    refine tendsto_atBot.mpr fun b => eventually_atTop.mpr ⟨max 2 (-b),fun x hx => ?_⟩
    nlinarith [(max_le_iff.mp hx).1,(max_le_iff.mp hx).2]
  exact ⟨t,tendsto_exp_atBot,tendsto_exp_atBot.comp t⟩
abbrev QuadraticExponentialDecay := example_3_5_9
abbrev exercise_3_5_1 := @proposition_3_5_2
abbrev ProveUniquenessAtInfinity := @exercise_3_5_1
theorem exercise_3_5_2 : SideLimit .right (Ioc 0 1) (f ∘ invFun) 0 L ↔
    Tendsto f (TailTop (Ici 1)) (𝓝 L) := by
  have m : Cluster (Ioc 0 1 ∩ Ioi 0) 0 := clusterMono (A := Ioo 0 1)
    (fun _ h => ⟨⟨h.1,h.2.le⟩,h.1⟩) (p113_l20.mpr ⟨le_rfl,zero_le_one⟩)
  have k : active (Ici 1) .plus := (definition_3_5_1 _).1.mpr fun b =>
    ⟨max 1 b,mem_Ici.mpr (le_max_left ..),le_max_right ..⟩
  change (Cluster (Ioc 0 1 ∩ Ioi 0) 0 ∧ Limit (Ioc 0 1 ∩ Ioi 0) (f ∘ invFun) 0 L) ↔ _
  rw [and_iff_right m,definition_3_1_3 m,p145_l14 k]
  constructor
  · intro h ε e
    obtain ⟨δ,d,v⟩ := h ε e
    refine ⟨1/δ+1,fun x l r => ?_⟩
    have p := zero_lt_one.trans_le (show 1 ≤ x from r)
    have a := one_div_pos.mpr p
    have w : 1/x < δ := (div_lt_iff₀ p).mpr (by
      have t := (div_lt_iff₀ d).mp (by linarith : 1/δ < x)
      linarith)
    simpa [invFun,Function.comp_def,one_div] using v (x := 1/x)
      ⟨⟨⟨a,(div_le_iff₀ p).mpr (by simpa using (show 1 ≤ x from r))⟩,a⟩,a.ne'⟩
      (by simpa [abs_of_pos a,abs_of_pos p] using w)
  · intro h ε e
    obtain ⟨M,v⟩ := h ε e
    let B := max 1 M
    have p := zero_lt_one.trans_le (show 1 ≤ B from le_max_left ..)
    refine ⟨1/B,one_div_pos.mpr p,fun x hx r => ?_⟩
    have a := hx.1.1.1
    rw [sub_zero,abs_of_pos a] at r
    have t : B ≤ 1/x := (le_div_iff₀ a).mpr (by linarith [(lt_div_iff₀ p).mp r])
    exact v _ ((le_max_right ..).trans t) ((le_max_left ..).trans t)
abbrev ReciprocalTailTransfer := @exercise_3_5_2
abbrev exercise_3_5_3 := @proposition_3_5_8
abbrev ProveExtendedComposition := @exercise_3_5_3
theorem exercise_3_5_4 (h : Tendsto f atTop atTop) : ¬∃ L, Tendsto f atTop (𝓝 L) := by
  rintro ⟨L,t⟩
  obtain ⟨x,l,r⟩ := ((h.eventually (eventually_gt_atTop (L+1))).and
    (t.eventually (gt_mem_nhds (lt_add_of_pos_right L zero_lt_one)))).exists
  exact l.not_ge r.le
abbrev InfiniteNotFinite := @exercise_3_5_4

theorem punctEventually (p : ℝ → Prop) : (∀ᶠ x in punct S c, p x) ↔
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S \ {c}, |x-c| < δ → p x := by
  change {x | p x} ∈ 𝓝[S \ {c}] c ↔ _
  rw [Metric.mem_nhdsWithin_iff]
  exact exists_congr fun δ => and_congr_right fun _ =>
    ⟨fun h x m k => h ⟨by rwa [Metric.mem_ball,Real.dist_eq],m⟩,
     fun h x m => h x m.2 (by simpa [Metric.mem_ball,Real.dist_eq] using m.1)⟩
theorem exercise_3_5_5 (S : Set ℝ) (c : ℝ) (f : ℝ → ℝ) :
    (active S .plus → (Tendsto f (TailTop S) atBot ↔ ∀ b, ∃ M, ∀ x, M ≤ x → x ∈ S → f x < b)) ∧
    (active S .minus → (Tendsto f (TailBot S) atBot ↔ ∀ b, ∃ M, ∀ x, x ≤ M → x ∈ S → f x < b)) ∧
    (Cluster S c → (Tendsto f (punct S c) atBot ↔ ∀ b, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ S \ {c}, |x-c| < δ → f x < b)) ∧
    (active S .minus → (Tendsto f (TailBot S) atTop ↔ ∀ b, ∃ M, ∀ x, x ≤ M → x ∈ S → b < f x)) ∧
    (Cluster S c → (Tendsto f (punct S c) atTop ↔ ∀ b, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ S \ {c}, |x-c| < δ → b < f x)) := by
  simp [strictTop,strictBot,punctEventually,TailBot,TailTop,eventually_inf_principal,
    eventually_atTop,eventually_atBot]
abbrev FiveInfiniteLimitDefinitions := exercise_3_5_5
theorem exercise_3_5_6_a {p : Polynomial ℝ} (m : p.Monic) (d : 0 < p.natDegree)
    (e : Even p.natDegree) : Tendsto p.eval atTop atTop ∧ Tendsto p.eval atBot atTop :=
  ⟨monicRight m d,monicEvenLeft m e d⟩
abbrev EvenMonicTails := @exercise_3_5_6_a
theorem exercise_3_5_6_b {p : Polynomial ℝ} (m : p.Monic) (e : Odd p.natDegree) :
    Tendsto p.eval atTop atTop ∧ Tendsto p.eval atBot atBot := ⟨monicRight m e.pos,p135_l25 m e⟩
abbrev OddMonicTails := @exercise_3_5_6_b
theorem exercise_3_5_7 (u : ℕ → ℝ) (e : ∀ n, f (Chapter02.idx n) = u n) :
    Tendsto u atTop (𝓝 L) ↔ Tendsto f (TailTop (range Chapter02.idx)) (𝓝 L) := by
  have t : Tendsto Chapter02.idx atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  constructor
  · intro h
    apply tendsto_def.mpr
    intro U k
    obtain ⟨N,v⟩ := eventually_atTop.mp (h.eventually_mem k)
    apply eventually_inf_principal.mpr
    apply eventually_atTop.mpr
    refine ⟨Chapter02.idx N,?_⟩
    rintro _ h ⟨n,rfl⟩
    rw [e]
    apply v
    unfold Chapter02.idx at h
    exact_mod_cast (le_of_add_le_add_right h)
  · intro h
    exact (h.comp (tendsto_inf.mpr ⟨t,tendsto_principal.mpr
      (Eventually.of_forall fun i => mem_range_self i)⟩)).congr' (Eventually.of_forall e)
abbrev SequenceAsPositiveIntegerFunction := @exercise_3_5_7
theorem exercise_3_5_8 {a : EndPoint} (_ : active S a) (l : Filter ℝ)
    (_ : l = atTop ∨ l = atBot) : Tendsto f (approach S a) l ↔
    ∀ u : ℕ → ℝ, (∀ n, u n ∈ allowed S a) → Tendsto u atTop (target a) →
      Tendsto (f ∘ u) atTop l := seqApproach
abbrev InfiniteTargetsBySequences := @exercise_3_5_8

end Lebl.BasicAnalysis1.Chapter03
