import Trench.IntroductionToRealAnalysis.Chapter02.Limits
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! §2.1. Either orientation and either infinite endpoint are allowed. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Filter Topology Lebl.BasicAnalysis1.Chapter03
variable {f g : ℝ → ℝ} {F : Filter ℝ} {D : Set ℝ} {c : ℝ}

-- @53:25-35 WeakAndStrictDirections
abbrev p053_l25 := definition_3_6_1

-- @53:36-54:13 FourMonotoneExamples
theorem example_2_1_16 :
    let u := fun x : ℝ => if x < 1 then x else 2
    MonotoneOn u (Icc 0 2) ∧ AntitoneOn (-u) (Icc 0 2) ∧
    StrictMonoOn (fun x : ℝ => x^2) (Ici 0) ∧ StrictAnti (fun x : ℝ => -(x^3)) := by
  dsimp only
  have h : MonotoneOn (fun x : ℝ => if x < 1 then x else 2) (Icc 0 2) := by
    intro x _ y _ e; dsimp; split_ifs <;> linarith
  exact ⟨h,fun _ a _ b e => neg_le_neg (h a b e),
    fun x hx y _ e => by dsimp; nlinarith [show 0 ≤ x from hx],
    fun _ _ e => neg_lt_neg ((show Odd 3 from by decide).strictMono_pow e)⟩

def AtEnds (D : Set ℝ) (A B : Filter ℝ) :=
  D ∈ A ∧ D ∈ B ∧ ∀ y ∈ D, (∀ᶠ x in A, x ≤ y) ∧ (∀ᶠ x in B, y ≤ x)

-- @55:5-15 IncreasingEndpointExtrema
theorem theorem_2_1_9_a {A B : Filter ℝ} [A.NeBot] [B.NeBot] (h : AtEnds D A B)
    (m : MonotoneOn f D) : infAlong f D A ∧ supAlong f D B :=
  ⟨lowerApproach h.1 fun y hy => ((h.2.2 y hy).1.and h.1).mono fun _ w => m w.2 hy w.1,
   upperApproach h.2.1 fun y hy => ((h.2.2 y hy).2.and h.2.1).mono fun _ w => m hy w.2 w.1⟩

-- @55:16-19 DecreasingEndpointExtrema
theorem theorem_2_1_9_b {A B : Filter ℝ} [A.NeBot] [B.NeBot] (h : AtEnds D A B)
    (m : AntitoneOn f D) : supAlong f D A ∧ infAlong f D B :=
  ⟨upperApproach h.1 fun y hy => ((h.2.2 y hy).1.and h.1).mono fun _ w => m w.2 hy w.1,
   lowerApproach h.2.1 fun y hy => ((h.2.2 y hy).2.and h.2.1).mono fun _ w => m hy w.2 w.1⟩

theorem inside (h : D ∈ 𝓝 c) (m : MonotoneOn f D) :
    ∃ l r, Tendsto f (𝓝[<] c) (𝓝 l) ∧ Tendsto f (𝓝[>] c) (𝓝 r) ∧ l ≤ f c ∧ f c ≤ r := by
  have l : D ∩ Iio c ∈ 𝓝[<] c := inter_mem (mem_nhdsWithin_of_mem_nhds h) self_mem_nhdsWithin
  have r : D ∩ Ioi c ∈ 𝓝[>] c := inter_mem (mem_nhdsWithin_of_mem_nhds h) self_mem_nhdsWithin
  have p : BddAbove (f '' (D ∩ Iio c)) := by
    refine ⟨f c,?_⟩; rintro _ ⟨x,hx,rfl⟩; exact m hx.1 (mem_of_mem_nhds h) (le_of_lt hx.2)
  have q : BddBelow (f '' (D ∩ Ioi c)) := by
    refine ⟨f c,?_⟩; rintro _ ⟨x,hx,rfl⟩; exact m (mem_of_mem_nhds h) hx.1 (le_of_lt hx.2)
  have L : supAlong f (D ∩ Iio c) (𝓝[<] c) := by
    apply upperApproach l
    intro y hy
    filter_upwards [l,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show y < c from hy.2))]
      with x hx e using m hy.1 hx.1 (le_of_lt e)
  have R : infAlong f (D ∩ Ioi c) (𝓝[>] c) := by
    apply lowerApproach r
    intro y hy
    filter_upwards [r,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show c < y from hy.2))]
      with x hx e using m hx.1 hy.1 (le_of_lt e)
  refine ⟨_,_,L.1 p,R.1 q,le_of_tendsto (L.1 p) ?_,ge_of_tendsto (R.1 q) ?_⟩
  · filter_upwards [l] with x hx using m hx.1 (mem_of_mem_nhds h) (le_of_lt hx.2)
  · filter_upwards [r] with x hx using m (mem_of_mem_nhds h) hx.1 (le_of_lt hx.2)

-- @55:20-24 FiniteInteriorTracesInBothOrders
theorem theorem_2_1_9_c (h : D ∈ 𝓝 c) (m : MonotoneOn f D ∨ AntitoneOn f D) :
    ∃ l r, Tendsto f (𝓝[<] c) (𝓝 l) ∧ Tendsto f (𝓝[>] c) (𝓝 r) ∧
      (MonotoneOn f D → l ≤ f c ∧ f c ≤ r) ∧ (AntitoneOn f D → r ≤ f c ∧ f c ≤ l) := by
  have aux : ∃ l r, Tendsto f (𝓝[<] c) (𝓝 l) ∧ Tendsto f (𝓝[>] c) (𝓝 r) := by
    rcases m with m|m
    · obtain ⟨l,r,u,v,_⟩ := inside h m; exact ⟨l,r,u,v⟩
    · obtain ⟨l,r,u,v,_⟩ := inside h (p149_l15.2.mp m)
      exact ⟨-l,-r,by simpa using u.neg,by simpa using v.neg⟩
  obtain ⟨l,r,u,v⟩ := aux
  have a : ∀ᶠ x in 𝓝[<] c, x ∈ D ∧ x < c :=
    inter_mem (mem_nhdsWithin_of_mem_nhds h) self_mem_nhdsWithin
  have b : ∀ᶠ x in 𝓝[>] c, x ∈ D ∧ c < x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds h) self_mem_nhdsWithin
  have z := mem_of_mem_nhds h
  exact ⟨l,r,u,v,fun t => ⟨le_of_tendsto u (a.mono fun _ e => t e.1 z e.2.le),
    ge_of_tendsto v (b.mono fun _ e => t z e.1 e.2.le)⟩,fun t =>
    ⟨le_of_tendsto v (b.mono fun _ e => t z e.1 e.2.le),
      ge_of_tendsto u (a.mono fun _ e => t e.1 z e.2.le)⟩⟩

-- @61:54-56 DecreasingEndpointsAndInterior
theorem exercise_2_1_34 {A B : Filter ℝ} [A.NeBot] [B.NeBot] (h : AtEnds D A B)
    (m : AntitoneOn f D) :
    (supAlong f D A ∧ infAlong f D B) ∧ ∀ c, D ∈ 𝓝 c →
      ∃ l r, Tendsto f (𝓝[<] c) (𝓝 l) ∧ Tendsto f (𝓝[>] c) (𝓝 r) ∧ r ≤ f c ∧ f c ≤ l := by
  refine ⟨theorem_2_1_9_b h m,fun c hc => ?_⟩
  obtain ⟨l,r,u,v,_,w⟩ := theorem_2_1_9_c hc (Or.inr m)
  exact ⟨l,r,u,v,w m⟩

-- @56:11-12 BoundedValues
def p056_l11 (f : ℝ → ℝ) (D : Set ℝ) := ∃ B : ℝ, ∀ x ∈ D, |f x| ≤ B

-- @56:13-33 TailSupremumAndInfimum
def definition_2_1_10 (T : ℝ → Set ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (sSup (f '' T x),sInf (f '' T x))

def Bounds (f : ℝ → ℝ) (F : Filter ℝ) :=
  F.IsBoundedUnder (· ≥ ·) f ∧ F.IsBoundedUnder (· ≤ ·) f

theorem boundsOf (h : p056_l11 f D) (d : D ∈ F) : Bounds f F := by
  obtain ⟨M,t⟩ := h
  exact ⟨⟨-M,eventually_map.mpr <| mem_of_superset d fun x hx => (abs_le.mp (t x hx)).1⟩,
    ⟨M,eventually_map.mpr <| mem_of_superset d fun x hx => (abs_le.mp (t x hx)).2⟩⟩

variable [F.NeBot]

def UpperTrace (f : ℝ → ℝ) (F : Filter ℝ) (b : ℝ) :=
  ∀ ε : ℝ, 0 < ε → (∀ᶠ x in F, f x < b+ε) ∧ ∃ᶠ x in F, b-ε < f x
def LowerTrace (f : ℝ → ℝ) (F : Filter ℝ) (b : ℝ) :=
  ∀ ε : ℝ, 0 < ε → (∀ᶠ x in F, b-ε < f x) ∧ ∃ᶠ x in F, f x < b+ε

theorem traceOrder {s t : ℝ} (u : UpperTrace f F s) (v : UpperTrace f F t) : t ≤ s := by
  by_contra! e
  have p : 0 < (t-s)/2 := by linarith
  obtain ⟨x,a,b⟩ := ((v _ p).2.and_eventually (u _ p).1).exists
  linarith

-- @56:34-45 UniqueUpperTrace
theorem theorem_2_1_11 (h : Bounds f F) :
    UpperTrace f F (limsup f F) ∧ ∀ b, UpperTrace f F b → b = limsup f F := by
  have t : UpperTrace f F (limsup f F) := fun ε e =>
    ⟨eventually_lt_of_limsup_lt (by linarith) h.2,
      frequently_lt_of_lt_limsup h.1.isCoboundedUnder_le (by linarith)⟩
  exact ⟨t,fun _ u => le_antisymm (traceOrder t u) (traceOrder u t)⟩

-- @57:31-41 UniqueLowerTrace
theorem theorem_2_1_12 (h : Bounds f F) :
    LowerTrace f F (liminf f F) ∧ ∀ b, LowerTrace f F b → b = liminf f F := by
  have t : LowerTrace f F (liminf f F) := fun ε e =>
    ⟨eventually_lt_of_lt_liminf (by linarith) h.1,
      frequently_lt_of_liminf_lt h.2.isCoboundedUnder_ge (by linarith)⟩
  have cmp {s b : ℝ} (u : LowerTrace f F s) (v : LowerTrace f F b) : s ≤ b := by
    by_contra! e
    have p : 0 < (s-b)/2 := by linarith
    obtain ⟨x,a,d⟩ := ((v _ p).2.and_eventually (u _ p).1).exists
    linarith
  exact ⟨t,fun _ u => le_antisymm (cmp u t) (cmp t u)⟩

-- @61:57-58 LowerTraceProof
abbrev exercise_2_1_35 := @theorem_2_1_12

-- @61:61-65 OrderedEnvelopes
theorem exercise_2_1_36_a (h : Bounds f F) : liminf f F ≤ limsup f F :=
  liminf_le_limsup h.2 h.1

-- @61:66-72 NegationSwapsEnvelopes
theorem exercise_2_1_36_b (h : Bounds f F) :
    liminf (-f) F = -limsup f F ∧ limsup (-f) F = -liminf f F := by
  constructor
  · simpa using! liminf_const_sub F f 0 h.2 h.1.isCoboundedUnder_le
  · simpa using! limsup_const_sub F f 0 h.2.isCoboundedUnder_ge h.1

-- @61:73-84 CoincidenceCriterion
theorem exercise_2_1_36_c (h : Bounds f F) (b : ℝ) :
    Tendsto f F (𝓝 b) ↔ liminf f F = b ∧ limsup f F = b :=
  ⟨fun t => ⟨t.liminf_eq,t.limsup_eq⟩,fun t => tendsto_of_liminf_eq_limsup t.1 t.2 h.2 h.1⟩

-- @62:3-10 UpperEnvelopeSum
theorem exercise_2_1_37_a (h : Bounds f F) (k : Bounds g F) :
    limsup (f+g) F ≤ limsup f F + limsup g F :=
  limsup_add_le h.1 h.2 k.1.isCoboundedUnder_le k.2

-- @62:11-18 LowerEnvelopeSum
theorem exercise_2_1_37_b (h : Bounds f F) (k : Bounds g F) :
    liminf f F + liminf g F ≤ liminf (f+g) F :=
  le_liminf_add h.1 h.2 k.1 k.2.isCoboundedUnder_ge

-- @62:19-25 DifferenceEnvelopeBounds
theorem exercise_2_1_37_c (h : Bounds f F) (k : Bounds g F) :
    limsup (f-g) F ≤ limsup f F - liminf g F ∧ liminf f F - limsup g F ≤ liminf (f-g) F := by
  have n : Bounds (-g) F := by
    obtain ⟨a,u⟩ := k.1.eventually_ge
    obtain ⟨b,v⟩ := k.2.eventually_le
    exact ⟨⟨-b,v.mono fun _ w => neg_le_neg w⟩,⟨-a,u.mono fun _ w => neg_le_neg w⟩⟩
  simpa [sub_eq_add_neg,(exercise_2_1_36_b k).1,(exercise_2_1_36_b k).2] using
    And.intro (exercise_2_1_37_a h n) (exercise_2_1_37_b h n)

-- @62:26-34 LeftCauchyCriterion
theorem exercise_2_1_38 :
    (∃ l, Tendsto f F (𝓝 l)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ S ∈ F, ∀ x ∈ S, ∀ y ∈ S, |f x-f y| < ε := by
  constructor
  · rintro ⟨l,t⟩ ε e
    refine ⟨_,Metric.tendsto_nhds.mp t _ (half_pos e),fun x hx y hy => ?_⟩
    rw [← Real.dist_eq]
    exact (dist_triangle_right _ _ l).trans_lt (by
      change dist (f x) l < ε/2 at hx; change dist (f y) l < ε/2 at hy; linarith)
  · intro u
    obtain ⟨S,s,m⟩ := u 1 one_pos
    obtain ⟨z,hz⟩ := Filter.nonempty_of_mem s
    have h : Bounds f F := by
      refine ⟨⟨f z-1,eventually_map.mpr <| mem_of_superset s fun x hx => ?_⟩,⟨f z+1,eventually_map.mpr <| mem_of_superset s fun x hx => ?_⟩⟩
      · change f z-1 ≤ f x; linarith [(abs_lt.mp (m x hx z hz)).1]
      · change f x ≤ f z+1; linarith [(abs_lt.mp (m x hx z hz)).2]
    refine ⟨liminf f F,(exercise_2_1_36_c h _).2 ⟨rfl,le_antisymm ?_ (exercise_2_1_36_a h)⟩⟩
    by_contra! e
    have p : 0 < (limsup f F - liminf f F)/3 := by linarith
    obtain ⟨T,t,n⟩ := u _ p
    obtain ⟨x,hx,w⟩ := ((((theorem_2_1_11 h).1 _ p).2).and_eventually
      (show ∀ᶠ x in F, x ∈ T from t)).exists
    obtain ⟨y,hy,v⟩ := ((((theorem_2_1_12 h).1 _ p).2).and_eventually
      (show ∀ᶠ x in F, x ∈ T from t)).exists
    linarith [(abs_lt.mp (n x w y v)).2]

-- @62:35-38 BothEnvelopeLimitsFromNestedTails
theorem exercise_2_1_39 (h : Bounds f F) (T : ℝ → Set ℝ)
    (w : ∀ᶠ x in F, T x ∈ F) (v : ∀ S ∈ F, ∀ᶠ x in F, T x ⊆ S) :
    Tendsto (fun x => (definition_2_1_10 T f x).1) F (𝓝 (limsup f F)) ∧
    Tendsto (fun x => (definition_2_1_10 T f x).2) F (𝓝 (liminf f F)) := by
  obtain ⟨a,u⟩ := h.1.eventually_ge
  obtain ⟨b,k⟩ := h.2.eventually_le
  have low : ∀ᶠ x in F, BddBelow (f '' T x) := by
    filter_upwards [v _ u] with x hx; refine ⟨a,?_⟩; rintro _ ⟨y,hy,rfl⟩; exact hx hy
  have high : ∀ᶠ x in F, BddAbove (f '' T x) := by
    filter_upwards [v _ k] with x hx; refine ⟨b,?_⟩; rintro _ ⟨y,hy,rfl⟩; exact hx hy
  constructor <;> apply tendsto_order.mpr <;> constructor <;> intro y hy
  · filter_upwards [w,high] with x hx hb
    obtain ⟨z,p,q⟩ := ((frequently_lt_of_lt_limsup h.1.isCoboundedUnder_le hy).and_eventually
      (show ∀ᶠ z in F, z ∈ T x from hx)).exists
    exact p.trans_le (le_csSup hb (mem_image_of_mem f q))
  · obtain ⟨z,p,q⟩ := exists_between hy
    filter_upwards [w,v _ (eventually_lt_of_limsup_lt p h.2)] with x hx e
    refine lt_of_le_of_lt (csSup_le ((Filter.nonempty_of_mem hx).image f) ?_) q
    rintro _ ⟨i,hi,rfl⟩; exact le_of_lt (e hi)
  · obtain ⟨z,p,q⟩ := exists_between hy
    filter_upwards [w,v _ (eventually_lt_of_lt_liminf q h.1)] with x hx e
    refine p.trans_le (le_csInf ((Filter.nonempty_of_mem hx).image f) ?_)
    rintro _ ⟨i,hi,rfl⟩; exact le_of_lt (e hi)
  · filter_upwards [w,low] with x hx hb
    obtain ⟨z,p,q⟩ := ((frequently_lt_of_liminf_lt h.2.isCoboundedUnder_ge hy).and_eventually
      (show ∀ᶠ z in F, z ∈ T x from hx)).exists
    exact (csInf_le hb (mem_image_of_mem f q)).trans_lt p

-- @62:39-48 RightEnvelopeCriterion
abbrev exercise_2_1_40 := @exercise_2_1_36_c

-- @62:49-61 FourEnvelopeCriterion
theorem exercise_2_1_41 (l : Bounds f (𝓝[<] c)) (r : Bounds f (𝓝[>] c)) (b : ℝ) :
    Tendsto f (𝓝[≠] c) (𝓝 b) ↔
    (liminf f (𝓝[<] c) = b ∧ limsup f (𝓝[<] c) = b) ∧
    (liminf f (𝓝[>] c) = b ∧ limsup f (𝓝[>] c) = b) := by
  rw [theorem_2_1_6, exercise_2_1_36_c l,exercise_2_1_36_c r]

abbrev WeakAndStrictDirections := @p053_l25
abbrev FourMonotoneExamples := @example_2_1_16
abbrev IncreasingEndpointExtrema := @theorem_2_1_9_a
abbrev DecreasingEndpointExtrema := @theorem_2_1_9_b
abbrev FiniteInteriorTracesInBothOrders := @theorem_2_1_9_c
abbrev DecreasingEndpointsAndInterior := @exercise_2_1_34
abbrev BoundedValues := @p056_l11
abbrev TailSupremumAndInfimum := @definition_2_1_10
abbrev UniqueUpperTrace := @theorem_2_1_11
abbrev UniqueLowerTrace := @theorem_2_1_12
abbrev LowerTraceProof := @exercise_2_1_35
abbrev OrderedEnvelopes := @exercise_2_1_36_a
abbrev NegationSwapsEnvelopes := @exercise_2_1_36_b
abbrev CoincidenceCriterion := @exercise_2_1_36_c
abbrev UpperEnvelopeSum := @exercise_2_1_37_a
abbrev LowerEnvelopeSum := @exercise_2_1_37_b
abbrev DifferenceEnvelopeBounds := @exercise_2_1_37_c
abbrev LeftCauchyCriterion := @exercise_2_1_38
abbrev BothEnvelopeLimitsFromNestedTails := @exercise_2_1_39
abbrev RightEnvelopeCriterion := @exercise_2_1_40
abbrev FourEnvelopeCriterion := @exercise_2_1_41

end
end Trench.IntroductionToRealAnalysis.Chapter02
