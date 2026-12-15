import Tao.Analysis1.Chapter09.Closure
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Monotone

noncomputable section
namespace Tao.Analysis1.Chapter09
open Set Filter Chapter06
open scoped Topology

-- 232:21-23 Test adherence after deleting the center.
def definition_9_1_18_limit (X : Set ℝ) (x : ℝ) := AdherentTo (X \ {x}) x
abbrev Cluster := definition_9_1_18_limit

-- 232:23-24 An isolated member excludes all other points even on a small closed ball.
def definition_9_1_18_isolated (X : Set ℝ) (x : ℝ) :=
  x ∈ X ∧ ∃ e : ℝ, 0 < e ∧ ∀ y ∈ X \ {x}, e < |x-y|
abbrev IsolatedMember := definition_9_1_18_isolated

-- 228:26-29 Natural points have a fixed positive separation.
theorem p228_l26 (n : ℕ) : IsolatedMember Nset n := by
  refine ⟨mem_range_self n,1/2,by norm_num,?_⟩
  rintro _ ⟨⟨k,rfl⟩,h⟩
  have hn : k ≠ n := by intro e; exact h (by simp [e])
  rcases lt_or_gt_of_ne hn with l|l
  · have : (k:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt l
    linarith [le_abs_self ((n:ℝ)-k)]
  · have : (n:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt l
    linarith [neg_le_abs ((n:ℝ)-k)]
abbrev NaturalPointSeparation := p228_l26

-- 232:30-36 Use zero-based streams all of whose terms differ from the center.
theorem remark_9_1_20 (X : Set ℝ) (x : ℝ) :
    Cluster X x ↔ ∃ a : Stream, (∀ i, a i ∈ X ∧ a i ≠ x) ∧ Approaches a x :=
  AdherentSequence (X \ {x}) x
abbrev ClusterSequence := remark_9_1_20

-- 234:20-23 Adherence is the disjoint union of accumulation and isolation.
theorem exercise_9_1_9 (X : Set ℝ) (x : ℝ) :
    (AdherentTo X x ↔ Cluster X x ∨ IsolatedMember X x) ∧
    ¬(Cluster X x ∧ IsolatedMember X x) := by
  refine ⟨⟨fun h => ?_,?_⟩,?_⟩
  · by_cases c : Cluster X x
    · exact .inl c
    have miss : ¬∀ e : ℝ, 0 < e → ∃ y ∈ X \ {x}, |x-y| ≤ e :=
      fun k => c (fun e p => ⟨p,k e p⟩)
    push Not at miss
    obtain ⟨e,p,k⟩ := miss
    obtain ⟨y,m,d⟩ := (h e p).2
    have eq : y = x := Classical.byContradiction fun ne => (k y ⟨m,ne⟩).not_ge d
    exact .inr ⟨eq ▸ m,e,p,k⟩
  · rintro (c|i)
    · exact (AdherenceBridge _ _).mpr (closure_mono diff_subset ((AdherenceBridge _ _).mp c))
    · exact (AdherenceBridge _ _).mpr (subset_closure i.1)
  · rintro ⟨c,_,e,p,k⟩
    obtain ⟨y,m,d⟩ := (c e p).2
    exact (k y m).not_ge d
abbrev AdherencePartition := exercise_9_1_9

-- 232:25-29 In the union, three is isolated and two is a missing cluster point.
theorem example_9_1_19 :
    let X : Set ℝ := Ioo 1 2 ∪ {3}
    X \ {3} = Ioo 1 2 ∧ X \ {2} = X ∧ AdherentTo X 3 ∧ ¬ Cluster X 3 ∧
    IsolatedMember X 3 ∧ Cluster X 2 ∧ ¬IsolatedMember X 2 := by
  intro X
  have d : X \ {3} = Ioo 1 2 := by
    ext x
    simp [X]
    grind
  have e : X \ {2} = X := by ext x; simp [X]
  have i : IsolatedMember X 3 := by
    refine ⟨by simp [X],1,one_pos,?_⟩
    rw [d]
    intro y m
    linarith [m.2,le_abs_self (3-y)]
  have c : Cluster X 2 := by
    rw [Cluster,definition_9_1_18_limit,e,AdherenceBridge]
    exact closure_mono subset_union_left ((AdherenceBridge _ _).mp (EndpointHits 1 2 (by norm_num)).2)
  exact ⟨d,e,(AdherencePartition _ _).1.mpr (.inr i),
    fun h => (AdherencePartition _ _).2 ⟨h,i⟩,i,c,fun h => (AdherencePartition _ _).2 ⟨c,h⟩⟩
abbrev SeparatedSingletonExample := example_9_1_19

-- 233:4-14 Past some positive label the inward reciprocal translates lie strictly inside.
theorem p233_l04 (x b : ℝ) (h : x < b) :
    ∃ N : ℕ, 0 < N ∧
      (∀ n ≥ N, x + 1/(n:ℝ) ∈ Ioo x b ∧ b - 1/(n:ℝ) ∈ Ioo x b) ∧
      Approaches (fun i => x + 1/((N+i:ℕ):ℝ)) x ∧
      Approaches (fun i => b - 1/((N+i:ℕ):ℝ)) b := by
  have t : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨k,hk⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (sub_pos.mpr h)))
  let N := k+1
  have T : Tendsto (fun i => 1/((N+i:ℕ):ℝ)) atTop (𝓝 0) :=
    t.comp (tendsto_atTop_mono (fun i => Nat.le_add_left i N) tendsto_id)
  refine ⟨N,Nat.succ_pos _,?_,by simpa using (tendsto_const_nhds (x := x)).add T,
    by simpa using (tendsto_const_nhds (x := b)).sub T⟩
  intro n hn
  have p : 0 < n := Nat.lt_of_succ_le (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) hn)
  have q : 0 < 1/(n:ℝ) := by positivity
  have r : 1/(n:ℝ) < b-x := hk n (Nat.le_trans (Nat.le_succ k) hn)
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
abbrev InwardTranslations := p233_l04

theorem clusterOfSide {X : Set ℝ} {x : ℝ}
    (h : (∃ y, x < y ∧ Ioo x y ⊆ X) ∨ (∃ y, y < x ∧ Ioo y x ⊆ X)) :
    Cluster X x := by
  rw [Cluster,definition_9_1_18_limit,AdherenceBridge]
  rcases h with ⟨y,l,m⟩ | ⟨y,l,m⟩
  · exact closure_mono (show Ioo x y ⊆ X \ {x} from fun z p => ⟨m p,p.1.ne'⟩)
      ((AdherenceBridge _ _).mp (EndpointHits _ _ l).1)
  · exact closure_mono (show Ioo y x ⊆ X \ {x} from fun z p => ⟨m p,p.2.ne⟩)
      ((AdherenceBridge _ _).mp (EndpointHits _ _ l).2)

-- 232:37-233:14 Every member of any of the four nondegenerate bounded intervals accumulates.
theorem lemma_9_1_21_finite (a b : ℝ) (h : a < b) (X : Set ℝ)
    (l : Ioo a b ⊆ X) (u : X ⊆ Icc a b) (x : ℝ) (m : x ∈ X) : Cluster X x := by
  apply clusterOfSide
  rcases (u m).2.eq_or_lt with e|p
  · subst x
    exact .inr ⟨a,h,l⟩
  · exact .inl ⟨b,p,fun _ q => l ⟨(u m).1.trans_lt q.1,q.2⟩⟩
abbrev IntervalAccumulation := lemma_9_1_21_finite

-- 232:37-40 All four rays have the same property, also at the included end.
theorem lemma_9_1_21_rays (a x : ℝ) (X : Set ℝ)
    (h : (Ioi a ⊆ X ∧ X ⊆ Ici a) ∨ (Iio a ⊆ X ∧ X ⊆ Iic a))
    (m : x ∈ X) : Cluster X x := by
  apply clusterOfSide
  rcases h with ⟨l,u⟩|⟨l,u⟩
  · exact .inl ⟨x+1,by linarith,fun _ q => l (lt_of_le_of_lt (u m) q.1)⟩
  · exact .inr ⟨x-1,by linarith,fun _ q => l (lt_of_lt_of_le q.2 (u m))⟩
abbrev RayAccumulation := lemma_9_1_21_rays

-- 233:16-17 Use a strictly positive symmetric bound.
def definition_9_1_22 (X : Set ℝ) := ∃ M : ℝ, 0 < M ∧ X ⊆ Icc (-M) M
abbrev Confined := definition_9_1_22

-- 233:16-17 A norm bound can always be enlarged to a positive bound.
theorem definition_9_1_22_iff (X : Set ℝ) : Confined X ↔ Bornology.IsBounded X := by
  rw [isBounded_iff_forall_norm_le]
  simp only [Real.norm_eq_abs]
  constructor
  · rintro ⟨M,_,b⟩
    exact ⟨M,fun _ h => abs_le.mpr (b h)⟩
  · rintro ⟨M,b⟩
    exact ⟨max 1 M,lt_max_of_lt_left one_pos,fun x h =>
      abs_le.mp ((b x h).trans (le_max_right _ _))⟩
abbrev ConfinedBridge := definition_9_1_22_iff

-- 233:18-23 At two zero endpoints the proposed radius is not positive.
theorem example_9_1_23_counterexample :
    (0:ℝ) ∈ Icc 0 0 ∧ ¬(0:ℝ) < max |(0:ℝ)| |(0:ℝ)| := by simp
abbrev ZeroRadiusObstruction := example_9_1_23_counterexample

-- 233:18-23 The proposed enclosure works; enlarge its radius by one for strict positivity.
theorem example_9_1_23_corrected (a b : ℝ) :
    Icc a b ⊆ Icc (-(max |a| |b|)) (max |a| |b|) ∧ Confined (Icc a b) := by
  have k : Icc a b ⊆ Icc (-(max |a| |b|)) (max |a| |b|) :=
    fun _ m => ⟨by linarith [m.1,neg_le_abs a,le_max_left |a| |b|],
      m.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  exact ⟨k,max |a| |b| + 1,by positivity,fun _ m =>
    ⟨by linarith [(k m).1],by linarith [(k m).2]⟩⟩
abbrev PositiveIntervalBound := example_9_1_23_corrected

-- 233:23-25 Neither direction of escape admits a bound, regardless of endpoint inclusion.
theorem example_9_1_23_rays (a : ℝ) :
    ¬Confined (Ioi a) ∧ ¬Confined (Ici a) ∧ ¬Confined (Iio a) ∧
    ¬Confined (Iic a) ∧ ¬Confined univ := by
  have r (X : Set ℝ) (h : Ioi a ⊆ X) : ¬Confined X := by
    rintro ⟨M,_,b⟩
    obtain ⟨x,k⟩ := exists_gt (max a M)
    exact (max_lt_iff.mp k).2.not_ge (b (h (max_lt_iff.mp k).1)).2
  have l (X : Set ℝ) (h : Iio a ⊆ X) : ¬Confined X := by
    rintro ⟨M,_,b⟩
    obtain ⟨x,k⟩ := exists_lt (min a (-M))
    exact (lt_min_iff.mp k).2.not_ge (b (h (lt_min_iff.mp k).1)).1
  exact ⟨r _ Subset.rfl,r _ Ioi_subset_Ici_self,l _ Subset.rfl,
    l _ Iio_subset_Iic_self,r _ (subset_univ _)⟩
abbrev RaysEscape := example_9_1_23_rays

-- 233:25-25 Natural witnesses suffice for each unbounded arithmetic set.
theorem example_9_1_23_numbers : ¬Confined Nset ∧ ¬Confined Zset ∧ ¬Confined Qset := by
  have k (X : Set ℝ) (h : ∀ n : ℕ, (n:ℝ) ∈ X) : ¬Confined X := by
    rintro ⟨M,_,b⟩
    obtain ⟨n,p⟩ := exists_nat_gt M
    exact p.not_ge (b (h n)).2
  exact ⟨k _ mem_range_self,k _ (fun n => ⟨n,by simp⟩),k _ (fun n => ⟨n,by simp⟩)⟩
abbrev ArithmeticSetsEscape := example_9_1_23_numbers

-- 234:24-25 For a nonempty set, finiteness of both extended endpoints characterizes boundedness.
theorem exercise_9_1_10 (X : Set ℝ) (h : X.Nonempty) :
    Confined X ↔ FinitePoint (sInf (Real.toEReal '' X)) ∧ FinitePoint (sSup (Real.toEReal '' X)) := by
  obtain ⟨x,hx⟩ := h
  have m : (x:EReal) ∈ Real.toEReal '' X := mem_image_of_mem _ hx
  constructor
  · rintro ⟨M,_,b⟩
    have u : sSup (Real.toEReal '' X) ≤ (M:EReal) := by
      apply sSup_le
      rintro _ ⟨y,p,rfl⟩
      exact EReal.coe_le_coe_iff.mpr (b p).2
    have l : ((-M:ℝ):EReal) ≤ sInf (Real.toEReal '' X) := by
      apply le_sInf
      rintro _ ⟨y,p,rfl⟩
      exact EReal.coe_le_coe_iff.mpr (b p).1
    exact ⟨⟨_,EReal.coe_toReal ((sInf_le m).trans_lt (EReal.coe_lt_top x)).ne
      ((EReal.bot_lt_coe _).trans_le l).ne'⟩,
      ⟨_,EReal.coe_toReal (u.trans_lt (EReal.coe_lt_top M)).ne
        ((EReal.bot_lt_coe x).trans_le (le_sSup m)).ne'⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    obtain ⟨M,p,k⟩ := (PositiveIntervalBound a b).2
    refine ⟨M,p,fun y hy => k ?_⟩
    have m' : (y:EReal) ∈ Real.toEReal '' X := mem_image_of_mem _ hy
    exact ⟨EReal.coe_le_coe_iff.mp (ha.le.trans (sInf_le m')),
      EReal.coe_le_coe_iff.mp ((le_sSup m').trans hb.ge)⟩
abbrev FiniteExtendedBounds := exercise_9_1_10

-- 234:26-27 Closing a confined set retains the same bound.
theorem exercise_9_1_11 (X : Set ℝ) (h : Confined X) : Confined (closure X) := by
  obtain ⟨M,p,b⟩ := h
  exact ⟨M,p,closure_minimal b isClosed_Icc⟩
abbrev ClosureRemainsBounded := exercise_9_1_11

-- 234:28-29 Finite unions preserve confinement.
theorem exercise_9_1_12_finite {ι : Type*} [Finite ι] (X : ι → Set ℝ)
    (h : ∀ i, Confined (X i)) : Confined (⋃ i, X i) :=
  (ConfinedBridge _).mpr (Bornology.isBounded_iUnion.mpr fun i => (ConfinedBridge _).mp (h i))
abbrev FiniteBoundedUnion := @exercise_9_1_12_finite

-- 234:29-30 Singletons indexed by naturals have an unbounded union.
theorem exercise_9_1_12_infinite :
    ∃ X : ℕ → Set ℝ, (∀ i, Confined (X i)) ∧ ¬Confined (⋃ i, X i) := by
  refine ⟨fun i => {(i:ℝ)},fun i => (ConfinedBridge _).mpr Bornology.isBounded_singleton,?_⟩
  rintro ⟨M,_,b⟩
  obtain ⟨n,p⟩ := exists_nat_gt M
  exact p.not_ge (b (mem_iUnion.mpr ⟨n,rfl⟩)).2
abbrev InfiniteBoundedUnionFails := exercise_9_1_12_infinite

-- 234:31-32 Bolzano–Weierstrass gives a subsequence and closedness retains the limit.
theorem exercise_9_1_13_hint_forward (X : Set ℝ) (c : IsClosed X) (h : Confined X) :
    IsSeqCompact X := by
  intro a m
  obtain ⟨M,p,b⟩ := h
  obtain ⟨v,x,⟨f,s,e⟩,t,_⟩ := BolzanoWeierstrass a ⟨M,p,fun i => abs_le.mpr (b (m i))⟩
  refine ⟨x,(ClosedSequenceTest _).mp c v x (fun i => (e i).symm ▸ m (f i)) t,f,s,?_⟩
  rwa [show a ∘ f = v from (funext e).symm]
abbrev CompactSelection := exercise_9_1_13_hint_forward

-- 234:32-35 Without a bound, choose a sequence escaping every integer threshold.
theorem exercise_9_1_13_hint_reverse (X : Set ℝ) (h : ¬Confined X) :
    ∃ a : Stream, ∀ i, a i ∈ X ∧ (i:ℝ) < |a i| := by
  apply Classical.axiomOfChoice (r := fun (i : ℕ) (x : ℝ) => x ∈ X ∧ (i:ℝ) < |x|)
  intro i
  by_contra! k
  exact h ⟨(i:ℝ)+1,by positivity,fun x m => abs_le.mp (by linarith [k x m])⟩
abbrev EscapingPoints := exercise_9_1_13_hint_reverse

-- 234:31-35 Uniqueness forces closedness, and an escaping sequence has no convergent selection.
theorem exercise_9_1_13 (X : Set ℝ) : IsClosed X ∧ Confined X ↔ IsSeqCompact X := by
  refine ⟨fun h => CompactSelection X h.1 h.2,fun h => ⟨(ClosedSequenceTest _).mpr ?_,?_⟩⟩
  · intro a x m t
    obtain ⟨y,p,f,s,k⟩ := h m
    exact (tendsto_nhds_unique (Tendsto.comp t s.tendsto_atTop) k).symm ▸ p
  · by_contra u
    obtain ⟨a,m⟩ := EscapingPoints X u
    obtain ⟨y,_,f,s,k⟩ := h (fun i => (m i).1)
    obtain ⟨M,_,b⟩ := Chapter06.corollary_6_1_17 (a ∘ f) ⟨y,k⟩
    obtain ⟨i,p⟩ := exists_nat_gt M
    have l : (i:ℝ) ≤ f i := by exact_mod_cast s.id_le i
    exact (p.trans_le l).not_ge ((m (f i)).2.le.trans (b i))
abbrev SequentialHeineBorelProof := exercise_9_1_13

-- 233:27-35 The sequence formulation uses strict selectors on zero-based labels.
theorem theorem_9_1_24 (X : Set ℝ) : IsClosed X ∧ Confined X ↔
    ∀ (a : Stream), (∀ i, a i ∈ X) → ∃ x ∈ X, ∃ f : ℕ → ℕ, StrictMono f ∧ Approaches (a ∘ f) x :=
  (SequentialHeineBorelProof X).trans ⟨fun h _ m => h m,fun h {_} m => h _ m⟩
abbrev LineHeineBorel := theorem_9_1_24

-- 233:36-42 This is also topological compactness.
theorem remark_9_1_25 (X : Set ℝ) : IsClosed X ∧ Confined X ↔ IsCompact X :=
  (SequentialHeineBorelProof X).trans isCompact_iff_isSeqCompact.symm
abbrev CompactBridge := remark_9_1_25

-- 234:36-36 Every finite subset is closed and bounded.
theorem exercise_9_1_14 (X : Set ℝ) (h : X.Finite) : IsClosed X ∧ Confined X :=
  (CompactBridge X).mpr h.isCompact
abbrev FiniteClosedBounded := exercise_9_1_14

-- 234:37-40 The empty set is bounded but has no real supremum or adherent point.
theorem exercise_9_1_15_counterexample :
    Confined ∅ ∧ Chapter05.ExtendedSup ∅ = ⊥ ∧ ¬∃ x, AdherentTo ∅ x := by
  exact ⟨(FiniteClosedBounded _ finite_empty).2,Chapter05.EmptySupremum,by simp [AdherenceBridge]⟩
abbrev EmptySupremumObstruction := exercise_9_1_15_counterexample

-- 234:37-40 With nonemptiness, the real supremum touches both sides.
theorem exercise_9_1_15_corrected (E : Set ℝ) (p : E.Nonempty) (h : Confined E) :
    Chapter05.ExtendedSup E = ((sSup E : ℝ) : EReal) ∧ AdherentTo E (sSup E) ∧
      AdherentTo (univ \ E) (sSup E) := by
  obtain ⟨M,_,b⟩ := h
  have u : BddAbove E := ⟨M,fun _ m => (b m).2⟩
  refine ⟨Chapter05.FiniteSupremum E p u,(AdherenceBridge _ _).mpr (csSup_mem_closure p u),?_⟩
  intro e he
  exact ⟨he,sSup E + e,⟨mem_univ _,fun m => (lt_add_of_pos_right _ he).not_ge (le_csSup u m)⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩⟩
abbrev SupremumTouchesBoth := exercise_9_1_15_corrected

end Tao.Analysis1.Chapter09
