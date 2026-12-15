import Tao.Analysis1.Chapter09.Uniform
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Monotone
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section
namespace Tao.Analysis1.Chapter09
open Set Filter Chapter06
open scoped Topology

-- 266:32-34 Positive infinity is approached by exceeding every real threshold.
def definition_9_10_1_top (X : Set ℝ) := ∀ M : ℝ, ∃ x ∈ X, M < x
abbrev ReachesTop := definition_9_10_1_top

-- 266:34-35 Negative infinity is approached by falling below every real threshold.
def definition_9_10_1_bot (X : Set ℝ) := ∀ M : ℝ, ∃ x ∈ X, x < M
abbrev ReachesBottom := definition_9_10_1_bot

-- 266:36-38 These conditions are precisely failure of the corresponding real bounds.
theorem p266_l36 (X : Set ℝ) :
    (ReachesTop X ↔ ¬BddAbove X) ∧ (ReachesBottom X ↔ ¬BddBelow X) :=
  ⟨not_bddAbove_iff.symm,not_bddBelow_iff.symm⟩
abbrev InfiniteAdherenceBounds := p266_l36

-- 266:36-38 The extended extrema detect the same two possibilities, including the empty case.
theorem p266_l37 (X : Set ℝ) :
    (ReachesTop X ↔ sSup (Real.toEReal '' X) = ⊤) ∧
    (ReachesBottom X ↔ sInf (Real.toEReal '' X) = ⊥) := by
  rw [(InfiniteAdherenceBounds X).1,(InfiniteAdherenceBounds X).2]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    by_contra k
    obtain ⟨r,l,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr k)
    exact h ⟨r,fun _ m => EReal.coe_le_coe_iff.mp
      ((le_sSup (mem_image_of_mem Real.toEReal m)).trans l.le)⟩
  · rintro h ⟨r,k⟩
    have b : sSup (Real.toEReal '' X) ≤ (r : EReal) := by
      apply sSup_le
      rintro _ ⟨x,m,rfl⟩
      exact EReal.coe_le_coe_iff.mpr (k m)
    exact (EReal.coe_lt_top r).not_ge (h.ge.trans b)
  · intro h
    by_contra k
    obtain ⟨r,_,l⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr k)
    exact h ⟨r,fun _ m => EReal.coe_le_coe_iff.mp
      (l.le.trans (sInf_le (mem_image_of_mem Real.toEReal m)))⟩
  · rintro h ⟨r,k⟩
    have b : (r : EReal) ≤ sInf (Real.toEReal '' X) := by
      apply le_sInf
      rintro _ ⟨x,m,rfl⟩
      exact EReal.coe_le_coe_iff.mpr (k m)
    exact (EReal.bot_lt_coe r).not_ge (b.trans h.le)
abbrev InfiniteAdherenceExtrema := p266_l37

-- 266:36-37 The Chapter 5 extended supremum is the same endpoint of the embedded set.
theorem p266_l36_sup (X : Set ℝ) : ReachesTop X ↔ Chapter05.ExtendedSup X = ⊤ := by
  rw [(InfiniteAdherenceExtrema X).1,(Chapter05.ExtendedLeastUpper X).unique (isLUB_sSup _)]
abbrev CutSupremumAtInfinity := p266_l36_sup

-- 266:38-39 Boundedness excludes both infinite adherent points and conversely.
theorem p266_l38 (X : Set ℝ) : Confined X ↔ ¬ReachesTop X ∧ ¬ReachesBottom X := by
  rw [(InfiniteAdherenceBounds X).1,(InfiniteAdherenceBounds X).2,not_not,not_not]
  constructor
  · rintro ⟨M,_,h⟩
    exact ⟨⟨M,fun _ m => (h m).2⟩,-M,fun _ m => (h m).1⟩
  · rintro ⟨⟨u,h⟩,⟨l,k⟩⟩
    obtain ⟨M,p,t⟩ := (PositiveIntervalBound l u).2
    exact ⟨M,p,fun _ m => t ⟨k m,h m⟩⟩
abbrev FiniteExtent := p266_l38

-- 266:40-42 Closure in the extended line unifies finite and infinite adherence.
theorem remark_9_10_2 (X : Set ℝ) :
    (∀ x : ℝ, AdherentTo X x ↔ (x:EReal) ∈ closure (Real.toEReal '' X)) ∧
    (ReachesTop X ↔ ⊤ ∈ closure (Real.toEReal '' X)) ∧
    (ReachesBottom X ↔ ⊥ ∈ closure (Real.toEReal '' X)) := by
  refine ⟨fun x => ?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [AdherenceBridge,EReal.isEmbedding_coe.closure_eq_preimage_closure_image X]
    rfl
  · intro h
    obtain ⟨x,m,_⟩ := h 0
    rw [← (InfiniteAdherenceExtrema X).1.mp h]
    exact sSup_mem_closure ⟨_,mem_image_of_mem _ m⟩
  · intro h
    apply (InfiniteAdherenceBounds X).1.mpr
    rintro ⟨r,k⟩
    have s : Real.toEReal '' X ⊆ Iic (r:EReal) := by
      rintro _ ⟨x,m,rfl⟩
      exact EReal.coe_le_coe_iff.mpr (k m)
    exact (EReal.coe_lt_top r).not_ge (closure_minimal s isClosed_Iic h)
  · intro h
    obtain ⟨x,m,_⟩ := h 0
    rw [← (InfiniteAdherenceExtrema X).2.mp h]
    exact sInf_mem_closure ⟨_,mem_image_of_mem _ m⟩
  · intro h
    apply (InfiniteAdherenceBounds X).2.mpr
    rintro ⟨r,k⟩
    have s : Real.toEReal '' X ⊆ Ici (r:EReal) := by
      rintro _ ⟨x,m,rfl⟩
      exact EReal.coe_le_coe_iff.mpr (k m)
    exact (EReal.bot_lt_coe r).not_ge (closure_minimal s isClosed_Ici h)
abbrev ExtendedAdherence := remark_9_10_2

-- 267:4-8 Beyond one strict upper threshold, the output tolerance is weak.
def definition_9_10_3_top (X : Set ℝ) (f : ℝ → ℝ) (L : ℝ) :=
  ReachesTop X ∧ ∀ e : ℝ, 0 < e → ∃ M : ℝ, ∀ x ∈ X, M < x → |f x-L| ≤ e
abbrev AtPositiveInfinity := definition_9_10_3_top

-- 267:9-10 Reverse the input threshold for the other end.
def definition_9_10_3_bot (X : Set ℝ) (f : ℝ → ℝ) (L : ℝ) :=
  ReachesBottom X ∧ ∀ e : ℝ, 0 < e → ∃ M : ℝ, ∀ x ∈ X, x < M → |f x-L| ≤ e
abbrev AtNegativeInfinity := definition_9_10_3_bot

variable {X : Set ℝ} {f g : ℝ → ℝ} {L M : ℝ}

-- 267:4-8 Restricted upper-tail convergence with a nontrivial source filter.
theorem definition_9_10_3_top_iff : AtPositiveInfinity X f L ↔
    (atTop ⊓ 𝓟 X).NeBot ∧ Tendsto f (atTop ⊓ 𝓟 X) (𝓝 L) := by
  rw [← frequently_mem_iff_neBot,frequently_atTop',Metric.tendsto_nhds]
  simp only [eventually_inf_principal,eventually_atTop,Real.dist_eq]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨fun r => by obtain ⟨x,m,k⟩ := a r; exact ⟨x,k,m⟩,fun e p => ?_⟩
    obtain ⟨b,k⟩ := h _ (half_pos p)
    exact ⟨b+1,fun x l m => (k x m (by linarith)).trans_lt (half_lt_self p)⟩
  · rintro ⟨a,h⟩
    refine ⟨fun r => by obtain ⟨x,k,m⟩ := a r; exact ⟨x,m,k⟩,fun e p => ?_⟩
    obtain ⟨b,k⟩ := h _ p
    exact ⟨b,fun x m l => (k x l.le m).le⟩
abbrev UpperTailFilter := @definition_9_10_3_top_iff

-- 267:9-10 Restricted lower-tail convergence with a nontrivial source filter.
theorem definition_9_10_3_bot_iff : AtNegativeInfinity X f L ↔
    (atBot ⊓ 𝓟 X).NeBot ∧ Tendsto f (atBot ⊓ 𝓟 X) (𝓝 L) := by
  rw [← frequently_mem_iff_neBot,frequently_atBot',Metric.tendsto_nhds]
  simp only [eventually_inf_principal,eventually_atBot,Real.dist_eq]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨fun r => by obtain ⟨x,m,k⟩ := a r; exact ⟨x,k,m⟩,fun e p => ?_⟩
    obtain ⟨b,k⟩ := h _ (half_pos p)
    exact ⟨b-1,fun x l m => (k x m (by linarith)).trans_lt (half_lt_self p)⟩
  · rintro ⟨a,h⟩
    refine ⟨fun r => by obtain ⟨x,k,m⟩ := a r; exact ⟨x,m,k⟩,fun e p => ?_⟩
    obtain ⟨b,k⟩ := h _ p
    exact ⟨b,fun x m l => (k x l.le m).le⟩
abbrev LowerTailFilter := @definition_9_10_3_bot_iff

-- 267:11-13 Use the reciprocal tolerance itself as threshold on the positive ray.
theorem example_9_10_4 : AtPositiveInfinity (Ioi 0) (fun x => 1/x) 0 := by
  refine ⟨fun r => ?_,fun e p => ⟨1/e,fun x m h => ?_⟩⟩
  · obtain ⟨x,k⟩ := exists_gt (max 0 r)
    exact ⟨x,max_lt_iff.mp k⟩
  · rw [sub_zero,abs_of_pos (one_div_pos.mpr m),div_le_iff₀ m,mul_comm]
    exact ((div_lt_iff₀ p).mp h).le
abbrev ReciprocalAtInfinity := example_9_10_4

def tailValue (upper : Bool) (X : Set ℝ) (f : ℝ → ℝ) (L : ℝ) :=
  if upper then AtPositiveInfinity X f L else AtNegativeInfinity X f L

private theorem tailBridge (s : Bool) : tailValue s X f L ↔
    ((if s then atTop else atBot) ⊓ 𝓟 X).NeBot ∧
      Tendsto f ((if s then atTop else atBot) ⊓ 𝓟 X) (𝓝 L) := by
  cases s
  · exact definition_9_10_3_bot_iff
  · exact definition_9_10_3_top_iff

-- 267:14-16 At either end the limit, if it exists, is unique.
theorem p267_l14 {s : Bool} (h : tailValue s X f L) (k : tailValue s X f M) : L = M := by
  obtain ⟨b,t⟩ := (tailBridge s).mp h
  letI := b
  exact tendsto_nhds_unique t ((tailBridge s).mp k).2
abbrev UniqueTailValue := @p267_l14

-- 267:14-16 All seven arithmetic laws hold on both tails with the same division conditions.
theorem p267_l16 {s : Bool} (h : tailValue s X f L) (k : tailValue s X g M) :
    tailValue s X (f+g) (L+M) ∧ tailValue s X (f-g) (L-M) ∧
    tailValue s X (f ⊔ g) (max L M) ∧ tailValue s X (f ⊓ g) (min L M) ∧
    tailValue s X (f*g) (L*M) ∧ (∀ c : ℝ, tailValue s X (c • f) (c*L)) ∧
    ((∀ x ∈ X, g x ≠ 0) → M ≠ 0 → tailValue s X (f/g) (L/M)) := by
  obtain ⟨b,t⟩ := (tailBridge s).mp h
  have u := ((tailBridge s).mp k).2
  exact ⟨(tailBridge _).mpr ⟨b,t.add u⟩,(tailBridge _).mpr ⟨b,t.sub u⟩,
    (tailBridge _).mpr ⟨b,t.max u⟩,(tailBridge _).mpr ⟨b,t.min u⟩,
    (tailBridge _).mpr ⟨b,t.mul u⟩,fun c => (tailBridge _).mpr ⟨b,tendsto_const_nhds.mul t⟩,
    fun _ q => (tailBridge _).mpr ⟨b,t.div u q⟩⟩
abbrev TailArithmetic := @p267_l16

-- 267:14-16 The same squeeze argument works at either end of a restricted domain.
theorem p267_l16_squeeze {s : Bool} {u v w : ℝ → ℝ}
    (k : ∀ y ∈ X, u y ≤ v y ∧ v y ≤ w y) (l : tailValue s X u L)
    (r : tailValue s X w L) : tailValue s X v L := by
  obtain ⟨b,t⟩ := (tailBridge s).mp l
  refine (tailBridge s).mpr ⟨b,tendsto_of_tendsto_of_tendsto_of_le_of_le' t
    ((tailBridge s).mp r).2 ?_ ?_⟩
  · exact eventually_inf_principal.mpr (Eventually.of_forall fun y m => (k y m).1)
  · exact eventually_inf_principal.mpr (Eventually.of_forall fun y m => (k y m).2)
abbrev TailSqueeze := @p267_l16_squeeze

-- 267:21-24 Extend a stream to real inputs without changing any of its natural values.
def exercise_9_10_1_extension (a : Stream) (x : ℝ) := a ⌊x⌋₊
abbrev NaturalExtension := exercise_9_10_1_extension

-- 267:21-27 Every real threshold is exceeded by a natural index.
theorem exercise_9_10_1_domain (a : Stream) :
    ReachesTop Nset ∧ ∀ i : ℕ, NaturalExtension a i = a i := by
  refine ⟨fun r => ?_,by simp [NaturalExtension,exercise_9_10_1_extension]⟩
  obtain ⟨i,p⟩ := exists_nat_gt r
  exact ⟨i,mem_range_self i,p⟩
abbrev NaturalTailDomain := exercise_9_10_1_domain

-- 267:21-31 The same candidate works for the stream and any extension of its graph.
theorem exercise_9_10_1 (a : Stream) (u : ℝ → ℝ) (h : ∀ i : ℕ, u i = a i) (x : ℝ) :
    AtPositiveInfinity Nset u x ↔ Approaches a x := by
  rw [WeakLimitCriterion]
  constructor
  · rintro ⟨_,k⟩ e p
    obtain ⟨r,t⟩ := k e p
    obtain ⟨N,l⟩ := exists_nat_gt r
    refine ⟨N,fun i m => ?_⟩
    rw [← h]
    exact t _ (mem_range_self i) (l.trans_le (by exact_mod_cast m))
  · intro k
    refine ⟨(NaturalTailDomain a).1,fun e p => ?_⟩
    obtain ⟨N,t⟩ := k e p
    refine ⟨N,?_⟩
    rintro _ ⟨i,rfl⟩ l
    rw [h]
    exact t i (by exact_mod_cast l.le)
abbrev SequenceTailAgreement := exercise_9_10_1

-- 267:28-31 Existence agrees, and any functional limit equals the chosen sequence limit.
theorem exercise_9_10_1_value (a : Stream) :
    ((∃ x, AtPositiveInfinity Nset (NaturalExtension a) x) ↔ Converges a) ∧
    ∀ h : Converges a, ∀ x, AtPositiveInfinity Nset (NaturalExtension a) x → LimitOf a h = x := by
  have k := SequenceTailAgreement a _ (NaturalTailDomain a).2
  exact ⟨exists_congr k,fun h x p => tendsto_nhds_unique (Classical.choose_spec h) ((k x).mp p)⟩
abbrev SequenceTailValue := exercise_9_10_1_value

end Tao.Analysis1.Chapter09
