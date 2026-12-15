import Tao.Analysis1.Chapter09.Continuity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

noncomputable section
namespace Tao.Analysis1.Chapter09
open Set Filter Chapter06
open scoped Topology

-- 248:49-249:4 A right limit uses only strictly greater domain points.
def definition_9_5_1_right (X : Set ℝ) (f : ℝ → ℝ) (x L : ℝ) := HasValue (X ∩ Ioi x) f x L
abbrev FromRight := definition_9_5_1_right

-- 249:4-11 A left limit uses only strictly smaller domain points.
def definition_9_5_1_left (X : Set ℝ) (f : ℝ → ℝ) (x L : ℝ) := HasValue (X ∩ Iio x) f x L
abbrev FromLeft := definition_9_5_1_left

-- 249:22-35 Sign has three different data at zero.
theorem example_9_5_2 : FromRight univ Signum 0 1 ∧ FromLeft univ Signum 0 (-1) ∧
    Signum 0 = 0 := by
  simpa [FromRight,FromLeft,definition_9_5_1_left,definition_9_5_1_right,Signum,
    example_9_3_16_sign] using And.intro OppositeSignLimits.1 OppositeSignLimits.2.1
abbrev ThreeSignData := example_9_5_2

theorem deletedSides (x : ℝ) :
    (univ \ {x}) ∩ Ioi x = Ioi x ∧ (univ \ {x}) ∩ Iio x = Iio x :=
  ⟨inter_eq_self_of_subset_right (fun _ h => ⟨mem_univ _,ne_of_gt h⟩),
    inter_eq_self_of_subset_right (fun _ h => ⟨mem_univ _,ne_of_lt h⟩)⟩

-- 249:36-39 The normalized coordinate needs no value at zero to have both side limits.
theorem p249_l36 : (0:ℝ) ∉ univ \ {(0:ℝ)} ∧
    FromRight (univ \ {0}) (fun x => x/|x|) 0 1 ∧ FromLeft (univ \ {0}) (fun x => x/|x|) 0 (-1) := by
  rw [FromRight,definition_9_5_1_right,FromLeft,definition_9_5_1_left,
    (deletedSides 0).1,(deletedSides 0).2]
  refine ⟨by simp,valueEq (rightAdheres _) ?_,valueEq (leftAdheres _) ?_⟩
  · intro y hy
    rw [abs_of_pos hy,div_self (ne_of_gt hy)]
  · intro y hy
    rw [abs_of_neg hy,div_neg,div_self (ne_of_lt hy)]
abbrev NormalizeOnDeletedLine := p249_l36

variable {X : Set ℝ} {f : ℝ → ℝ} {x L : ℝ}

-- 249:40-43 A stream from the right carries the right value.
theorem p249_l40 (t : FromRight X f x L) (a : Stream) (m : ∀ i, a i ∈ X)
    (p : ∀ i, x < a i) (h : Approaches a x) : Approaches (f ∘ a) L :=
  remark_9_3_10 t a (fun i => ⟨m i,p i⟩) h
abbrev RightApproach := @p249_l40

-- 249:43-46 A stream from the left carries the left value, with the same b throughout.
theorem p249_l43 (t : FromLeft X f x L) (b : Stream) (m : ∀ i, b i ∈ X)
    (p : ∀ i, b i < x) (h : Approaches b x) : Approaches (f ∘ b) L :=
  remark_9_3_10 t b (fun i => ⟨m i,p i⟩) h
abbrev LeftApproach := @p249_l43

-- 249:47-250:5 Continuity gives both one-sided values where both sides adhere.
theorem p249_l47 (m : x ∈ X) (r : AdherentTo (X ∩ Ioi x) x) (l : AdherentTo (X ∩ Iio x) x)
    (h : ContinuousWithinAt f X x) : FromRight X f x (f x) ∧ FromLeft X f x (f x) :=
  ⟨p242_l04 ((definition_9_4_1_at m).mp h) inter_subset_left r,
    p242_l04 ((definition_9_4_1_at m).mp h) inter_subset_left l⟩
abbrev BothSidesOfContinuity := @p249_l47

-- 250:6-27 Use the smaller positive radius and handle the center separately.
theorem proposition_9_5_3 (m : x ∈ X) (r : FromRight X f x (f x)) (l : FromLeft X f x (f x)) :
    ContinuousWithinAt f X x := by
  apply (proposition_9_4_7_c m).mpr
  intro e p
  obtain ⟨d,q,k⟩ := (p238_l35 r.1).mp r _ (half_pos p)
  obtain ⟨b,u,v⟩ := (p238_l35 l.1).mp l _ (half_pos p)
  refine ⟨min b d,lt_min u q,fun y n t => ?_⟩
  rcases lt_trichotomy y x with a|a|a
  · exact (v y ⟨n,a⟩ (lt_min_iff.mp t).1).trans_lt (half_lt_self p)
  · simp [a,p]
  · exact (k y ⟨n,a⟩ (lt_min_iff.mp t).2).trans_lt (half_lt_self p)
abbrev GlueSideValues := @proposition_9_5_3

-- 250:28-31 Distinct finite side limits constitute a jump.
def p250_l28 (X : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∃ a b, FromLeft X f x a ∧ FromRight X f x b ∧ a ≠ b
abbrev Jump := p250_l28

-- 250:31-32 The sign function jumps at zero.
theorem p250_l31 : Jump univ Signum 0 :=
  ⟨-1,1,ThreeSignData.2.1,ThreeSignData.1,by norm_num⟩
abbrev SignJump := p250_l31

-- 250:32-35 Equal side values disagreeing with the assigned value are removable.
def p250_l32 (X : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  x ∈ X ∧ ∃ a, FromLeft X f x a ∧ FromRight X f x a ∧ a ≠ f x
abbrev Removable := p250_l32

-- 250:35-43 The spike has two zero side values but value one.
theorem p250_l35 : Removable univ spike 0 ∧ spike 0 = 1 := by
  refine ⟨⟨mem_univ _,0,?_,?_,by simp [spike]⟩,by simp [spike]⟩
  · rw [FromLeft,definition_9_5_1_left,univ_inter]
    exact valueEq (leftAdheres _) fun y m => if_neg (ne_of_lt m)
  · rw [FromRight,definition_9_5_1_right,univ_inter]
    exact valueEq (rightAdheres _) fun y m => if_neg (ne_of_gt m)
abbrev SpikeRemovable := p250_l35

-- 251:27-29 Positive infinite value means eventually exceeding every real threshold.
def exercise_9_5_1_top (E : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  AdherentTo E x ∧ Tendsto f (𝓝[E] x) atTop
abbrev PositiveInfiniteValue := exercise_9_5_1_top

-- 251:27-29 Negative infinite value means eventually falling below every real threshold.
def exercise_9_5_1_bot (E : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  AdherentTo E x ∧ Tendsto f (𝓝[E] x) atBot
abbrev NegativeInfiniteValue := exercise_9_5_1_bot

-- 251:29-31 On the deleted line reciprocation escapes to opposite ends.
theorem exercise_9_5_1_reciprocal :
    PositiveInfiniteValue ((univ \ {0}) ∩ Ioi 0) (fun y => 1/y) 0 ∧
    NegativeInfiniteValue ((univ \ {0}) ∩ Iio 0) (fun y => 1/y) 0 := by
  rw [(deletedSides 0).1,(deletedSides 0).2]
  exact ⟨⟨rightAdheres _,by simpa only [one_div] using
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))⟩,⟨leftAdheres _,by simpa only [one_div] using
    (tendsto_inv_nhdsLT_zero (𝕜 := ℝ))⟩⟩
abbrev ReciprocalSideEscapes := exercise_9_5_1_reciprocal

theorem streamFilterTest (F : Filter ℝ) :
    Tendsto f (𝓝[X] x) F ↔ ∀ u : Stream, (∀ i, u i ∈ X) → Approaches u x →
      Tendsto (f ∘ u) atTop F := by
  refine ⟨fun h _ m t => h.comp (seqWithin m t),fun h => tendsto_iff_seq_tendsto.mpr ?_⟩
  intro u t
  obtain ⟨s,m⟩ := tendsto_nhdsWithin_iff.mp t
  obtain ⟨N,p⟩ := eventually_atTop.1 m
  exact (tendsto_add_atTop_iff_nat N).mp (h (fun i => u (i+N)) (fun i => p _ (Nat.le_add_left _ _))
    ((tendsto_add_atTop_iff_nat N).mpr s))

-- 251:31-32 Every approaching stream must escape upward, and conversely.
theorem exercise_9_5_1_seq_top (a : AdherentTo X x) :
    PositiveInfiniteValue X f x ↔ ∀ u : Stream, (∀ i, u i ∈ X) → Approaches u x →
      Tendsto (f ∘ u) atTop atTop :=
  (and_iff_right a).trans (streamFilterTest atTop)
abbrev UpwardSequenceTest := @exercise_9_5_1_seq_top

-- 251:31-32 The dual stream criterion tests escape downward.
theorem exercise_9_5_1_seq_bot (a : AdherentTo X x) :
    NegativeInfiniteValue X f x ↔ ∀ u : Stream, (∀ i, u i ∈ X) → Approaches u x →
      Tendsto (f ∘ u) atTop atBot :=
  (and_iff_right a).trans (streamFilterTest atBot)
abbrev DownwardSequenceTest := @exercise_9_5_1_seq_bot

-- 251:4-11 The asymptotic singularity admits neither finite side, hence neither classification.
theorem remark_9_5_4_asymptotic :
    let D : Set ℝ := univ \ {0}
    let u : ℝ → ℝ := fun y => 1/y
    (¬∃ L, FromRight D u 0 L) ∧ (¬∃ L, FromLeft D u 0 L) ∧ ¬Jump D u 0 ∧ ¬Removable D u 0 := by
  intro D u
  have r : ¬∃ L, FromRight D u 0 L := by
    rintro ⟨v,h⟩
    haveI := mem_closure_iff_nhdsWithin_neBot.mp ((AdherenceBridge _ _).mp h.1)
    exact not_tendsto_nhds_of_tendsto_atTop ReciprocalSideEscapes.1.2 v (valueT h)
  have l : ¬∃ L, FromLeft D u 0 L := by
    rintro ⟨v,h⟩
    haveI := mem_closure_iff_nhdsWithin_neBot.mp ((AdherenceBridge _ _).mp h.1)
    exact not_tendsto_nhds_of_tendsto_atBot ReciprocalSideEscapes.2.2 v (valueT h)
  exact ⟨r,l,by rintro ⟨_,_,p,_⟩; exact l ⟨_,p⟩,fun h => h.1.2 rfl⟩
abbrev ReciprocalNotFinite := remark_9_5_4_asymptotic

-- 251:6-10 Zero is not a domain point, so it cannot be a discontinuity in the membership-based sense.
theorem remark_9_5_4_counterexample :
    (0:ℝ) ∉ univ \ {(0:ℝ)} ∧ ¬DiscontinuousIn (univ \ {0}) (fun y => 1/y) 0 :=
  ⟨by simp,fun h => h.1.2 rfl⟩
abbrev DeletedCenterObstruction := remark_9_5_4_counterexample

-- 251:6-10 Equivalently as a singularity, no choice of value gives a continuous extension.
theorem remark_9_5_4_corrected (u : ℝ → ℝ) (k : ∀ y ≠ 0, u y = 1/y) :
    DiscontinuousIn univ u 0 := by
  refine ⟨mem_univ _,fun h => ?_⟩
  have a := ReciprocalSideEscapes.1.1
  have s := p242_l04 ((definition_9_4_1_at (mem_univ _)).mp h) (subset_univ _) a
  apply ReciprocalNotFinite.1
  refine ⟨u 0,(definition_9_3_6_iff a).mpr ?_⟩
  exact (valueT s).congr' (eventually_mem_nhdsWithin.mono fun y m => k y m.1.2)
abbrev ReciprocalNoContinuousFilling := remark_9_5_4_corrected

-- 251:11-22 The bounded indicator has neither one-sided limit at any real point.
theorem remark_9_5_4_oscillation (x : ℝ) : (∀ y, |RationalIndicator y| ≤ 1) ∧
    (¬∃ L, FromRight univ RationalIndicator x L) ∧ (¬∃ L, FromLeft univ RationalIndicator x L) := by
  classical
  refine ⟨fun y => by unfold RationalIndicator p235_l08; split <;> norm_num,?_,?_⟩
  · simp only [FromRight,definition_9_5_1_right,univ_inter]
    apply indicatorConflict
    · intro e he
      obtain ⟨q,p,k⟩ := Chapter05.DenseRationals x (x+e) (by linarith)
      exact ⟨he,q,⟨p,mem_range_self q⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · intro e he
      obtain ⟨q,i,p,k⟩ := Chapter05.DenseIrrationals x (x+e) (by linarith)
      exact ⟨he,q,⟨p,i⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  · simp only [FromLeft,definition_9_5_1_left,univ_inter]
    apply indicatorConflict
    · intro e he
      obtain ⟨q,p,k⟩ := Chapter05.DenseRationals (x-e) x (by linarith)
      exact ⟨he,q,⟨k,mem_range_self q⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · intro e he
      obtain ⟨q,i,p,k⟩ := Chapter05.DenseIrrationals (x-e) x (by linarith)
      exact ⟨he,q,⟨k,i⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
abbrev IndicatorOscillation := remark_9_5_4_oscillation

end Tao.Analysis1.Chapter09
