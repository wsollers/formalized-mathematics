import Tao.Analysis1.Chapter06.Completeness

noncomputable section
namespace Tao.Analysis1.Chapter06
open Set

-- 164:34-38 Add top exactly for lack of a finite upper bound and bottom for lack of a lower bound.
def exercise_6_4_8_definition (a : Stream) (x : EReal) :=
  (∃ c : ℝ, (c:EReal) = x ∧ LimitPoint a c) ∨
  (x = ⊤ ∧ ¬BddAbove (range a)) ∨ (x = ⊥ ∧ ¬BddBelow (range a))
abbrev ExtendedPoint := exercise_6_4_8_definition

theorem restoreBound {α : Type} [LinearOrder α] (a : ℕ → α) (N : ℕ) (b : α)
    (h : ∀ n ≥ N, a n ≤ b) : BddAbove (range a) := by
  induction N generalizing b with
  | zero =>
    refine ⟨b,?_⟩
    rintro _ ⟨i,rfl⟩
    exact h i (Nat.zero_le _)
  | succ N ih =>
    refine ih (max (a N) b) (fun i hi => ?_)
    rcases hi.eq_or_lt with rfl|p
    · exact le_max_left _ _
    · exact (h i p).trans (le_max_right _ _)

-- 164:38-44 Removing a finite prefix cannot turn one-sided unboundedness into boundedness.
theorem exercise_6_4_8_hint (a : Stream) :
    (UpperLimit a = ⊤ ↔ ¬BddAbove (range a)) ∧ (LowerLimit a = ⊥ ↔ ¬BddBelow (range a)) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro h ⟨u,H⟩
    have k := (EnvelopeOrder a).2.2.trans ((SequenceUpperProperty a).2.1 (u:EReal)
      fun i => EReal.coe_le_coe_iff.mpr (H (mem_range_self i)))
    exact (EReal.coe_lt_top u).not_ge (h.ge.trans k)
  · intro b
    by_contra h
    obtain ⟨u,p,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr h)
    obtain ⟨N,H⟩ := (EventualOuterBounds a).1 _ p
    exact b (restoreBound a N u fun i hi => EReal.coe_le_coe_iff.mp (H i hi).le)
  · rintro h ⟨u,H⟩
    have k := ((SequenceLowerProperty a).2.1 (u:EReal)
      fun i => EReal.coe_le_coe_iff.mpr (H (mem_range_self i))).trans (EnvelopeOrder a).1
    exact (EReal.bot_lt_coe u).not_ge (k.trans h.le)
  · intro b
    by_contra h
    obtain ⟨u,_,p⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr h)
    obtain ⟨N,H⟩ := (EventualOuterBounds a).2 _ p
    exact b (restoreBound (α := ℝᵒᵈ) a N u fun i hi => EReal.coe_le_coe_iff.mp (H i hi).le)
abbrev InfiniteEndpointCriterion := exercise_6_4_8_hint

theorem extendedBounds (a : Stream) (x : EReal) (hx : ExtendedPoint a x) :
    LowerLimit a ≤ x ∧ x ≤ UpperLimit a := by
  rcases hx with ⟨c,rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact LimitPointBounds a c h
  · exact ⟨le_top,((InfiniteEndpointCriterion a).1.mpr h).ge⟩
  · exact ⟨((InfiniteEndpointCriterion a).2.mpr h).le,bot_le⟩

-- 164:38-42 The upper endpoint is a limit point even when it is negative infinity.
theorem exercise_6_4_8_upper (a : Stream) : IsGreatest {x | ExtendedPoint a x} (UpperLimit a) := by
  refine ⟨?_,fun x hx => (extendedBounds a x hx).2⟩
  by_cases h : InfinitePoint (UpperLimit a)
  · rcases h with h|h
    · exact .inr (.inl ⟨h,(InfiniteEndpointCriterion a).1.mp h⟩)
    · have k := bot_unique ((EnvelopeOrder a).2.1.trans h.le)
      exact .inr (.inr ⟨h,(InfiniteEndpointCriterion a).2.mp k⟩)
  · obtain ⟨x,hx⟩ := (FinitePointCriterion _).2.mpr h
    exact .inl ⟨x,hx,(FiniteEndpointPoints a x).1 hx.symm⟩
abbrev GreatestExtendedPoint := exercise_6_4_8_upper

-- 164:42-44 The lower endpoint is a limit point even when it is positive infinity.
theorem exercise_6_4_8_lower (a : Stream) : IsLeast {x | ExtendedPoint a x} (LowerLimit a) := by
  refine ⟨?_,fun x hx => (extendedBounds a x hx).1⟩
  by_cases h : InfinitePoint (LowerLimit a)
  · rcases h with h|h
    · have k := top_unique (h.ge.trans (EnvelopeOrder a).2.1)
      exact .inr (.inl ⟨h,(InfiniteEndpointCriterion a).1.mp k⟩)
    · exact .inr (.inr ⟨h,(InfiniteEndpointCriterion a).2.mp h⟩)
  · obtain ⟨x,hx⟩ := (FinitePointCriterion _).2.mpr h
    exact .inl ⟨x,hx,(FiniteEndpointPoints a x).2 hx.symm⟩
abbrev LeastExtendedPoint := exercise_6_4_8_lower

def triple (i : ℕ) : ℝ := if i%3 = 0 then 0 else if i%3 = 1 then count i else -count i

-- 164:45-47 Repeat zero every third term, interleaving positive and negative excursions.
theorem exercise_6_4_9_finite (x : ℝ) : LimitPoint triple x ↔ x = 0 := by
  constructor
  · intro h
    by_contra b
    have p := half_pos (abs_pos.mpr b)
    obtain ⟨N,H⟩ := exists_nat_gt (2*|x|)
    obtain ⟨n,hn,q⟩ := (h _ p).2 N
    have u : |triple n| ≤ |x|/2 + |x| := by
      have t := abs_sub_le (triple n) x 0
      simp only [sub_zero] at t
      linarith
    have k : 2*|x| < count n := by
      unfold count
      linarith [show (N:ℝ) ≤ n by exact_mod_cast hn]
    have pos : 0 < count n := by linarith [abs_nonneg x]
    unfold triple at q u
    split at q
    · simp only [zero_sub,abs_neg] at q
      linarith
    · rename_i hn0
      simp only [if_neg hn0] at u
      split at u <;> simp only [abs_neg,abs_of_pos pos] at u <;> linarith [abs_nonneg x]
  · rintro rfl e p
    exact ⟨p,fun N => ⟨3*N,by omega,by simp [triple,p.le]⟩⟩
abbrev OnlyZeroRecurrent := exercise_6_4_9_finite

-- 164:45-47 The complete set of extended limit points is bottom, zero and top.
theorem exercise_6_4_9 : {x | ExtendedPoint triple x} = ({⊥,0,⊤}:Set EReal) := by
  have u : ¬BddAbove (range triple) := by
    rintro ⟨b,h⟩
    obtain ⟨n,p⟩ := exists_nat_gt b
    have k : triple (3*n+1) ≤ b := h (mem_range_self _)
    simp only [triple,if_neg (show (3*n+1)%3 ≠ 0 by omega),
      if_pos (show (3*n+1)%3 = 1 by omega),count] at k
    push_cast at k
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have l : ¬BddBelow (range triple) := by
    rintro ⟨b,h⟩
    obtain ⟨n,p⟩ := exists_nat_gt (-b)
    have k : b ≤ triple (3*n+2) := h (mem_range_self _)
    simp only [triple,if_neg (show (3*n+2)%3 ≠ 0 by omega),
      if_neg (show (3*n+2)%3 ≠ 1 by omega),count] at k
    push_cast at k
    linarith [Nat.cast_nonneg (α := ℝ) n]
  ext x
  simp [ExtendedPoint,exercise_6_4_8_definition,OnlyZeroRecurrent,u,l,eq_comm,or_comm,
    or_left_comm,or_assoc]
abbrev ThreeExtendedPoints := exercise_6_4_9

end Tao.Analysis1.Chapter06
