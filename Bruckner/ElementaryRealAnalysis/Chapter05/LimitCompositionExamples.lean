import Bruckner.ElementaryRealAnalysis.Chapter05.LimitComposition
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitSides
import Mathlib.Topology.Algebra.Polynomial

/-! §5.2.6. Elementary functions and finite staircases.
The ordered list of cut points is represented by its finite subset of ℝ. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

noncomputable section

theorem p316_l45 (f : ℝ → ℝ) (x : ℝ) :
    (∃ L : ℝ, Tendsto f (𝓝[≠] x) (𝓝 L)) ↔
    ContinuousAt f x ∨ ∃ L : ℝ, Tendsto f (𝓝[≠] x) (𝓝 L) ∧ L ≠ f x := by
  constructor
  · rintro ⟨L, h⟩
    by_cases e : L = f x
    · exact .inl ((p315_l18 f x).mpr (e ▸ h))
    exact .inr ⟨L, h, e⟩
  · rintro (hc | ⟨L, h, _⟩)
    · exact ⟨_, (p315_l18 f x).mp hc⟩
    exact ⟨_, h⟩

abbrev ExistingLimitAtOrAwayFromValue := p316_l45

theorem p317_l04 {f : ℝ → ℝ} {x R L : ℝ}
    (hr : Tendsto f (𝓝[>] x) (𝓝 R)) (hl : Tendsto f (𝓝[<] x) (𝓝 L)) (hne : R ≠ L) :
    HasSignedJump (Set.univ : Set ℝ) f x (R - L) ∧
    ¬ ∃ M : ℝ, Tendsto f (𝓝[≠] x) (𝓝 M) := by
  constructor
  · unfold HasSignedJump exercise_5_1_27_jump
    rw [univ_inter, univ_inter]
    exact ⟨inferInstance, inferInstance, R, L, hr, hl, hne, rfl⟩
  · rintro ⟨M, hm⟩
    exact hne ((tendsto_nhds_unique hr (hm.mono_left (nhdsGT_le_nhdsNE x))).trans
      (tendsto_nhds_unique (hm.mono_left (nhdsLT_le_nhdsNE x)) hl))

abbrev UnequalOneSidedLimitsGiveJump := @p317_l04

theorem p317_l16 (p : Polynomial ℝ) (x : ℝ) :
    Tendsto (fun y => p.eval y) (𝓝[≠] x) (𝓝 (p.eval x)) := by
  exact continuousAt_iff_punctured_nhds.mp p.continuousAt

abbrev PolynomialLimitIsEvaluation := p317_l16

theorem p317_l23 (a x : ℝ) :
    Tendsto (fun _ : ℝ => a) (𝓝[≠] x) (𝓝 a) ∧ Tendsto id (𝓝[≠] x) (𝓝 x) ∧
    Tendsto (fun y => y ^ 2) (𝓝[≠] x) (𝓝 (x ^ 2)) ∧
    Tendsto (fun y => y ^ 3) (𝓝[≠] x) (𝓝 (x ^ 3)) := by
  have h : Tendsto (fun y => y) (𝓝[≠] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun y => y ^ 2) (𝓝[≠] x) (𝓝 (x ^ 2)) := by
    simpa only [pow_two] using h.mul h
  exact ⟨tendsto_const_nhds, h, h₂, by simpa only [pow_succ _ 2] using h₂.mul h⟩

abbrev FirstPolynomialBuildingBlocks := p317_l23

theorem p317_l29 (p q : Polynomial ℝ) (x : ℝ) (hq : q.eval x ≠ 0) :
    x ∈ derivedSet {y | q.eval y ≠ 0} ∧
    Tendsto (fun y => p.eval y / q.eval y) (𝓝[{y | q.eval y ≠ 0} \ {x}] x)
      (𝓝 (p.eval x / q.eval x)) := by
  have hD : {y | q.eval y ≠ 0} ∈ 𝓝[≠] x :=
    (p317_l16 q x).eventually (isOpen_ne.mem_nhds hq)
  rw [p285_l11, sdiff_eq, nhdsWithin_inter_of_mem hD]
  exact ⟨inferInstance, (p317_l16 p x).div (p317_l16 q x) hq⟩

abbrev RationalLimitOnNonvanishingDomain := p317_l29

theorem p318_l07 :
    (0 : ℝ) ∉ {y : ℝ | y ≠ 0} ∧
    Tendsto (fun y : ℝ => y / y) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun y : ℝ => 1 / y) (𝓝[>] 0) atTop ∧
    Tendsto (fun y : ℝ => 1 / y) (𝓝[<] 0) atBot := by
  refine ⟨fun h => h rfl, tendsto_const_nhds.congr' ?_, ?_, ?_⟩
  · exact eventually_nhdsWithin_of_forall fun y hy => (div_self (show y ≠ 0 from hy)).symm
  · simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  · simpa only [one_div] using (tendsto_inv_nhdsLT_zero (𝕜 := ℝ))

abbrev RemovableAndInfiniteRationalSingularities := p318_l07

theorem p318_l10 (x : ℝ) : Tendsto Real.exp (𝓝[≠] x) (𝓝 (Real.exp x)) := by
  exact continuousAt_iff_punctured_nhds.mp Real.continuous_exp.continuousAt

abbrev ExponentialLimitAtEveryPoint := p318_l10

theorem p318_l18 (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

abbrev ExponentialFactorialExpansion := p318_l18

theorem exercise_5_2_31 (p : Polynomial ℝ) (x : ℝ) :
    Tendsto (fun y => p.eval y) (𝓝[≠] x) (𝓝 (p.eval x)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.eval_C]
    exact tendsto_const_nhds
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial n a ih =>
    simp only [pow_succ _ n, ← mul_assoc, Polynomial.eval_mul, Polynomial.eval_X] at ih ⊢
    exact ih.mul (tendsto_id.mono_left nhdsWithin_le_nhds)

abbrev PolynomialLimitByAlgebraicInduction := exercise_5_2_31

theorem note_108 (x y : ℝ) :
    Real.exp y = Real.exp (y - x + 2) * Real.exp (x - 2) := by
  rw [← Real.exp_add, show y - x + 2 + (x - 2) = y by ring]

abbrev ExponentialTranslationThroughTwo := note_108

theorem exercise_5_2_32 (h : Tendsto Real.exp (𝓝[≠] 2) (𝓝 (Real.exp 2))) (x : ℝ) :
    Tendsto Real.exp (𝓝[≠] x) (𝓝 (Real.exp x)) := by
  have ht : Tendsto (fun y => y - x + 2) (𝓝[≠] x) (𝓝[≠] 2) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hi : Tendsto (fun y => y) (𝓝[≠] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [sub_self, zero_add] using (hi.sub_const x).add_const 2
    · apply eventually_nhdsWithin_of_forall
      intro y hy
      change y - x + 2 ≠ 2
      exact fun he => (show y ≠ x from hy) (by linarith)
  have hp := (h.comp ht).mul_const (Real.exp (x - 2))
  rw [← Real.exp_add, show (2 : ℝ) + (x - 2) = x by ring] at hp
  exact hp.congr fun y => (note_108 x y).symm

abbrev ExponentialLimitFromTwoAlone := exercise_5_2_32

theorem note_109 (x y : ℝ) :
    Real.sin y = Real.sin (y - x) * Real.cos x + Real.cos (y - x) * Real.sin x := by
  rw [← Real.sin_add, sub_add_cancel]

abbrev SineTranslationThroughZero := note_109

theorem exercise_5_2_33 (hc : Tendsto Real.cos (𝓝[≠] 0) (𝓝 1))
    (hs : Tendsto Real.sin (𝓝[≠] 0) (𝓝 0)) (x : ℝ) :
    Tendsto Real.sin (𝓝[≠] x) (𝓝 (Real.sin x)) := by
  have ht : Tendsto (fun y => y - x) (𝓝[≠] x) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hi : Tendsto (fun y => y) (𝓝[≠] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [sub_self] using hi.sub_const x
    · exact eventually_nhdsWithin_of_forall fun y hy => sub_ne_zero.mpr (show y ≠ x from hy)
  have hp := ((hs.comp ht).mul_const (Real.cos x)).add ((hc.comp ht).mul_const (Real.sin x))
  rw [zero_mul, one_mul, zero_add] at hp
  exact hp.congr fun y => (note_109 x y).symm

abbrev SineLimitFromValuesAtZero := exercise_5_2_33

abbrev p320_l13 (x : ℝ) : ℝ := if x < 0 then 0 else 1
abbrev RightClosedStep := p320_l13

theorem p320_l18 :
    Tendsto RightClosedStep (𝓝[>] 0) (𝓝 1) ∧ Tendsto RightClosedStep (𝓝[<] 0) (𝓝 0) ∧
    ¬ ∃ L : ℝ, Tendsto RightClosedStep (𝓝[≠] 0) (𝓝 L) := by
  have hr : Tendsto RightClosedStep (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ h =>
      (if_neg (mem_Ioi.mp h).not_gt).symm)
  have hl : Tendsto RightClosedStep (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ h =>
      (if_pos (mem_Iio.mp h)).symm)
  exact ⟨hr, hl, (p317_l04 hr hl one_ne_zero).2⟩

abbrev RightClosedStepHasJumpAtZero := p320_l18

theorem p320_l20 (c : ℝ) :
    Tendsto (fun y => RightClosedStep (y - c)) (𝓝[>] c) (𝓝 1) ∧
    Tendsto (fun y => RightClosedStep (y - c)) (𝓝[<] c) (𝓝 0) := by
  constructor
  · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ h =>
      (if_neg (not_lt.mpr (sub_nonneg.mpr (mem_Ioi.mp h).le))).symm)
  · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ h =>
      (if_pos (sub_neg.mpr (mem_Iio.mp h))).symm)

abbrev TranslateUnitJump := p320_l20

abbrev p320_l22 (P : Finset ℝ) (x : ℝ) : ℝ := ∑ c ∈ P, RightClosedStep (x - c)
abbrev FiniteStaircase := p320_l22

private theorem staircaseAway (P : Finset ℝ) (x : ℝ) (hx : x ∉ P) :
    ContinuousAt (FiniteStaircase P) x := by
  unfold ContinuousAt FiniteStaircase p320_l22
  apply tendsto_finsetSum
  intro c hc
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne (show x ≠ c from fun he => hx (he.symm ▸ hc)) with h | h
  · filter_upwards [gt_mem_nhds h] with y hy
    simp only [RightClosedStep, p320_l13, sub_neg, if_pos h, if_pos (show y < c from hy)]
  · filter_upwards [lt_mem_nhds h] with y hy
    simp only [RightClosedStep, p320_l13, sub_neg, if_neg h.not_gt,
      if_neg (show c < y from hy).not_gt]

theorem p320_l27 (P : Finset ℝ) :
    Monotone (FiniteStaircase P) ∧
    (∀ x ∈ P, HasSignedJump (Set.univ : Set ℝ) (FiniteStaircase P) x 1) ∧
    ∀ x ∉ P, ContinuousAt (FiniteStaircase P) x := by
  refine ⟨?_, ?_, staircaseAway P⟩
  · intro x y h
    apply Finset.sum_le_sum
    intro c _
    simp only [RightClosedStep, p320_l13]
    split_ifs <;> linarith
  · intro x hx
    have ht := (staircaseAway (P.erase x) x (Finset.notMem_erase _ _)).tendsto
    have he : FiniteStaircase P =
        fun y => RightClosedStep (y - x) + FiniteStaircase (P.erase x) y := by
      funext y
      exact (Finset.add_sum_erase P (fun c => RightClosedStep (y - c)) hx).symm
    rw [he]
    unfold HasSignedJump exercise_5_1_27_jump
    rw [univ_inter, univ_inter]
    refine ⟨inferInstance, inferInstance, _, _,
      (p320_l20 x).1.add (ht.mono_left nhdsWithin_le_nhds),
      (p320_l20 x).2.add (ht.mono_left nhdsWithin_le_nhds), ?_, ?_⟩
    · linarith
    · ring

abbrev NondecreasingWithExactlyPrescribedJumps := p320_l27

theorem note_110 {f : ℝ → ℝ} (hf : Monotone f) :
    StrictMono (fun y => f y + y) ∧
    (∀ x d, HasSignedJump (Set.univ : Set ℝ) f x d →
      HasSignedJump (Set.univ : Set ℝ) (fun y => f y + y) x d) := by
  refine ⟨fun _ _ h => add_lt_add_of_le_of_lt (hf h.le) h, ?_⟩
  rintro x d ⟨hr, hl, R, L, hR, hL, hn, hd⟩
  refine ⟨hr, hl, R + x, L + x, hR.add (tendsto_id.mono_left nhdsWithin_le_nhds),
    hL.add (tendsto_id.mono_left nhdsWithin_le_nhds), ?_, ?_⟩
  · exact fun h => hn (add_right_cancel h)
  · linarith

abbrev AddIdentityToPreserveJumpSizes := @note_110

theorem exercise_5_2_34 (P : Finset ℝ) :
    ∃ f : ℝ → ℝ, StrictMono f ∧
      (∀ x ∈ P, HasSignedJump (Set.univ : Set ℝ) f x 1) ∧
      ∀ x ∉ P, ContinuousAt f x := by
  obtain ⟨hm, hj, hc⟩ := p320_l27 P
  exact ⟨fun y => FiniteStaircase P y + y, (note_110 hm).1,
    fun x hx => (note_110 hm).2 x 1 (hj x hx), fun x hx => (hc x hx).add continuousAt_id⟩

abbrev StrictlyIncreasingWithPrescribedJumps := exercise_5_2_34

end
end Bruckner.ElementaryRealAnalysis.Chapter05
