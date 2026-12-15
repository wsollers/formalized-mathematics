import Bartle.RealAnalysis.Chapter03.Contractions

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Set Topology
variable {x y : SeqR} {L : ℝ}

-- 98:82-89 PositiveInfinity
theorem definition_3_6_1_i : Tendsto x atTop atTop ↔ ∀ a : ℝ, ∃ k, ∀ n ≥ k, a < x n :=
  ⟨fun h a => eventually_atTop.mp (h.eventually (eventually_gt_atTop a)),
    fun h => tendsto_atTop.2 fun a => (eventually_atTop.mpr (h a)).mono fun _ g => g.le⟩
-- 98:91-92 NegativeInfinity
theorem definition_3_6_1_ii : Tendsto x atTop atBot ↔ ∀ b : ℝ, ∃ k, ∀ n ≥ k, x n < b :=
  ⟨fun h a => eventually_atTop.mp (h.eventually (eventually_lt_atBot a)),
    fun h => tendsto_atBot.2 fun a => (eventually_atTop.mpr (h a)).mono fun _ g => g.le⟩
-- 98:94-96 ProperDivergence
def definition_3_6_1 (x : SeqR) := Tendsto x atTop atTop ∨ Tendsto x atTop atBot
-- 99:7-8 CountingEscapes
theorem example_3_6_2_a : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
-- 99:9-13 SquaresEscape
theorem example_3_6_2_b : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop := by
  simpa [sq] using example_3_6_2_a.atTop_mul_atTop₀ example_3_6_2_a
-- 99:15-20 PowersEscape
theorem example_3_6_2_c (p : 1 < L) : Tendsto (fun n : ℕ => L^n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt p

theorem negBound : definition_3_2_1 (-x) ↔ definition_3_2_1 x := by simp [definition_3_2_1]
-- 99:26-36 IncreasingUnbounded
theorem theorem_3_6_3_a (m : definition_3_3_1_a x) (h : ¬ definition_3_2_1 x) :
    Tendsto x atTop atTop := by
  apply definition_3_6_1_i.mpr
  intro a
  by_contra! t
  refine h ⟨1+|x 1|+|a|,by positivity,fun n hn => ?_⟩
  obtain ⟨j,hj,k⟩ := t n
  exact abs_le.mpr ⟨by linarith [m (Set.mem_Ici.mpr le_rfl) hn hn,neg_abs_le (x 1),abs_nonneg a],
    by linarith [m hn (hn.trans hj) hj,le_abs_self a,abs_nonneg (x 1)]⟩
-- 99:31-38 DecreasingUnbounded
theorem theorem_3_6_3_b (m : definition_3_3_1_b x) (h : ¬ definition_3_2_1 x) :
    Tendsto x atTop atBot := by
  have t := theorem_3_6_3_a (x := -x) (fun _ p _ q e => neg_le_neg (m p q e)) (mt negBound.mp h)
  simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp t
-- 99:26-38 MonotoneEscape
theorem theorem_3_6_3 (m : definition_3_3_1 x) : definition_3_6_1 x ↔ ¬ definition_3_2_1 x := by
  constructor
  · rintro (h|h) b
    · exact escapes h ((theorem_3_3_2 m).mpr b)
    · obtain ⟨_,t⟩ := (theorem_3_3_2 m).mpr b
      exact escapes (tendsto_neg_atBot_atTop.comp h) ⟨_,t.neg⟩
  · intro h
    exact m.imp (fun g => theorem_3_6_3_a g h) (fun g => theorem_3_6_3_b g h)
-- 99:53-54 EventualInfinityComparison
theorem p099_l53 (p : x ≤ᶠ[atTop] y) :
    (Tendsto x atTop atTop → Tendsto y atTop atTop) ∧
    (Tendsto y atTop atBot → Tendsto x atTop atBot) :=
  ⟨tendsto_atTop_mono' _ p,tendsto_atBot_mono' _ p⟩
-- 99:42-51 InfinityComparison
theorem theorem_3_6_4 (p : ∀ n ≥ 1, x n ≤ y n) :
    (Tendsto x atTop atTop → Tendsto y atTop atTop) ∧
    (Tendsto y atTop atBot → Tendsto x atTop atBot) := p099_l53 (eventually_atTop.mpr ⟨1,p⟩)
-- 100:3-8 ConverseComparisonFails
theorem p100_l03 : (∀ n : ℕ, -(n:ℝ) ≤ 0 ∧ (0:ℝ) ≤ n) ∧
    Tendsto (fun n : ℕ => -(n:ℝ)) atTop atBot ∧ Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop ∧
    ¬ definition_3_6_1 (fun _ => 0) :=
  ⟨fun _ => ⟨neg_nonpos.mpr (by positivity),by positivity⟩,tendsto_neg_atTop_atBot.comp example_3_6_2_a,
    example_3_6_2_a,fun h => (theorem_3_6_3 (Or.inl monotoneOn_const)).mp h
      ⟨1,one_pos,fun _ _ => by simp⟩⟩

-- 100:19-23 RatioSandwich
theorem p100_l19 (q : ∀ n ≥ 1, 0 < y n) (p : 0 < L) (g : Lim (fun n => x n/y n) L) :
    ∀ᶠ n in atTop, L/2*y n < x n ∧ x n < 3*L/2*y n := by
  filter_upwards [eventually_ge_atTop 1,g.eventually (lt_mem_nhds (by linarith : L/2 < L)),
    g.eventually (gt_mem_nhds (by linarith : L < 3*L/2))] with n hn h k
  exact ⟨(lt_div_iff₀ (q n hn)).mp h,(div_lt_iff₀ (q n hn)).mp k⟩
-- 100:13-23 LimitComparisonInfinity
theorem theorem_3_6_5 (_ : ∀ n ≥ 1, 0 < x n) (q : ∀ n ≥ 1, 0 < y n)
    (p : 0 < L) (g : Lim (fun n => x n/y n) L) : Tendsto x atTop atTop ↔ Tendsto y atTop atTop := by
  have t := p100_l19 q p g
  constructor
  · intro h
    exact (tendsto_const_mul_atTop_of_pos (by positivity : 0 < 3*L/2)).mp
      (tendsto_atTop_mono' _ (t.mono fun _ a => a.2.le) h)
  · intro h
    exact tendsto_atTop_mono' _ (t.mono fun _ a => a.1.le)
      ((tendsto_const_mul_atTop_of_pos (by positivity : 0 < L/2)).mpr h)
-- 100:25-27 LimitComparisonEndpoints
theorem p100_l25 : Lim (fun n : ℕ => 1/(n:ℝ)) 0 ∧ Tendsto (fun n : ℕ => (n:ℝ)/1) atTop atTop ∧
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop ∧ ¬ Tendsto (fun _ : ℕ => (1:ℝ)) atTop atTop :=
  ⟨example_3_1_6_a,by simpa using example_3_6_2_a,example_3_6_2_a,
    fun h => escapes h ⟨_,tendsto_const_nhds⟩⟩
-- 376:46-46 LargeSubsequence
theorem hint_3_6_1 (h : ¬ BddAbove (x '' Ici 1)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, (k:ℝ) < x (f k) :=
  selectLater (fun k n => (k:ℝ) < x n) (fun k N => unboundedAbove h N k)
-- 100:33-33 ProperSubsequence
theorem exercise_3_6_1 (h : ¬ definition_3_2_1 x) : ∃ f : ℕ → ℕ, StrictMono f ∧ definition_3_6_1 (x ∘ f) := by
  by_cases p : BddAbove (x '' Ici 1)
  · have q : ¬ BddAbove ((-x) '' Ici 1) := by
      obtain ⟨a,k⟩ := p
      rintro ⟨b,l⟩
      apply h
      refine ⟨1+|a|+|b|,by positivity,fun n hn => ?_⟩
      have g : -x n ≤ b := l ⟨n,hn,rfl⟩
      exact abs_le.mpr ⟨by linarith [le_abs_self b,abs_nonneg a],
        by linarith [show x n ≤ a from k ⟨n,hn,rfl⟩,le_abs_self a,abs_nonneg b]⟩
    obtain ⟨f,m,k⟩ := hint_3_6_1 q
    refine ⟨f,m,.inr ?_⟩
    have t : Tendsto ((-x) ∘ f) atTop atTop := tendsto_atTop_mono (fun n => (k n).le) example_3_6_2_a
    simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp t
  obtain ⟨f,m,k⟩ := hint_3_6_1 p
  exact ⟨f,m,.inl (tendsto_atTop_mono (fun n => (k n).le) example_3_6_2_a)⟩
-- 100:35-37 QuotientsOfEscapingSequences
theorem exercise_3_6_2 : (∀ n : ℕ, 1 ≤ n → (n:ℝ) ≠ 0) ∧
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop ∧ Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop ∧
    Lim (fun n : ℕ => (n:ℝ)/n) 1 ∧ Tendsto (fun n : ℕ => (n:ℝ)^2/n) atTop atTop := by
  refine ⟨fun _ _ => by positivity,example_3_6_2_a,example_3_6_2_b,tendsto_const_nhds.congr' ?_,
    example_3_6_2_a.congr' ?_⟩ <;> filter_upwards [eventually_gt_atTop 0] with n hn <;> field_simp
-- 100:35-37 FiniteQuotientOfEscapes
theorem exercise_3_6_2_a : ∃ x y : SeqR, definition_3_6_1 x ∧ definition_3_6_1 y ∧
    (∀ n ≥ 1, y n ≠ 0) ∧ Lim (x/y) 1 :=
  ⟨_,_,.inl example_3_6_2_a,.inl example_3_6_2_a,exercise_3_6_2.1,exercise_3_6_2.2.2.2.1⟩
-- 100:35-37 InfiniteQuotientOfEscapes
theorem exercise_3_6_2_b : ∃ x y : SeqR, definition_3_6_1 x ∧ definition_3_6_1 y ∧
    (∀ n ≥ 1, y n ≠ 0) ∧ definition_3_6_1 (x/y) :=
  ⟨_,_,.inl example_3_6_2_b,.inl example_3_6_2_a,exercise_3_6_2.1,.inl exercise_3_6_2.2.2.2.2⟩
-- 376:49-49 ReciprocalThreshold
theorem hint_3_6_3 {a ε : ℝ} (p : 0 < a) (q : 0 < ε) :
    |a-0| < ε ↔ 1/ε < 1/a := by rw [sub_zero,abs_of_pos p,one_div_lt_one_div q p]
-- 100:39-39 PositiveNullReciprocal
theorem exercise_3_6_3 (p : ∀ n ≥ 1, 0 < x n) : Lim x 0 ↔ Tendsto (fun n => 1/x n) atTop atTop := by
  constructor
  · intro h
    apply definition_3_6_1_i.mpr
    intro b
    have q : 0 < 1/(|b|+1) := by positivity
    obtain ⟨k,hk,g⟩ := definition_3_1_3.mp h _ q
    refine ⟨k,fun n hn => ?_⟩
    have t := (hint_3_6_3 (p _ (hk.trans hn)) q).mp (g _ hn)
    rw [one_div_one_div] at t
    linarith [le_abs_self b]
  · intro h
    simpa [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp h

abbrev PositiveInfinity := @definition_3_6_1_i
abbrev NegativeInfinity := @definition_3_6_1_ii
abbrev ProperDivergence := @definition_3_6_1
abbrev CountingEscapes := @example_3_6_2_a
abbrev SquaresEscape := @example_3_6_2_b
abbrev PowersEscape := @example_3_6_2_c
abbrev IncreasingUnbounded := @theorem_3_6_3_a
abbrev DecreasingUnbounded := @theorem_3_6_3_b
abbrev MonotoneEscape := @theorem_3_6_3
abbrev EventualInfinityComparison := @p099_l53
abbrev InfinityComparison := @theorem_3_6_4
abbrev ConverseComparisonFails := @p100_l03
abbrev RatioSandwich := @p100_l19
abbrev LimitComparisonInfinity := @theorem_3_6_5
abbrev LimitComparisonEndpoints := @p100_l25
abbrev LargeSubsequence := @hint_3_6_1
abbrev ProperSubsequence := @exercise_3_6_1
abbrev QuotientsOfEscapingSequences := @exercise_3_6_2
abbrev FiniteQuotientOfEscapes := @exercise_3_6_2_a
abbrev InfiniteQuotientOfEscapes := @exercise_3_6_2_b
abbrev ReciprocalThreshold := @hint_3_6_3
abbrev PositiveNullReciprocal := @exercise_3_6_3

end
end Bartle.RealAnalysis.Chapter03
