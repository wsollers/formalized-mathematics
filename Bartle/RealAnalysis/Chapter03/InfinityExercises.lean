import Bartle.RealAnalysis.Chapter03.Infinity

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology Set
variable {x y : SeqR} {a L : ℝ}

-- 376:51-51 RootThreshold
theorem hint_3_6_4_a_corrected (n : ℕ) (ha : 0 ≤ a) : a < Real.sqrt n ↔ a^2 < (n:ℝ) :=
  Real.lt_sqrt ha
-- 376:51-51 NegativeThresholdObstruction
theorem hint_3_6_4_a_counterexample : -2 < Real.sqrt 1 ∧ ¬ ((-2:ℝ)^2 < 1) := by norm_num
-- 376:51-51 RootMinusOneLower
theorem hint_3_6_4_c (n : ℕ) (hn : 2 ≤ n) : Real.sqrt n/2 ≤ Real.sqrt (n-1) := by
  have e : (2:ℝ) ≤ n := by exact_mod_cast hn
  apply (Real.le_sqrt (by positivity) (by linarith)).mpr
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
-- 100:41-42 RootEscapes
theorem exercise_3_6_4_a : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp example_3_6_2_a
-- 100:42-42 RootOfSuccessorEscapes
theorem exercise_3_6_4_b : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)+1)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Real.sqrt_le_sqrt (by linarith)) exercise_3_6_4_a
-- 100:43-43 RootOfPredecessorEscapes
theorem exercise_3_6_4_c : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)-1)) atTop atTop :=
  tendsto_atTop_mono' _ (eventually_atTop.mpr ⟨2,hint_3_6_4_c⟩)
    ((tendsto_div_const_atTop_of_pos (by norm_num : (0:ℝ) < 2)).mpr exercise_3_6_4_a)
-- 100:43-43 RootQuotientEscapes
theorem exercise_3_6_4_d : Tendsto (fun n : ℕ => n/Real.sqrt ((n:ℝ)+1)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ ((tendsto_div_const_atTop_of_pos
    (by norm_num : (0:ℝ) < 2)).mpr exercise_3_6_4_b)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [le_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1),show (1:ℝ) ≤ n by exact_mod_cast hn]

theorem sampledSines (f : SeqR)
    (s : ∀ N : ℕ, ∀ t : ℝ, (N:ℝ)+1 ≤ t → ∃ n ≥ N, t < f n ∧ f n < t+2*Real.pi/3) (N : ℕ) :
    (∃ i ≥ N, 1/2 < Real.sin (f i)) ∧ ∃ j ≥ N, Real.sin (f j) < -1/2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((N:ℝ)+1)
  have p : (N:ℝ)+1 < (k:ℝ)*(2*Real.pi) := hk.trans_le
    (le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three]))
  obtain ⟨i,hi,l,r⟩ := s N (Real.pi/6+k*(2*Real.pi)) (by linarith [Real.pi_pos])
  obtain ⟨j,hj,u,v⟩ := s N (Real.pi/6+Real.pi+k*(2*Real.pi)) (by linarith [Real.pi_pos])
  have g := (p089_l49 (x := f i-k*(2*Real.pi)) k ⟨by linarith,by linarith⟩).1
  have h := (p089_l49 (x := f j-k*(2*Real.pi)-Real.pi) k ⟨by linarith,by linarith⟩).2
  exact ⟨⟨i,hi,by simpa using g⟩,j,hj,by simpa using h⟩
-- 100:44-44 ScaledSinesOscillate
theorem exercise_3_6_5 : ¬ definition_3_6_1 (fun n => n*Real.sin n) := by
  have t := sampledSines (fun n => n) (by
    intro N t h
    have e := p089_l52 t (by linarith [Nat.cast_nonneg (α := ℝ) N])
    exact ⟨_,by exact_mod_cast (show (N:ℝ) ≤ ((⌊t⌋₊+1:ℕ):ℝ) by linarith [e.1]),
      e.1,by linarith [e.2.1]⟩)
  rintro (g|g)
  · obtain ⟨N,h⟩ := definition_3_6_1_i.mp g 0
    obtain ⟨n,hn,k⟩ := (t N).2
    exact (h _ hn).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  · obtain ⟨N,h⟩ := definition_3_6_1_ii.mp g 0
    obtain ⟨n,hn,k⟩ := (t N).1
    exact (h _ hn).not_ge (mul_nonneg (by positivity) (by linarith))
-- 100:46-47 FiniteProductAtInfinity
theorem exercise_3_6_6 (h : definition_3_6_1 x) (g : Lim (x*y) L) : Lim y 0 := by
  have t : Lim (fun n => (x n)⁻¹) 0 := h.elim (fun p => tendsto_inv_atTop_zero.comp p)
    (fun p => tendsto_inv_atBot_zero.comp p)
  have q : ∀ᶠ n in atTop, x n ≠ 0 := h.elim
    (fun p => (p.eventually (eventually_gt_atTop 0)).mono fun _ k => k.ne')
    (fun p => (p.eventually (eventually_lt_atBot 0)).mono fun _ k => k.ne)
  have s := g.mul t
  rw [mul_zero] at s
  apply s.congr'
  filter_upwards [q] with n hn
  change x n * y n * (x n)⁻¹ = y n
  field_simp
-- 100:49-50 SmallRatioEscape
theorem exercise_3_6_7_a (_ : ∀ n ≥ 1, 0 < x n) (q : ∀ n ≥ 1, 0 < y n)
    (t : Lim (fun n => x n/y n) 0) (h : Tendsto x atTop atTop) : Tendsto y atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop 1,t.eventually (gt_mem_nhds one_pos)] with n hn e
  exact (div_lt_one (q n hn)).mp e |>.le
-- 100:49-51 SmallRatioBounded
theorem exercise_3_6_7_b (_ : ∀ n ≥ 1, 0 < x n) (q : ∀ n ≥ 1, 0 < y n)
    (t : Lim (fun n => x n/y n) 0) (h : definition_3_2_1 y) : Lim x 0 := by
  apply (exercise_3_2_7 t h).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn using div_mul_cancel₀ _ (q n hn).ne'
-- 376:53-54 QuadraticRootLower
theorem hint_3_6_8 (n : ℕ) : (n:ℝ) < Real.sqrt ((n:ℝ)^2+2) ∧
    (1 ≤ n → Real.sqrt n < Real.sqrt ((n:ℝ)^2+1)/Real.sqrt n) := by
  refine ⟨(Real.lt_sqrt (by positivity)).mpr (by linarith),fun hn => ?_⟩
  rw [lt_div_iff₀ (by positivity),Real.mul_self_sqrt (by positivity)]
  exact (Real.lt_sqrt (by positivity)).mpr (by linarith)
-- 100:53-54 QuadraticRootEscape
theorem exercise_3_6_8_a : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)^2+2)) atTop atTop :=
  tendsto_atTop_mono (fun n => (hint_3_6_8 n).1.le) example_3_6_2_a
-- 100:54-54 RootOverQuadratic
theorem exercise_3_6_8_b : Lim (fun n => Real.sqrt n/((n:ℝ)^2+1)) 0 := by
  apply smallError example_3_1_6_a
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [sub_zero,abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (1:ℝ) ≤ n := by exact_mod_cast hn
  have g : Real.sqrt n ≤ n := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
  nlinarith
-- 100:55-55 RootRatioEscape
theorem exercise_3_6_8_c : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)^2+1)/Real.sqrt n) atTop atTop :=
  tendsto_atTop_mono' _ (eventually_atTop.mpr ⟨1,fun n hn => ((hint_3_6_8 n).2 hn).le⟩) exercise_3_6_4_a
-- 100:55-55 RootSinesOscillate
theorem exercise_3_6_8_d : p066_l32 (fun n => Real.sin (Real.sqrt n)) ∧
    ¬ definition_3_6_1 (fun n => Real.sin (Real.sqrt n)) := by
  have t := sampledSines (fun n => Real.sqrt n) (by
    intro N t h
    have p : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have e := Nat.lt_floor_add_one (t^2)
    have g := Nat.floor_le (sq_nonneg t)
    refine ⟨⌊t^2⌋₊+1,?_,(Real.lt_sqrt (by linarith)).mpr ?_,?_⟩
    · exact_mod_cast (show (N:ℝ) ≤ (⌊t^2⌋₊:ℝ)+1 by nlinarith)
    · push_cast; exact e
    · apply lt_trans _ (show t+1 < t+2*Real.pi/3 by linarith [Real.pi_gt_three])
      rw [Real.sqrt_lt (by positivity) (by linarith)]
      push_cast; nlinarith)
  constructor
  · apply mt theorem_3_5_5.mp
    refine p093_l36.mpr ⟨1,one_pos,fun N => ?_⟩
    obtain ⟨⟨i,hi,u⟩,j,hj,v⟩ := t N
    exact ⟨i,hi,j,hj,(show (1:ℝ) ≤ Real.sin (Real.sqrt i)-Real.sin (Real.sqrt j) by linarith).trans
      (le_abs_self _)⟩
  · rintro (h|h)
    · obtain ⟨n,g⟩ := definition_3_6_1_i.mp h 1
      exact (g _ le_rfl).not_ge (Real.sin_le_one _)
    · obtain ⟨n,g⟩ := definition_3_6_1_ii.mp h (-1)
      exact (g _ le_rfl).not_ge (Real.neg_one_le_sin _)
-- 100:57-58 LargeRatioEscape
theorem exercise_3_6_9_a (_ : ∀ n ≥ 1, 0 < x n) (q : ∀ n ≥ 1, 0 < y n)
    (t : Tendsto (fun n => x n/y n) atTop atTop) (h : Tendsto y atTop atTop) : Tendsto x atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop 1,t.eventually (eventually_ge_atTop 1)] with n hn e
  exact (one_le_div (q n hn)).mp e
-- 100:57-59 LargeRatioBounded
theorem exercise_3_6_9_b (p : ∀ n ≥ 1, 0 < x n) (q : ∀ n ≥ 1, 0 < y n)
    (t : Tendsto (fun n => x n/y n) atTop atTop) (h : definition_3_2_1 x) : Lim y 0 := by
  exact exercise_3_6_7_b q p (by simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp t) h
-- 100:61-61 PositiveLinearRate
theorem exercise_3_6_10 (g : Lim (fun n => x n/n) L) (p : 0 < L) : Tendsto x atTop atTop :=
  tendsto_atTop_mono' _ ((p100_l19 (y := fun n => n) (fun _ _ => by positivity) p g).mono fun _ t => t.1.le)
    ((tendsto_const_mul_atTop_of_pos (by positivity : 0 < L/2)).mpr example_3_6_2_a)

abbrev RootThreshold := @hint_3_6_4_a_corrected
abbrev NegativeThresholdObstruction := @hint_3_6_4_a_counterexample
abbrev RootMinusOneLower := @hint_3_6_4_c
abbrev RootEscapes := @exercise_3_6_4_a
abbrev RootOfSuccessorEscapes := @exercise_3_6_4_b
abbrev RootOfPredecessorEscapes := @exercise_3_6_4_c
abbrev RootQuotientEscapes := @exercise_3_6_4_d
abbrev ScaledSinesOscillate := @exercise_3_6_5
abbrev FiniteProductAtInfinity := @exercise_3_6_6
abbrev SmallRatioEscape := @exercise_3_6_7_a
abbrev SmallRatioBounded := @exercise_3_6_7_b
abbrev QuadraticRootLower := @hint_3_6_8
abbrev QuadraticRootEscape := @exercise_3_6_8_a
abbrev RootOverQuadratic := @exercise_3_6_8_b
abbrev RootRatioEscape := @exercise_3_6_8_c
abbrev RootSinesOscillate := @exercise_3_6_8_d
abbrev LargeRatioEscape := @exercise_3_6_9_a
abbrev LargeRatioBounded := @exercise_3_6_9_b
abbrev PositiveLinearRate := @exercise_3_6_10

end
end Bartle.RealAnalysis.Chapter03
