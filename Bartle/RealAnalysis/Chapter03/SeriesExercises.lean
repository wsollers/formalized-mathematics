import Bartle.RealAnalysis.Chapter03.Comparison

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology Finset
variable {x y : SeqR} {a : ℝ}

theorem zeroPlateau {f : ℕ → ℕ} (m : StrictMono f) (z : ∀ i, i ∉ Set.range f → x i = 0)
    (k j : ℕ) (p : f k ≤ j) (q : j < f (k+1)) : ps x j = ps x (f k) := by
  induction j,p using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have t : j+1 ∉ Set.range f := by
      rintro ⟨i,e⟩
      rcases le_or_gt i k with h|h
      · have := m.monotone h; omega
      · have := m.monotone (show k+1 ≤ i from h); omega
    rw [(p101_l26 _).2,z _ t,add_zero,ih (by omega)]
-- 376:63-63 NonzeroPartialSubsequence
theorem hint_3_7_1 {f : ℕ → ℕ} (e : f 0 = 0) (m : StrictMono f)
    (z : ∀ i, i ∉ Set.range f → x i = 0) (y' : ∀ k ≥ 1, y k = x (f k)) :
    ps y = ps x ∘ f := by
  funext n
  simp only [Function.comp_apply]
  induction n with
  | zero => simp [e,ps,definition_3_7_1]
  | succ n ih =>
    have q : f n < f (n+1) := m (Nat.lt_succ_self n)
    have b := zeroPlateau m z n (f (n+1)-1) (by omega) (by omega)
    rw [(p101_l26 _).2,ih,y' _ (by omega),← b,← show ps x (f (n+1)) = ps x (f (n+1)-1)+x (f (n+1)) by
      simpa [Nat.sub_add_cancel (show 1 ≤ f (n+1) by omega)] using (p101_l26 x).2 (f (n+1)-1)]

-- 107:7-9 DeleteZeroTerms
theorem exercise_3_7_1 {f : ℕ → ℕ} (e : f 0 = 0) (m : StrictMono f)
    (z : ∀ i, i ∉ Set.range f → x i = 0) (y' : ∀ k ≥ 1, y k = x (f k)) :
    sumsTo x a ↔ sumsTo y a := by
  simp only [sumsTo,p101_l37,hint_3_7_1 e m z y']
  refine ⟨fun t => t.comp m.tendsto_atTop,fun h => ?_⟩
  apply definition_3_1_3.mpr
  intro ε he
  obtain ⟨N,hN,g⟩ := definition_3_1_3.mp h ε he
  refine ⟨f N,hN.trans (m.id_le N),fun j hj => ?_⟩
  have p : ∃ i, j < f i := ⟨j+1,(Nat.lt_succ_self j).trans_le (m.id_le _)⟩
  have t := Nat.find_spec p
  have r : N < Nat.find p := m.lt_iff_lt.mp (hj.trans_lt t)
  let k := Nat.find p-1
  have v : f k ≤ j := le_of_not_gt (Nat.find_min p (show k < Nat.find p by unfold k; omega))
  have w : j < f (k+1) := by rwa [show k+1 = Nat.find p by unfold k; omega]
  rw [zeroPlateau m z _ _ v w]
  exact g k (by unfold k; omega)
-- 107:7-9 FiniteZeroDeletion
theorem exercise_3_7_1_finite (N : ℕ) (h : ∀ i > N, x i = 0) :
    sumsTo x a ↔ (∑ i ∈ (range N).filter (fun i => x (i+1) ≠ 0), x (i+1)) = a := by
  classical
  have s : sumsTo x (ps x N) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [(p101_l26 _).2,h _ (by omega),add_zero,ih]
  have e : (∑ i ∈ (range N).filter (fun i => x (i+1) ≠ 0), x (i+1)) = ps x N := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split <;> simp_all
  rw [e]
  exact ⟨fun g => tendsto_nhds_unique s g,fun g => g ▸ s⟩
-- 107:11-12 FiniteSeriesEdits
theorem exercise_3_7_2 (e : ∀ᶠ n in atTop, x n = y n) : ordered x ↔ ordered y := by
  obtain ⟨N,p⟩ := eventually_atTop.mp e
  have g (n) (hn : N ≤ n) : ps x n-ps y n = ps x N-ps y N := by
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [(p101_l26 _).2,(p101_l26 y).2,p _ (by omega)]; linarith
  constructor
  · rintro ⟨a,h⟩
    exact ⟨_,(h.sub_const (ps x N-ps y N)).congr'
      (eventually_atTop.mpr ⟨N,fun n hn => by linarith [g n hn]⟩)⟩
  rintro ⟨a,h⟩
  exact ⟨_,(h.add_const (ps x N-ps y N)).congr'
    (eventually_atTop.mpr ⟨N,fun n hn => by linarith [g n hn]⟩)⟩
-- 107:12-12 FiniteChangeOfValue
theorem p107_l12 : sumsTo (fun _ => 0) 0 ∧ sumsTo (fun n => if n = 1 then 1 else 0) 1 := by
  constructor
  · change Tendsto (fun n : ℕ => ∑ _i ∈ range n, (0:ℝ)) atTop (𝓝 0)
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  · apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [ps,definition_3_7_1,show 0 < n from hn]

-- 376:64-64 PartialFractionPair
theorem hint_3_7_3_a (a : ℝ) (p : 0 < a) : 1/(a*(a+1)) = 1/a-1/(a+1) := by field_simp; ring
-- 107:14-19 ShiftedReciprocals
theorem exercise_3_7_3_b (p : 0 < a) :
    Lim (p101_l53 0 (fun n => 1/((a+n)*(a+n+1)))) (1/a) ∧ 0 < 1/a := by
  have g : Tendsto (fun n : ℕ => a+n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) example_3_6_2_a
  have t := (tendsto_inv_atTop_zero.comp g).const_sub (1/a)
  rw [sub_zero] at t
  refine ⟨t.congr' ?_,by positivity⟩
  filter_upwards with n
  rw [initialZero]
  simp only [Function.comp_apply]
  induction n with
  | zero => simp [← one_div,hint_3_7_3_a a p]
  | succ n ih =>
    rw [sum_range_succ,← ih,hint_3_7_3_a _ (by positivity)]
    push_cast; simp only [← one_div,← add_assoc]; ring
-- 107:14-19 ShiftOneTelescoping
theorem exercise_3_7_3_a : Lim (p101_l53 0 (fun n => 1/(((n:ℝ)+1)*(n+2)))) 1 := by
  have h := (exercise_3_7_3_b one_pos).1
  rw [div_one] at h
  apply h.congr'
  filter_upwards with n
  unfold p101_l53
  apply sum_congr rfl; intros; ring
-- 107:21-22 ThreeFactorTelescope
theorem exercise_3_7_3_c : sumsTo (fun n => 1/((n:ℝ)*(n+1)*(n+2))) (1/4) := by
  let f : SeqR := fun n => 1/((n:ℝ)*(n+1))/2
  have h : Lim f 0 := by
    have g := (example_3_7_2_c.2.2)
    simpa [f] using (theorem_3_7_3 ⟨1,g⟩).div_const 2
  have g := ((theorem_3_1_9 1).mpr h).const_sub (f 1)
  rw [sub_zero,show f 1 = 1/4 by norm_num [f]] at g
  apply g.congr'
  filter_upwards with n
  rw [← show f 1 = 1/4 by norm_num [f]]
  change f 1 - f (n+1) = _
  rw [← telescoping]
  unfold ps definition_3_7_1
  apply sum_congr rfl
  intro i hi
  unfold f
  push_cast
  field_simp; ring

-- 376:66-66 CosineTermsNotNull
theorem hint_3_7_6_a : ¬ Lim (fun n => Real.cos n) 0 := by
  intro h
  have t : Lim (fun n => Real.cos (2*(n:ℝ))) 0 := by simpa [Function.comp_def] using h.comp evenMono.tendsto_atTop
  have e : (0:ℝ) = 2*0^2-1 := tendsto_nhds_unique t (by
    simp only [Real.cos_two_mul]; exact ((h.pow 2).const_mul 2).sub_const 1)
  norm_num at e
-- 107:29-30 CosineSeriesDiverges
theorem exercise_3_7_6_a : divergent (fun n => Real.cos n) := mt theorem_3_7_3 hint_3_7_6_a
-- 376:67-68 CosineSeriesMajorant
theorem hint_3_7_6_b (n : ℕ) : |Real.cos n/(n:ℝ)^2| ≤ 1/n^2 := by
  rw [abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
-- 107:32-34 WeightedCosines
theorem exercise_3_7_6_b : ordered (fun n => Real.cos n/(n:ℝ)^2) := by
  apply orderedOfSummable
  exact Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    (fun n => by rw [Real.norm_eq_abs]; exact hint_3_7_6_b n)
-- 107:46-47 SquareSeries
theorem exercise_3_7_8 (p : ∀ n ≥ 1, 0 < x n) (t : ordered x) : ordered (fun n => x n^2) := by
  refine theorem_3_7_7_a ?_ t
  filter_upwards [eventually_ge_atTop 1,(theorem_3_7_3 t).eventually (gt_mem_nhds one_pos)] with n hn h
  exact ⟨sq_nonneg _,by nlinarith [p n hn]⟩
-- 107:49-50 SquareRootSeriesFails
theorem exercise_3_7_9 : ∃ u : SeqR, (∀ n ≥ 1, 0 < u n) ∧ ordered u ∧
    divergent (fun n => Real.sqrt (u n)) := by
  refine ⟨fun n => 1/(n:ℝ)^2,fun _ _ => by positivity,example_3_7_6_c,?_⟩
  simp only [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one,Real.sqrt_sq (Nat.cast_nonneg _)]
  exact example_3_7_6_b.2
-- 107:52-53 AdjacentGeometricMeans
theorem exercise_3_7_10 (p : ∀ n ≥ 1, 0 < x n) (t : ordered x) :
    ordered (fun n => Real.sqrt (x n*x (n+1))) := by
  have g : ordered (fun n => x (n+1)) :=
    orderedOfSummable ((summable_nat_add_iff 1).mpr ((orderedNonneg (fun n hn => (p n hn).le)).mp t))
  refine theorem_3_7_7_a ?_ (exercise_3_7_4 t g)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have a := p n hn
  have b := p (n+1) (by omega)
  exact ⟨by positivity,Real.sqrt_le_iff.mpr ⟨add_nonneg a.le b.le,by
    simp only [Pi.add_apply]; nlinarith⟩⟩
-- 376:73-73 ArithmeticMeanMinorant
theorem hint_3_7_11 (p : ∀ n ≥ 1, 0 < x n) (n : ℕ) (hn : 1 ≤ n) : x 1/n ≤ ps x n/n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← (p101_l26 x).1]
  exact (theorem_3_7_5 (fun i hi => (p i hi).le)).1 hn
-- 107:55-56 ArithmeticMeanSeries
theorem exercise_3_7_11 (p : ∀ n ≥ 1, 0 < x n) (_ : ordered x) : divergent (fun n => ps x n/n) := by
  have a := p 1 le_rfl
  refine theorem_3_7_7_b (x := fun n => x 1/n) (eventually_atTop.mpr
    ⟨1,fun n hn => ⟨by positivity,hint_3_7_11 p n hn⟩⟩) ?_
  intro h
  have t := scaleSeries (x 1)⁻¹ h
  have e : (fun n : ℕ => (x 1)⁻¹*(x 1/n)) = recips := by funext n; unfold recips; field_simp
  apply example_3_7_6_b.2
  rw [e] at t
  exact t

abbrev NonzeroPartialSubsequence := @hint_3_7_1
abbrev DeleteZeroTerms := @exercise_3_7_1
abbrev FiniteZeroDeletion := @exercise_3_7_1_finite
abbrev FiniteSeriesEdits := @exercise_3_7_2
abbrev FiniteChangeOfValue := @p107_l12
abbrev PartialFractionPair := @hint_3_7_3_a
abbrev ShiftedReciprocals := @exercise_3_7_3_b
abbrev ShiftOneTelescoping := @exercise_3_7_3_a
abbrev ThreeFactorTelescope := @exercise_3_7_3_c
abbrev CosineTermsNotNull := @hint_3_7_6_a
abbrev CosineSeriesDiverges := @exercise_3_7_6_a
abbrev CosineSeriesMajorant := @hint_3_7_6_b
abbrev WeightedCosines := @exercise_3_7_6_b
abbrev SquareSeries := @exercise_3_7_8
abbrev SquareRootSeriesFails := @exercise_3_7_9
abbrev AdjacentGeometricMeans := @exercise_3_7_10
abbrev ArithmeticMeanMinorant := @hint_3_7_11
abbrev ArithmeticMeanSeries := @exercise_3_7_11

end
end Bartle.RealAnalysis.Chapter03
