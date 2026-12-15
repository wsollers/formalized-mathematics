import Bartle.RealAnalysis.Chapter05.IntervalExercises
import Mathlib.Topology.UniformSpace.HeineCantor

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Chapter03 Chapter04
variable {A : Set ℝ} {a b x u ε K : ℝ} {f : ℝ → ℝ}

theorem p148_l47 : ContinuousOn f A ↔
    ∀ ε > 0, ∀ u ∈ A, ∃ d > 0, ∀ x ∈ A, |x-u| < d → |f x-f u| < ε :=
  ⟨fun p ε he u hu => (definition_5_1_1 hu).mp (p _ hu) ε he,
    fun p u hu => (definition_5_1_1 hu).mpr fun ε he => p ε he u hu⟩
theorem p148_l60 (x u ε : ℝ) : |2*x-2*u| = 2*|x-u| ∧ (|x-u| < ε/2 → |2*x-2*u| < ε) := by
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact ⟨rfl,by intro; linarith⟩
theorem p148_l67 (hx : 0 < x) (hu : 0 < u) :
    1/x-1/u = (u-x)/(u*x) ∧ |1/x-1/u| = |x-u|/(u*x) := by
  have e : 1/x-1/u = (u-x)/(u*x) := by field_simp
  exact ⟨e,by rw [e,abs_div,abs_of_pos (mul_pos hu hx),abs_sub_comm]⟩
theorem p149_l03 (hu : 0 < u) (he : 0 < ε) (h : |x-u| < min (u/2) (u^2*ε/2)) :
    u/2 < x ∧ x < 3*u/2 ∧ 1/x < 2/u ∧ |1/x-1/u| ≤ (2/u^2)*|x-u| ∧ |1/x-1/u| < ε := by
  obtain ⟨l,r⟩ := lt_min_iff.mp h
  rw [abs_lt] at l
  have hx : 0 < x := by linarith
  rw [(p148_l67 hx hu).2]
  refine ⟨by linarith,by linarith,by field_simp; linarith,?_,?_⟩
  · field_simp; nlinarith [mul_nonneg (abs_nonneg (x-u)) (show 0 ≤ 2*x-u by linarith)]
  · rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos (mul_pos he hu) (show 0 < x-u/2 by linarith)]
theorem p149_l19 (hu : 0 < u) (he : 0 < ε) (h : |x-u| < min (u/3) (2*u^2*ε/3)) :
    |1/x-1/u| < ε := by
  obtain ⟨l,r⟩ := lt_min_iff.mp h
  rw [abs_lt] at l
  have hx : 0 < x := by linarith
  rw [(p148_l67 hx hu).2,div_lt_iff₀ (mul_pos hu hx)]
  nlinarith [mul_pos (mul_pos he hu) (show 0 < x-2*u/3 by linarith)]
theorem p149_l13 (he : 0 < ε) :
    IsGLB ((fun u => min (u/2) (u^2*ε/2)) '' Ioi (0:ℝ)) 0 ∧
    IsGLB ((fun u => min (u/3) (2*u^2*ε/3)) '' Ioi (0:ℝ)) 0 := by
  constructor <;> constructor
  all_goals first
    | rintro _ ⟨y,hy,rfl⟩; change 0 < y at hy; positivity
    | intro y hy; by_contra! h; have t := hy (mem_image_of_mem _ (show y ∈ Ioi 0 from h))
      simp only [le_min_iff] at t; linarith

abbrev width (u ε : ℝ) := u-u/(1+ε*u)
abbrev works (u ε d : ℝ) := ∀ x > 0, |x-u| < d → |1/x-1/u| < ε
theorem figure_5_4_1 (hu : 0 < u) (he : 0 < ε) :
    IsGreatest {d | 0 < d ∧ works u ε d} (width u ε) ∧ width u ε < u := by
  have D : 0 < 1+ε*u := by positivity
  have l : u/(1+ε*u) < u := (div_lt_iff₀ D).mpr (by nlinarith [mul_pos he (sq_pos_of_pos hu)])
  refine ⟨⟨⟨sub_pos.mpr l,fun x hx h => ?_⟩,?_⟩,sub_lt_self _ (by positivity)⟩
  · rw [(p148_l67 hx hu).2,div_lt_iff₀ (by positivity)]
    unfold width at h
    have B : |x-u|+u/(1+ε*u) < u := by linarith
    have C := (div_lt_iff₀ D).mp (show u/(1+ε*u) < u-|x-u| by linarith)
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (x-u)) (mul_pos he hu).le]
  · intro d hd
    by_contra! E
    have H := hd.2 (u/(1+ε*u)) (by positivity) (by rw [abs_sub_comm,abs_of_pos (sub_pos.mpr l)]; exact E)
    rw [show 1/(u/(1+ε*u))-1/u = ε by field_simp; ring,abs_of_pos he] at H
    exact lt_irrefl _ H
theorem figure_5_4_2 (he : 0 < ε) : width (1/2) ε < width 2 ε ∧
    ∀ d : ℝ → ℝ, (∀ u > 0, 0 < d u ∧ works u ε (d u)) → Tendsto d (𝓝[>] 0) (𝓝 0) := by
  refine ⟨by unfold width; field_simp; nlinarith [sq_pos_of_pos he],fun d h => ?_⟩
  have e : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    (e.mono fun u hu => (h u hu).1.le) (e.mono fun u hu =>
      ((figure_5_4_1 hu he).1.2 (h u hu)).trans (figure_5_4_1 hu he).2.le)

theorem definition_5_4_1 : UniformContinuousOn f A ↔
    ∀ ε > 0, ∃ d > 0, ∀ x ∈ A, ∀ u ∈ A, |x-u| < d → |f x-f u| < ε := by
  simp only [Metric.uniformContinuousOn_iff,Real.dist_eq]
theorem p149_l75 (h : UniformContinuousOn f A) : ContinuousOn f A := h.continuousOn

abbrev BadPairs (f : ℝ → ℝ) (A : Set ℝ) :=
  ∃ ε > 0, ∀ d > 0, ∃ x ∈ A, ∃ y ∈ A, |x-y| < d ∧ ε ≤ |f x-f y|
abbrev BadPaths (f : ℝ → ℝ) (A : Set ℝ) :=
  ∃ ε > 0, ∃ x y : SeqR, Lim (x-y) 0 ∧ ∀ n ≥ 1, x n ∈ A ∧ y n ∈ A ∧ ε ≤ |f (x n)-f (y n)|
theorem theorem_5_4_2_ii : ¬ UniformContinuousOn f A ↔ BadPairs f A := by
  rw [definition_5_4_1]; push Not <;> rfl
theorem theorem_5_4_2_iii : ¬ UniformContinuousOn f A ↔ BadPaths f A := by
  rw [theorem_5_4_2_ii]
  constructor
  · rintro ⟨e,he,H⟩
    have pairs (n : ℕ) : ∃ x y, x ∈ A ∧ y ∈ A ∧ |x-y| < 1/((n:ℝ)+1) ∧ e ≤ |f x-f y| := by
      obtain ⟨x,hx,y,hy,k⟩ := H (1/((n:ℝ)+1)) (by positivity)
      exact ⟨x,y,hx,hy,k⟩
    choose x y D using pairs
    refine ⟨e,he,x,y,smallError example_3_1_6_a ?_,fun n _ => ⟨(D n).1,(D n).2.1,(D n).2.2.2⟩⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < n := hn
    rw [Pi.sub_apply,sub_zero]
    exact (D n).2.2.1.le.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  · rintro ⟨e,he,x,y,t,E⟩
    refine ⟨e,he,fun d hd => ?_⟩
    obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop 1).and (p108_l47.mp t d hd)).exists
    exact ⟨_,(E n hn).1,_,(E n hn).2.1,by simpa using h,(E n hn).2.2⟩
theorem theorem_5_4_2_i :
    (¬ UniformContinuousOn f A → BadPairs f A) ∧ (BadPairs f A → BadPaths f A) ∧
    (BadPaths f A → ¬ UniformContinuousOn f A) :=
  ⟨theorem_5_4_2_ii.mp,fun h => theorem_5_4_2_iii.mp (theorem_5_4_2_ii.mpr h),
    theorem_5_4_2_iii.mpr⟩

theorem p150_l14 : ContinuousOn recip (Ioi 0) ∧ ¬ UniformContinuousOn recip (Ioi 0) := by
  refine ⟨example_5_1_6_d,theorem_5_4_2_iii.mpr ⟨1,zero_lt_one,reciprocal,fun n => reciprocal (n+1),?_,?_⟩⟩
  · change Tendsto (fun n : ℕ => 1/(n:ℝ)-1/(n+1:ℕ)) atTop (𝓝 0)
    simpa [Function.comp_def] using example_3_1_6_a.sub (example_3_1_6_a.comp (tendsto_add_atTop_nat 1))
  · intro n hn
    exact ⟨(reciprocalPath.2 _ hn).1,(reciprocalPath.2 _ (by omega : 1 ≤ n+1)).1,
      by simp [recip,p114_l51.2]⟩
theorem theorem_5_4_3 (p : ContinuousOn f (Icc a b)) : UniformContinuousOn f (Icc a b) :=
  isCompact_Icc.uniformContinuousOn_of_continuous p
theorem p150_l29 {v w : SeqR} (h : ContinuousWithinAt f A x) (hx : x ∈ A)
    (a : ∀ n ≥ 1, v n ∈ A) (b : ∀ n ≥ 1, w n ∈ A) (t : Lim v x) (s : Lim (v-w) 0) :
    Lim w x ∧ Lim (f ∘ v) (f x) ∧ Lim (f ∘ w) (f x) := by
  have p : Lim w x := by simpa [Pi.sub_def] using t.sub s
  exact ⟨p,(theorem_5_1_3 hx).mp h _ a t,(theorem_5_1_3 hx).mp h _ b p⟩

def definition_5_4_4 (f : ℝ → ℝ) (A : Set ℝ) := ∃ K > 0,
  ∀ x ∈ A, ∀ y ∈ A, |f x-f y| ≤ K*|x-y|
abbrev Lip := definition_5_4_4
theorem p150_l51 : Lip f A ↔ ∃ K : NNReal, 0 < K ∧ LipschitzOnWith K f A := by
  simp only [lipschitzOnWith_iff_dist_le_mul,Real.dist_eq]
  exact ⟨fun ⟨K,h,H⟩ => ⟨⟨K,h.le⟩,h,H⟩,fun ⟨K,h,H⟩ => ⟨K,h,H⟩⟩
theorem p151_l03 : Lip f A ↔ ∃ K > 0, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → |(f x-f y)/(x-y)| ≤ K := by
  constructor
  · rintro ⟨K,h,H⟩
    exact ⟨K,h,fun x hx y hy e => by rw [abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr e))]; exact H x hx y hy⟩
  · rintro ⟨K,h,H⟩
    refine ⟨K,h,fun x hx y hy => ?_⟩
    rcases eq_or_ne x y with rfl|e
    · simp
    · simpa [abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr e))] using H x hx y hy e
theorem theorem_5_4_5 (h : Lip f A) : UniformContinuousOn f A := by
  obtain ⟨K,h,H⟩ := h
  exact definition_5_4_1.mpr fun ε he => ⟨ε/K,by positivity,fun x hx y hy t =>
    (H x hx y hy).trans_lt (by linarith [(lt_div_iff₀ h).mp t])⟩
theorem example_5_4_6_a (hb : 0 < b) :
    (∀ x ∈ Icc (0:ℝ) b, ∀ y ∈ Icc (0:ℝ) b, |x^2-y^2| ≤ 2*b*|x-y|) ∧
    UniformContinuousOn square (Icc 0 b) ∧ ¬ Lip square (Ici 0) := by
  have H (x : ℝ) (hx : x ∈ Icc 0 b) (y : ℝ) (hy : y ∈ Icc 0 b) : |x^2-y^2| ≤ 2*b*|x-y| := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hx.1 hy.1)]
    exact mul_le_mul_of_nonneg_right (by linarith [hx.2,hy.2]) (abs_nonneg _)
  refine ⟨H,theorem_5_4_5 ⟨2*b,by positivity,H⟩,?_⟩
  rintro ⟨K,h,k⟩
  have t := k (K+1) (by show 0 ≤ K+1; positivity) 0 (mem_Ici.mpr le_rfl)
  simp [square,abs_of_pos (show 0 < K+1 by positivity)] at t
  nlinarith

abbrev AllNonuniformityTests := @theorem_5_4_2_i
abbrev PointDependent := @p148_l47
abbrev DoublingRadius := @p148_l60
abbrev ReciprocalDifference := @p148_l67
abbrev ReciprocalRadius := @p149_l03
abbrev AlternativeRadius := @p149_l19
abbrev VanishingChoices := @p149_l13
abbrev SharpReciprocalWindow := @figure_5_4_1
abbrev ShrinkingWindows := @figure_5_4_2
abbrev UniformRadii := @definition_5_4_1
abbrev UniformImpliesContinuous := @p149_l75
abbrev BadRadiusTest := @theorem_5_4_2_ii
abbrev BadPathTest := @theorem_5_4_2_iii
abbrev ConsecutiveReciprocals := @p150_l14
abbrev UniformOnSegment := @theorem_5_4_3
abbrev PairedSubsequence := @p150_l29
abbrev PositiveLipschitz := @definition_5_4_4
abbrev LipschitzBridge := @p150_l51
abbrev SecantBound := @p151_l03
abbrev LipschitzUniform := @theorem_5_4_5
abbrev SquareSlope := @example_5_4_6_a

end
end Bartle.RealAnalysis.Chapter05
