import Bartle.RealAnalysis.Chapter10.Convergence
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Real Filter Topology MeasureTheory
open scoped Classical ENNReal
variable {a b c : ℝ} {f g h w : ℝ → ℝ} {u : ℕ → ℝ → ℝ}

def BookMeas (f : ℝ → ℝ) (a b : ℝ) := ∃ u : ℕ → ℝ → ℝ, (∀ n, Steps (u n) (Icc a b)) ∧
  ∀ᵐ x ∂localVol a b, Tendsto (fun n => u n x) atTop (𝓝 (f x))
abbrev definition_10_4_7 := BookMeas

theorem p318_l74 : BookMeas f a b ↔ ∃ Z ⊆ Icc a b, Null Z ∧ ∃ u : ℕ → ℝ → ℝ,
    (∀ n, Steps (u n) (Icc a b)) ∧ ∀ t ∈ Icc a b \ Z, Tendsto (fun n => u n t) atTop (𝓝 (f t)) := by
  constructor
  · rintro ⟨u,H,T⟩
    rw [localVol,ae_restrict_iff' measurableSet_Icc,ae_iff] at T
    refine ⟨{x ∈ Icc a b | ¬ Tendsto (fun n => u n x) atTop (𝓝 (f x))},fun _ i => i.1,
      coverNull.mpr (by simpa [and_assoc] using T),u,H,fun x i => by_contradiction fun k => i.2 ⟨i.1,k⟩⟩
  rintro ⟨Z,_,h,u,H,T⟩; refine ⟨u,H,?_⟩; rw [localVol,ae_restrict_iff' measurableSet_Icc]
  exact (ae_iff.mpr (show volume {x | ¬ x ∉ Z} = 0 by simpa using coverNull.mp h)).mono fun x j k => T x ⟨k,j⟩

theorem continuousSteps (p : a < b) (C : ∀ n, ContinuousOn (u n) (Icc a b))
    (T : ∀ᵐ x ∂localVol a b, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : BookMeas f a b := by
  choose s H E using fun n : ℕ => theorem_5_4_10 p.le (C n) (show (0:ℝ)<1/(n+1:ℝ) by positivity)
  refine ⟨s,H,?_⟩; filter_upwards [T,ae_restrict_mem measurableSet_Icc] with x i j
  have Z : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have L := i.sub Z; have R := i.add Z; rw [sub_zero] at L; rw [add_zero] at R
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L R
  · exact Eventually.of_forall fun n => by linarith [abs_lt.mp (E n x j)]
  exact Eventually.of_forall fun n => by linarith [abs_lt.mp (E n x j)]

theorem measBridge (p : a < b) : BookMeas f a b ↔ AEStronglyMeasurable f (localVol a b) := by
  constructor
  · rintro ⟨s,H,T⟩; exact aestronglyMeasurable_of_tendsto_ae _ (fun n =>
      (p289_l36 p (.inl (H n))).meas p) T
  intro h
  let v (n : ℕ) (x : ℝ) := clip (-(n:ℝ)) n (f x)
  have J (n : ℕ) : Integrable (v n) (localVol a b) := by
    have C : Continuous (clip (-(n:ℝ)) n) := by unfold clip; fun_prop
    apply (integrable_const (μ := localVol a b) (n:ℝ)).mono' (C.comp_aestronglyMeasurable h)
    apply Eventually.of_forall; intro x; rw [Real.norm_eq_abs,abs_le]; unfold clip
    exact ⟨le_min (neg_le_self (by positivity)) (le_max_left ..),min_le_left ..⟩
  choose s D K using fun n : ℕ => (J n).exists_boundedContinuous_integral_sub_le
    (show 0 < (1/2:ℝ)^n by positivity)
  have P n := (J n).sub (K n)
  have S := summable_geometric_two.of_nonneg_of_le
    (fun n => integral_nonneg (μ := localVol a b) (fun x => norm_nonneg (v n x-s n x))) D
  have A := summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl (fun n => (P n).1) (by
    simp only [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm (P _)]
    simp only [Pi.sub_apply]; rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (fun _ => norm_nonneg _)) S]; finiteness)
  apply continuousSteps (u := fun n => s n) p (fun n => (s n).continuous.continuousOn)
  filter_upwards [A] with t i
  have W : Tendsto (fun n => v n t) atTop (𝓝 (f t)) := by
    apply tendsto_const_nhds.congr'; filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |f t|)] with n j
    unfold v clip; rw [max_eq_right (abs_le.mp j).1,min_eq_right (abs_le.mp j).2]
  simpa using W.sub i.of_norm.tendsto_atTop_zero

theorem theorem_10_4_10 (p : a < b) : BookMeas f a b ↔ ∃ u : ℕ → ℝ → ℝ,
    (∀ n, ContinuousOn (u n) (Icc a b)) ∧ ∀ᵐ x ∂localVol a b, Tendsto (fun n => u n x) atTop (𝓝 (f x)) := by
  refine ⟨fun h => ?_,fun ⟨_,C,T⟩ => continuousSteps p C T⟩
  obtain ⟨s,H,T⟩ := h
  have J (n : ℕ) := (p302_l35 p).mp (exercise_10_2_8 p (theorem_7_2_5 (H n)))
  choose g D K using fun n : ℕ => (J n).exists_boundedContinuous_integral_sub_le
    (show (0:ℝ)<(1/2:ℝ)^n by positivity)
  have P n := (J n).sub (K n)
  have S := summable_geometric_two.of_nonneg_of_le
    (fun n => integral_nonneg (μ := localVol a b) (fun x => norm_nonneg (s n x-g n x))) D
  have A := summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl (fun n => (P n).1) (by
    simp only [eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm (P _)]
    simp only [Pi.sub_apply]; rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (fun _ => norm_nonneg _)) S]; finiteness)
  refine ⟨fun n => g n,fun n => (g n).continuous.continuousOn,?_⟩
  filter_upwards [T,A] with x i j; simpa using i.sub j.of_norm.tendsto_atTop_zero

def forward (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (x : ℝ) :=
  (n+1:ℝ)*(GI f a (min b (x+1/(n+1:ℝ)))-GI f a x)

theorem p320_l42 (p : a < b) (h : G f a b) : (∀ n, ContinuousOn (forward f a b n) (Icc a b)) ∧
    ∀ᵐ x ∂localVol a b, Tendsto (fun n => forward f a b n x) atTop (𝓝 (f x)) := by
  have C := theorem_10_1_11_a p h
  constructor
  · intro n; exact continuousOn_const.mul ((C.comp (by fun_prop) fun x i =>
      ⟨le_min p.le (i.1.trans (le_add_of_nonneg_right (by positivity))),min_le_left ..⟩).sub C)
  rw [localVol,ae_restrict_iff' measurableSet_Icc]
  filter_upwards [theorem_10_1_11_b p h,Measure.ae_ne volume a,Measure.ae_ne volume b] with x d j k i
  have l := lt_of_le_of_ne i.1 j.symm; have r := lt_of_le_of_ne i.2 k
  have D := ((d i).hasDerivAt (Icc_mem_nhds l r)).tendsto_slope_zero_right
  have T : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun n => by show (0:ℝ)<1/(n+1:ℝ); positivity⟩
  apply (D.comp T).congr'; filter_upwards [T.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr r)))] with n w
  unfold forward; rw [min_eq_right (by linarith : x+1/(n+1:ℝ) ≤ b)]; simp [smul_eq_mul]

theorem theorem_10_4_11 (p : a < b) (h : G f a b) : BookMeas f a b :=
  (theorem_10_4_10 p).mpr ⟨_,p320_l42 p h⟩

theorem p319_l03 (p : a < b) (h : Steps f (Icc a b) ∨ ContinuousOn f (Icc a b) ∨ p161_l32 f (Icc a b)) :
    BookMeas f a b := theorem_10_4_11 p (p289_l36 p h)

theorem zeroSteps (p : a < b) (h : ∀ t ∈ Icc a b, Irrational t → f t = 0) : BookMeas f a b := by
  apply p318_l74.mpr
  refine ⟨Icc a b ∩ range Rat.cast,inter_subset_left,coverNull.mpr (measure_mono_null inter_subset_right
    ((countable_range (fun q : ℚ => (q:ℝ))).measure_zero _)),fun _ _ => 0,fun _ => ?_,fun t j => ?_⟩
  · refine ⟨ordConnected_Icc,{Icc a b},finite_singleton _,by simp,?_⟩
    rintro I (rfl : I = Icc a b); exact ⟨ordConnected_Icc,0,fun _ _ => rfl⟩
  rw [h t j.1 (fun k => j.2 ⟨j.1,k⟩)]; exact tendsto_const_nhds

theorem example_10_4_8_a : BookMeas dirichlet 0 1 := zeroSteps zero_lt_one fun _ _ i => if_pos i
theorem example_10_4_8_b : BookMeas popcorn 0 1 := zeroSteps zero_lt_one fun t _ => figure_5_1_2.2 t

theorem example_10_4_8_c : BookMeas (fun x => 1/x) 0 1 ∧ ¬ G (fun x => 1/x) 0 1 := by
  refine ⟨?_,exercise_10_1_9⟩
  let d (n : ℕ) := 1/(n+1:ℝ)
  have P n : 0 < d n := by unfold d; positivity
  have Q n : d n ≤ 1 := by unfold d; rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  choose s H E using fun n => theorem_5_4_10 (Q n) (f := fun x => 1/x)
    (continuousOn_const.div continuousOn_id (fun x i => ((P n).trans_le i.1).ne')) (P n)
  refine ⟨fun n x => if x < d n then 0 else s n x,fun n => ?_,?_⟩
  · obtain ⟨_,J,k,m,w⟩ := H n
    refine ⟨ordConnected_Icc,insert (Ico 0 (d n)) J,k.insert _,?_,?_⟩
    · rw [sUnion_insert,m]; ext x; simp; constructor <;> grind [P n,Q n]
    intro I i; rcases i with rfl|i
    · exact ⟨ordConnected_Ico,0,fun _ j => if_pos j.2⟩
    obtain ⟨r,c,t⟩ := w I i; refine ⟨r,c,fun x j => ?_⟩
    have q : x ∈ Icc (d n) 1 := m ▸ mem_sUnion.mpr ⟨_,i,j⟩; dsimp only; rw [if_neg q.1.not_gt,t _ j]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x i
  rcases i.1.eq_or_lt with rfl|j
  · simp [P]
  apply Metric.tendsto_nhds.mpr; intro e he
  have T : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [T.eventually (gt_mem_nhds he),T.eventually (gt_mem_nhds j)] with n k r
  rw [if_neg r.not_gt,dist_comm,Real.dist_eq]; exact (E n x ⟨r.le,i.2⟩).trans k

theorem example_10_4_8_d (h : BookMeas f a b) (k : f =ᵐ[localVol a b] g) : BookMeas g a b := by
  obtain ⟨u,H,T⟩ := h; exact ⟨u,H,(k.and T).mono fun _ i => i.1 ▸ i.2⟩

theorem theorem_10_4_9_a (p : a < b) (h : BookMeas f a b) (k : BookMeas g a b) (c : ℝ) :
    BookMeas (fun t => c*f t) a b ∧ BookMeas (fun t => |f t|) a b ∧ BookMeas (fun t => f t+g t) a b ∧
    BookMeas (fun t => f t-g t) a b ∧ BookMeas (fun t => f t*g t) a b := by
  simp only [measBridge p] at *; exact ⟨aestronglyMeasurable_const.mul h,continuous_abs.comp_aestronglyMeasurable h,h.add k,h.sub k,h.mul k⟩

theorem theorem_10_4_9_b (h : BookMeas f a b) (k : Continuous g) : BookMeas (g ∘ f) a b := by
  obtain ⟨u,H,T⟩ := h; refine ⟨fun n => g ∘ u n,fun n => ?_,T.mono fun _ i => k.continuousAt.tendsto.comp i⟩
  obtain ⟨o,J,p,m,W⟩ := H n; refine ⟨o,J,p,m,fun I i => ?_⟩
  obtain ⟨r,c,w⟩ := W I i; exact ⟨r,g c,fun _ j => congrArg g (w _ j)⟩

theorem theorem_10_4_9_c (p : a < b) (h : ∀ n, BookMeas (u n) a b)
    (T : ∀ᵐ x ∂localVol a b, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : BookMeas f a b :=
  (measBridge p).mpr (aestronglyMeasurable_of_tendsto_ae _ (fun n => (measBridge p).mp (h n)) T)

def middle (x y z : ℝ) := min (min (max x y) (max y z)) (max z x)
theorem p321_l21 (x y z : ℝ) (p : x ≤ z) : middle x y z = clip x z y := by
  unfold middle clip; simp only [min_def,max_def]; split_ifs <;> linarith

theorem theorem_10_4_12 (p : a < b) (m : BookMeas f a b) : (G f a b ↔ ∃ g w, G g a b ∧ G w a b ∧
    ∀ᵐ x ∂localVol a b, g x ≤ f x ∧ f x ≤ w x) ∧ (∀ g w, G g a b → G w a b →
    (∀ᵐ x ∂localVol a b, g x ≤ f x ∧ f x ≤ w x) → Leb g a b ∨ Leb w a b → Leb f a b) := by
  have R {g w} (l : G g a b) (u : G w a b) (h : ∀ᵐ x ∂localVol a b, g x ≤ f x ∧ f x ≤ w x) :
      Integrable (fun x => f x-g x) (localVol a b) ∧ Integrable (fun x => w x-f x) (localVol a b) := by
    have A := ((finiteValue p).mpr (u.val p.le)).sub ((finiteValue p).mpr (l.val p.le))
    have B := A.positive (h.mono fun _ i => sub_nonneg.mpr (i.1.trans i.2))
    have C := (measBridge p).mp m
    exact ⟨B.mono' (C.sub (l.meas p)) (h.mono fun _ i => by simp [abs_of_nonneg (sub_nonneg.mpr i.1),i.2]),
      B.mono' ((u.meas p).sub C) (h.mono fun _ i => by simp [abs_of_nonneg (sub_nonneg.mpr i.2)]; linarith [i.1])⟩
  refine ⟨⟨fun h => ⟨_,_,h,h,Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩⟩,?_⟩,?_⟩
  · rintro ⟨g,w,l,u,h⟩; simpa using ((p302_l35 p).mpr (R l u h).1).1.add l
  intro g w l u h k; apply (p302_l35 p).mpr
  rcases k with k|k
  · simpa [← Pi.sub_def] using (R l u h).1.add ((p302_l35 p).mp k)
  simpa [← Pi.sub_def] using ((p302_l35 p).mp k).sub (R l u h).2

abbrev StepLimitMeasurability := @definition_10_4_7
abbrev ExplicitNullException := @p318_l74
abbrev ElementaryMeasurableClasses := @p319_l03
abbrev DirichletZeroSteps := @example_10_4_8_a
abbrev ThomaeZeroSteps := @example_10_4_8_b
abbrev CutoffReciprocalSteps := @example_10_4_8_c
abbrev MeasurableAlmostEverywhereChange := @example_10_4_8_d
abbrev MeasurableArithmetic := @theorem_10_4_9_a
abbrev MeasurableContinuousComposition := @theorem_10_4_9_b
abbrev MeasurableAlmostEverywhereLimit := @theorem_10_4_9_c
abbrev ContinuousApproximantCriterion := @theorem_10_4_10
abbrev CompletedMeasureBridge := @measBridge
abbrev GaugeImpliesMeasurable := @theorem_10_4_11
abbrev GaugeMeasurableSandwich := @theorem_10_4_12
abbrev MedianIsClipping := @p321_l21

abbrev ForwardPrimitiveQuotients := @p320_l42

end
end Bartle.RealAnalysis.Chapter10
