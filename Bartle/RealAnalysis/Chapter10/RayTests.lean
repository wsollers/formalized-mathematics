import Bartle.RealAnalysis.Chapter10.Rays

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Real Filter Topology MeasureTheory
open scoped Classical
variable {a b c e L M : ℝ} {f g F : ℝ → ℝ}

def TailSmall (f : ℝ → ℝ) (a : ℝ) := ∀ ε : ℝ, 0 < ε → ∃ K ≥ a, ∀ p ≥ K, ∀ q > p, |GI f p q| < ε

theorem exercise_10_3_2 (h : Prefix f a) : Ray f a ↔ TailSmall f a := by
  constructor
  · rintro ⟨L,k⟩ ε d
    obtain ⟨N,U⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (theorem_10_3_2.mp k).2 _ (half_pos d))
    refine ⟨max a N,le_max_left ..,fun x i y j => ?_⟩
    obtain ⟨p,q⟩ := max_le_iff.mp i; have A := U x q; have B := U y (q.trans j.le)
    rw [Real.dist_eq,(h y (p.trans_lt j)).cut p j.le] at B; rw [Real.dist_eq] at A
    exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp A,abs_lt.mp B])
  intro k
  have A : Cauchy (map (GI f a) atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε d => ?_⟩
    obtain ⟨K,i,U⟩ := k ε d
    refine ⟨GI f a '' Ici K,image_mem_map (Ici_mem_atTop K),?_⟩
    rintro _ ⟨x,p,rfl⟩ _ ⟨y,q,rfl⟩; rw [Real.dist_eq]
    rcases lt_trichotomy x y with j|rfl|j
    · rw [abs_sub_comm,(h y ((i.trans p).trans_lt j)).cut (i.trans p) j.le,add_sub_cancel_left]; exact U _ p _ j
    · simpa
    rw [(h x ((i.trans q).trans_lt j)).cut (i.trans q) j.le,add_sub_cancel_left]; exact U _ q _ j
  obtain ⟨L,T⟩ := CompleteSpace.complete A; exact ⟨L,theorem_10_3_2.mpr ⟨h,T⟩⟩

theorem exercise_10_3_3 (h : Prefix f a) (k : Prefix (fun x => |f x|) a) : RayLeb f a ↔
    ∀ ε : ℝ, 0 < ε → ∃ K ≥ a, ∀ p ≥ K, ∀ q > p, mass f p q < ε := by
  constructor
  · intro H ε d; obtain ⟨K,i,U⟩ := (exercise_10_3_2 k).mp H.2 ε d
    exact ⟨K,i,fun p x q y => (le_abs_self _).trans_lt (U p x q y)⟩
  intro Q; constructor
  · apply (exercise_10_3_2 h).mpr; intro ε d; obtain ⟨K,i,U⟩ := Q ε d
    refine ⟨K,i,fun x p y q => ?_⟩; have r := i.trans p; have w := r.trans_lt q
    exact (absBound q.le ((h _ w).subinterval r q.le le_rfl) ((k _ w).subinterval r q.le le_rfl)
      fun _ _ => le_rfl).trans_lt (U x p y q)
  apply (exercise_10_3_2 k).mpr; intro ε d; obtain ⟨K,i,U⟩ := Q ε d
  refine ⟨K,i,fun x p y q => ?_⟩; have r := i.trans p
  rw [abs_of_nonneg (((k _ (r.trans_lt q)).subinterval r q.le le_rfl).pos q.le (fun _ _ => abs_nonneg _))] <;> exact U x p y q

theorem exercise_10_3_4 (h : Prefix f a) (k : Prefix (fun x => |f x|) a) : RayLeb f a ↔
    ∃ B : ℝ, ∀ x ≥ a, |mass f a x| ≤ B := by
  have P (x) (i : a < x) : Leb f a x := ⟨h _ i,k _ i⟩
  constructor
  · rintro ⟨_,L,H⟩; refine ⟨max L 0,fun x i => ?_⟩
    rcases i.eq_or_lt with rfl|i
    · simp [mass]
    rw [abs_of_nonneg (theorem_10_2_10_i i.le (P x i))]; apply le_trans _ (le_max_left ..)
    apply ge_of_tendsto (theorem_10_3_2.mp H).2; filter_upwards [eventually_gt_atTop x] with y j
    exact (k _ (i.trans j)).inc (fun _ _ => abs_nonneg _) ⟨i.le,j.le⟩ ⟨(i.trans j).le,le_rfl⟩ j.le
  rintro ⟨B,U⟩; apply rayBridge.mpr
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded B a _ tendsto_id
  · filter_upwards [eventually_gt_atTop a] with x i
    have A := (le_abs_self _).trans (U x i.le); unfold mass at A
    simpa [localValue i ((p302_l35 i).mpr ((p302_l35 i).mp (P x i)).abs),J] using A
  intro x; rcases lt_or_ge a x with i|i
  · exact IntegrableOn.mono_set ((p302_l35 i).mp (P x i)) Ioc_subset_Icc_self
  simp [Ioc_eq_empty_of_le i]

abbrev rayMass (f : ℝ → ℝ) (a : ℝ) := ∫ x in Ioi a, |f x|
theorem exercise_10_3_5 (h : RayLeb f a) (k : RayLeb g a) : RayLeb (fun t => f t+g t) a ∧
    rayMass (fun t => f t+g t) a ≤ rayMass f a+rayMass g a := by
  have A := rayBridge.mp h; have B := rayBridge.mp k
  refine ⟨rayBridge.mpr (A.add B),?_⟩; unfold rayMass
  rw [← integral_add A.abs B.abs]; exact integral_mono (A.add B).abs (A.abs.add B.abs) (fun x => abs_add_le ..)

theorem logSpan (p : 0 < a) (q : a < b) : HasG (fun t => 1/t) a b (log b-log a) :=
  interiorFTC q (continuousOn_id.log fun t i => (p.trans_le i.1).ne')
    fun t j => by simpa [one_div] using hasDerivAt_log (p.trans j.1).ne'

theorem hint_10_3_6 (p : 1 ≤ a) : GI (fun t => 1/t) a (2*a) = log 2 ∧ 0 < log 2 := by
  have i : 0 < a := by linarith
  rw [(logSpan i (by linarith : a < 2*a)).val (by linarith),log_mul (by norm_num) i.ne']
  exact ⟨by ring,log_pos (by norm_num)⟩

theorem exercise_10_3_6 : ¬ Ray (fun x => 1/x) 1 := by
  rintro ⟨L,H⟩; apply not_tendsto_nhds_of_tendsto_atTop tendsto_log_atTop L
  apply (theorem_10_3_2.mp H).2.congr'; filter_upwards [eventually_gt_atTop (1:ℝ)] with y i
  simpa using (logSpan zero_lt_one i).val i.le

theorem rayCompare (h : Measurable f) (k : RayLeb g a) (m : ∀ x > a, |f x| ≤ g x) : RayLeb f a :=
  rayBridge.mpr ((rayBridge.mp k).mono' h.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono
    fun x j => by simpa using m x j))

theorem exercise_10_3_7 (h : ContinuousOn f (Ici 1)) (m : ∀ x ≥ 1, |f x| ≤ M/x^2) : RayLeb f 1 := by
  have B := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one).const_mul M
  apply rayBridge.mpr; apply B.mono' (h.mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x i
  simpa [rpow_neg (by linarith [show (1:ℝ)<x from i] : 0 ≤ x),div_eq_mul_inv,rpow_two] using m x (le_of_lt i)

theorem sinPrefix (i : 0 < b) : HasG sin 0 b (1-cos b) := by
  simpa [sub_eq_add_neg,add_comm] using interiorFTC (F := fun x => -cos x) (f := sin) i (by fun_prop)
    (fun t _ => by simpa [Pi.neg_def] using (hasDerivAt_cos t).neg)
theorem cosPrefix (i : 0 < b) : HasG cos 0 b (sin b) := by
  simpa using interiorFTC (F := sin) (f := cos) i continuous_sin.continuousOn (fun t _ => hasDerivAt_sin t)

theorem noPeriodic {F : ℝ → ℝ} (h : Function.Periodic F (2*π)) (p : F a ≠ F b) : ¬ Tendsto F atTop (𝓝 L) := by
  intro T
  have V (x : ℝ) : F x = L := by
    have Y : Tendsto (fun n : ℕ => x+n*(2*π)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => by simpa using (h.nat_mul n x).symm) (T.comp Y)
  exact p ((V a).trans (V b).symm)

theorem exercise_10_3_8 : ¬ Ray cos 0 := by
  rintro ⟨L,H⟩; apply noPeriodic (L := L) sin_periodic (a := 0) (b := π/2) (by simp)
  exact (theorem_10_3_2.mp H).2.congr' ((eventually_gt_atTop 0).mono fun y i => (cosPrefix i).val i.le)

theorem noSin : ¬ Ray sin 0 := by
  rintro ⟨L,H⟩; apply noPeriodic (L := 1-L) cos_periodic (a := 0) (b := π) (by norm_num)
  apply ((theorem_10_3_2.mp H).2.const_sub 1).congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with y i
  rw [(sinPrefix i).val i.le]; ring

abbrev CauchyTails := @exercise_10_3_2
abbrev AbsoluteCauchyTails := @exercise_10_3_3
abbrev BoundedAbsolutePrefixes := @exercise_10_3_4
abbrev RayMassTriangle := @exercise_10_3_5
abbrev HarmonicRayDivergence := @exercise_10_3_6
abbrev InverseSquareMajorant := @exercise_10_3_7
abbrev CosineRayDivergence := @exercise_10_3_8
abbrev DoublingLogTail := @hint_10_3_6

end
end Bartle.RealAnalysis.Chapter10
