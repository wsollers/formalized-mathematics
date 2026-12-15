import Bartle.RealAnalysis.Chapter10.Riesz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Real Filter Topology MeasureTheory
open scoped Classical
variable {a b c : ℝ} {f g : ℝ → ℝ}

theorem hint_10_2_2_a (i : c ∈ Ioo (0:ℝ) 1) :
    HasG (fun t => 1/t^((2:ℝ)/3)) c 1 (3-3*c^((1:ℝ)/3)) := by
  convert! interiorFTC (F := fun t => 3*t^((1:ℝ)/3)) (f := fun t => 1/t^((2:ℝ)/3)) i.2
    (continuousOn_const.mul (continuous_id'.rpow_const fun _ => .inr (by norm_num)).continuousOn) (by
      intro t j; have p := i.1.trans j.1
      convert! (hasDerivAt_rpow_const (p := (1:ℝ)/3) (.inl p.ne')).const_mul 3 using 1
      rw [show (1:ℝ)/3-1 = -(2/3) by norm_num,rpow_neg p.le]; ring) using 1
  simp

theorem exercise_10_2_2_a : HasG (fun t => 1/t^((2:ℝ)/3)) 0 1 3 := by
  apply (leftHake zero_lt_one).mpr; refine ⟨fun _ i => ⟨_,hint_10_2_2_a i⟩,?_⟩
  have C : Continuous (fun t : ℝ => 3-3*t^((1:ℝ)/3)) := continuous_const.sub
    (continuous_const.mul (continuous_id'.rpow_const fun _ => .inr (by norm_num)))
  have T := C.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  simp [zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)] at T
  apply T.congr'; filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t i j
  simpa [one_div] using ((hint_10_2_2_a ⟨i,j⟩).val j.le).symm

theorem hint_10_2_2_b_corrected (i : c ∈ Ioo (0:ℝ) 1) : HasG (fun t => 1/t) c 1 (-log c) := by
  simpa using interiorFTC (F := log) (f := fun t => 1/t) i.2 (continuousOn_id.log fun t j => (i.1.trans_le j.1).ne')
    (fun t j => by simpa [one_div] using hasDerivAt_log (i.1.trans j.1).ne')

theorem hint_10_2_2_b_counterexample : GI (fun x => 1/x) (1/2) 1 ≠ log (1/2) := by
  rw [(hint_10_2_2_b_corrected (by constructor <;> norm_num : (1/2:ℝ) ∈ Ioo 0 1)).val (by norm_num)]
  linarith [log_neg (by norm_num : (0:ℝ)<1/2) (by norm_num)]

theorem exercise_10_2_2_b : Tendsto (fun t => GI (fun x => 1/x) t 1) (𝓝[>] 0) atTop ∧ ¬ G (fun x => 1/x) 0 1 := by
  have T := (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  have H : Tendsto (fun t => GI (fun x => 1/x) t 1) (𝓝[>] 0) atTop := T.congr' (by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with x i j
    exact ((hint_10_2_2_b_corrected ⟨i,j⟩).val j.le).symm)
  exact ⟨H,fun ⟨_,k⟩ => not_tendsto_nhds_of_tendsto_atTop H _ ((leftHake zero_lt_one).mp k).2⟩

theorem hint_10_2_3 (i : c ∈ Ioo (0:ℝ) 1) : HasG (fun x => 1/√(1-x)) 0 c (2-2*√(1-c)) := by
  convert! interiorFTC (F := fun x => -2*√(1-x)) (f := fun x => 1/√(1-x)) i.1 (by fun_prop) (by
    intro t j; convert! (((hasDerivAt_id' t).const_sub 1).sqrt (sub_pos.mpr (j.2.trans i.2)).ne').const_mul (-2) using 1
    ring_nf <;> simp) using 1
  norm_num; ring

theorem exercise_10_2_3 : HasG (fun x => 1/√(1-x)) 0 1 2 := by
  apply (theorem_10_2_1 zero_lt_one).mpr; refine ⟨fun _ i => ⟨_,hint_10_2_3 i⟩,?_⟩
  have C : Continuous (fun x : ℝ => 2-2*√(1-x)) := by fun_prop
  have T := (C.continuousWithinAt (s := Iio 1) (x := 1)).tendsto; simp at T
  apply T.congr'; filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with x i j
  exact ((hint_10_2_3 ⟨j,i⟩).val j.le).symm

theorem exercise_10_2_4 (h : ∀ x ∈ Ioo a b, G f a x) (p : c ∈ Ioo a b) (k : Leb g c b)
    (w : ∀ x ∈ Icc c b, |f x| ≤ g x) : G f a b := by
  obtain ⟨v,_,i,t⟩ := exists_seq_strictMono_tendsto' p.2
  have A : AEStronglyMeasurable f (localVol c b) := by
    have E : Icc c b = insert b (⋃ n, Icc c (v n)) := by
      ext x; simp only [mem_Icc,mem_insert_iff,mem_iUnion]; constructor
      · rintro ⟨r,s⟩; rcases s.eq_or_lt with z|z
        · exact .inl z
        obtain ⟨n,j⟩ := (t.eventually (lt_mem_nhds z)).exists; exact .inr ⟨n,r,j.le⟩
      rintro (rfl|⟨n,r,s⟩); exact ⟨p.2.le,le_rfl⟩; exact ⟨r,s.trans (i n).2.le⟩
    have eq : Icc c b =ᵐ[volume] ⋃ n, Icc c (v n) := by
      rw [E]
      filter_upwards [volume.ae_ne b] with x hx
      apply propext; change x ∈ insert b (⋃ n, Icc c (v n)) ↔ x ∈ ⋃ n, Icc c (v n); simp [hx]
    rw [localVol,Measure.restrict_congr_set eq]
    exact aestronglyMeasurable_iUnion_iff.mpr fun n => ((h _ ⟨p.1.trans (i n).1,(i n).2⟩).subinterval
      p.1.le (i n).1.le le_rfl).meas (i n).1
  have B := ((p302_l35 p.2).mp k).mono' A ((ae_restrict_mem measurableSet_Icc).mono fun x m => by simpa using w x m)
  exact ⟨_,(h _ p).choose_spec.join p.1.le p.2.le (fromBochner p.2 B)⟩

theorem rootL : Leb (fun x => 1/√x) 0 1 := p302_l40 exercise_10_1_18.1 (by intro; intro; positivity)
theorem exercise_10_2_5 : Leb (fun x => 1/√x*sin (1/x)) 0 1 :=
  (theorem_10_2_4 zero_lt_one exercise_10_1_15 rootL.1 fun x _ => by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 1/√x by positivity)]; exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).1

theorem dominated (h : Measurable f) (k : Leb g 0 1) (w : ∀ x ∈ Ioo (0:ℝ) 1, |f x| ≤ g x) : Leb f 0 1 := by
  apply (p302_l35 zero_lt_one).mpr; apply ((p302_l35 zero_lt_one).mp k).mono' h.aestronglyMeasurable
  rw [localVol,ae_restrict_iff' measurableSet_Icc]; filter_upwards [Measure.ae_ne volume (0:ℝ),Measure.ae_ne volume (1:ℝ)] with x p q hx
  simpa using w x ⟨lt_of_le_of_ne hx.1 (Ne.symm p),lt_of_le_of_ne hx.2 q⟩

theorem constL (c : ℝ) : Leb (fun _ => c) 0 1 := exercise_10_2_8 zero_lt_one (theorem_7_2_6 zero_lt_one continuousOn_const)
theorem logL : Leb log 0 1 := by
  have H : G log 0 1 := ⟨_,example_10_1_10_c zero_lt_one⟩
  exact (theorem_10_2_6_b zero_lt_one H).mpr ⟨_,constL 0,fun x i => log_nonpos i.1 i.2⟩

theorem exercise_10_2_6_a : Leb (fun x => x*log x/(1+x^2)) 0 1 :=
  exercise_10_2_8 zero_lt_one (theorem_7_2_6 zero_lt_one (continuous_mul_log.continuousOn.div
    (by fun_prop) fun x _ => by positivity))

theorem exercise_10_2_6_b : Leb (fun x => sin (π*x)/log x) 0 1 := by
  apply dominated (by fun_prop) (constL π); intro x i
  rw [abs_div,abs_of_neg (log_neg i.1 i.2),div_le_iff₀ (neg_pos.mpr (log_neg i.1 i.2)),← sin_pi_sub]
  apply abs_sin_le_abs.trans
  rw [abs_of_pos (by nlinarith [mul_pos pi_pos (sub_pos.mpr i.2)] : 0 < π-π*x)]
  nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos i.1) pi_pos.le]

theorem hint_10_2_6_c {x : ℝ} (p : x ∈ Ioo (0:ℝ) 1) (q : x ≤ 1/2) :
    |log x*log (1-x)| ≤ |log (1/2)*log x| := by
  rw [abs_mul,abs_mul,mul_comm]; apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_of_nonpos (log_nonpos (by linarith) (by linarith [p.1])),abs_of_nonpos (log_nonpos (by norm_num) (by norm_num))]
  exact neg_le_neg (log_le_log (by norm_num) (by linarith))

theorem exercise_10_2_6_c : Leb (fun x => log x*log (1-x)) 0 1 := by
  have H : G (fun x => log (1-x)) 0 1 := ⟨_,interiorFTC (F := fun x => -( (1-x)*log (1-x)-(1-x)))
    zero_lt_one (hint_10_1_13.1.comp (continuous_const.sub continuous_id')).neg.continuousOn fun t i => by
      simpa [Pi.neg_def,Function.comp_def] using ((hint_10_1_13.2 _ (sub_pos.mpr i.2).ne').comp t ((hasDerivAt_id' t).const_sub 1)).neg⟩
  have K := (theorem_10_2_6_b zero_lt_one H).mpr ⟨_,constL 0,fun x i => log_nonpos (by linarith [i.2]) (by linarith [i.1])⟩
  apply dominated (by fun_prop) ((theorem_10_2_5 zero_lt_one logL K 1).2.2.1.scale (log (1/2)))
  intro x i; have n := log_neg i.1 i.2; have m := log_neg (sub_pos.mpr i.2) (by linarith [i.1]); have r := log_neg
    (by norm_num : (0:ℝ)<1/2) (by norm_num)
  rcases le_total x (1/2) with q|q
  · have A := hint_10_2_6_c i q; rw [abs_of_pos (mul_pos_of_neg_of_neg r n)] at A; nlinarith
  have A := hint_10_2_6_c (x := 1-x) (by constructor <;> linarith [i.1,i.2]) (by linarith)
  rw [sub_sub_cancel,mul_comm,abs_of_pos (mul_pos_of_neg_of_neg r m)] at A; nlinarith

theorem logRatio {x : ℝ} (i : x ∈ Ioo (0:ℝ) 1) : |log x/(1-x)| ≤ 1-log x := by
  rw [abs_div,abs_of_neg (log_neg i.1 i.2),abs_of_pos (sub_pos.mpr i.2),div_le_iff₀ (sub_pos.mpr i.2)]
  have A := log_le_sub_one_of_pos (inv_pos.mpr i.1); rw [log_inv] at A
  nlinarith [mul_le_mul_of_nonneg_left A i.1.le,mul_inv_cancel₀ i.1.ne']

theorem exercise_10_2_6_d : Leb (fun x => log x/√(1-x^2)) 0 1 := by
  apply dominated (by fun_prop) ((constL 1).sub logL zero_lt_one); intro x i
  apply le_trans _ (logRatio i); rw [abs_div,abs_div,abs_of_nonneg (sqrt_nonneg _),abs_of_pos (sub_pos.mpr i.2)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (sub_pos.mpr i.2) (le_sqrt_of_sq_le (by nlinarith [i.1,i.2]))

theorem threeHalves {x : ℝ} (i : 0 < x) : x^((3:ℝ)/2) = x*√x := by
  rw [show (3:ℝ)/2=1+1/2 by norm_num,rpow_add i,rpow_one,sqrt_eq_rpow]

theorem exercise_10_2_7_a : Leb (fun x => sin x/x^((3:ℝ)/2)) 0 1 := by
  apply dominated (by fun_prop) rootL; intro x i; rw [threeHalves i.1,abs_div,abs_of_pos (mul_pos i.1 (sqrt_pos.mpr i.1)),← div_div]
  exact div_le_div_of_nonneg_right ((div_le_one i.1).mpr (by simpa [abs_of_pos i.1] using (abs_sin_le_abs (x := x)))) (sqrt_nonneg _)

theorem noReciprocalBound (h : G f 0 1) (p : ∀ x ∈ Icc (0:ℝ) 1, 1/x ≤ f x) : False := by
  have K := (h.nonnegInt zero_lt_one fun x i => (one_div_nonneg.mpr i.1).trans (p x i)).mono'
    (show AEStronglyMeasurable (fun x => 1/x) (localVol 0 1) by fun_prop)
    ((ae_restrict_mem measurableSet_Icc).mono fun x i => by simpa [abs_of_nonneg (show 0 ≤ x from i.1)] using p x i)
  exact exercise_10_1_9 ((p302_l35 zero_lt_one).mpr K).1

theorem exercise_10_2_7_b : ¬ G (fun x => cos x/x^((3:ℝ)/2)) 0 1 := by
  intro H; apply noReciprocalBound (H.scale 2); intro x i
  rcases i.1.eq_or_lt with rfl|p
  · simp [zero_rpow (by norm_num : (3:ℝ)/2 ≠ 0)]
  rw [threeHalves p,← mul_div_assoc,div_le_div_iff₀ p (mul_pos p (sqrt_pos.mpr p))];
  nlinarith [mul_le_mul_of_nonneg_left (show √x ≤ 2*cos x by nlinarith [one_sub_sq_div_two_le_cos (x := x), sqrt_le_one.mpr i.2,i.2]) p.le]

theorem exercise_10_2_7_c : ¬ G (fun x => log x/(x*√(1-x^2))) 0 1 := by
  intro H; apply noReciprocalBound ((H.scale (-2)).add ⟨_,constG 2 0 1⟩); intro x i
  rcases i.1.eq_or_lt with rfl|p
  · norm_num
  have z := log_nonpos i.1 i.2
  rcases le_or_gt (1/2) x with q|q
  · have m := div_nonpos_of_nonpos_of_nonneg z (show 0 ≤ x*√(1-x^2) by positivity)
    linarith [(div_le_iff₀ p).mpr (by linarith : 1 ≤ 2*x)]
  have r := sqrt_pos.mpr (show 0 < 1-x^2 by nlinarith)
  apply le_add_of_le_of_nonneg _ (by norm_num); rw [← mul_div_assoc,div_le_div_iff₀ p (mul_pos p r)]
  nlinarith [mul_le_mul_of_nonneg_left (show √(1-x^2) ≤ -2*log x by nlinarith [sqrt_le_one.mpr (show 1-x^2 ≤ 1 by nlinarith),log_le_sub_one_of_pos p]) p.le]

theorem exercise_10_2_7_d : Leb (fun x => log x/(1-x)) 0 1 :=
  dominated (by fun_prop) ((constL 1).sub logL zero_lt_one) fun _ i => logRatio i

theorem exercise_10_2_7_e : Leb (fun x => log x*sin (1/x)) 0 1 := by
  apply dominated (by fun_prop) (logL.scale (-1)); intro x i
  rw [abs_mul,abs_of_neg (log_neg i.1 i.2),neg_one_mul]; exact mul_le_of_le_one_right (by linarith [log_neg i.1 i.2]) (abs_sin_le_one _)

theorem exercise_10_2_7_f : ¬ G (fun x => 1/(√x*(1-x))) 0 1 := by
  intro H; have N := H.nonnegInt zero_lt_one (fun x i => one_div_nonneg.mpr (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr i.2)))
  have Z := ((dominated (f := fun x => 1/(1-x)) (by fun_prop) ((p302_l35 zero_lt_one).mpr N) fun x i => by
    rw [abs_of_pos (one_div_pos.mpr (sub_pos.mpr i.2))]; exact one_div_le_one_div_of_le
      (mul_pos (sqrt_pos.mpr i.1) (sub_pos.mpr i.2)) (mul_le_of_le_one_left (sub_pos.mpr i.2).le (sqrt_le_one.mpr i.2.le))).1)
  obtain ⟨L,h⟩ := Z
  have T : Tendsto (fun x => -(log (1-x))) (𝓝[<] 1) atTop := (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).comp
    (tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((show Continuous (fun t : ℝ => 1-t) by fun_prop).continuousWithinAt (s := Iio (1:ℝ)) (x := 1)).tendsto,
      (show ∀ᶠ x in 𝓝[<] (1:ℝ), x < 1 from self_mem_nhdsWithin).mono (fun _ h => sub_pos.mpr h)⟩)
  apply not_tendsto_nhds_of_tendsto_atTop T L; apply ((theorem_10_2_1 zero_lt_one).mp h).2.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)] with x i j
  have A := interiorFTC (F := fun t => -log (1-t)) (f := fun t => 1/(1-t)) j
    (((continuousOn_const.sub continuousOn_id).log fun _ k => (sub_pos.mpr (k.2.trans_lt i)).ne').neg) fun t k => by
      simpa [Pi.neg_def, div_eq_mul_inv] using (((hasDerivAt_id' t).const_sub 1).log (sub_pos.mpr (k.2.trans i)).ne').neg
  simpa using A.val j.le

theorem exercise_10_2_9 : Leb (fun x => 1/√x) 0 1 ∧ ¬ Leb (fun x => (1/√x)^2) 0 1 :=
  ⟨rootL,fun h => exercise_10_1_18.2 h.1⟩

abbrev ThirdRootHake := @exercise_10_2_2_a
abbrev LogarithmicHakeFailure := @exercise_10_2_2_b
abbrev ReflectedRootHake := @exercise_10_2_3
abbrev DominatedFinalSegment := @exercise_10_2_4
abbrev OscillatoryRootAbsolute := @exercise_10_2_5
abbrev DampedXLog := @exercise_10_2_6_a
abbrev SineLogQuotient := @exercise_10_2_6_b
abbrev TwoEndpointLogs := @exercise_10_2_6_c
abbrev LogOverCircularRoot := @exercise_10_2_6_d
abbrev SineOverThreeHalves := @exercise_10_2_7_a
abbrev CosineOverThreeHalves := @exercise_10_2_7_b
abbrev LogOverCircularProduct := @exercise_10_2_7_c
abbrev LogOverLinearDistance := @exercise_10_2_7_d
abbrev OscillatoryLog := @exercise_10_2_7_e
abbrev RootTimesLinearPole := @exercise_10_2_7_f
abbrev AbsoluteSquareFailure := @exercise_10_2_9
abbrev ThirdRootSuffix := @hint_10_2_2_a
abbrev ReciprocalSuffixSign := @hint_10_2_2_b_corrected
abbrev ReciprocalSignWitness := @hint_10_2_2_b_counterexample
abbrev ReflectedRootPrefix := @hint_10_2_3
abbrev HalfIntervalLogBound := @hint_10_2_6_c

end
end Bartle.RealAnalysis.Chapter10
