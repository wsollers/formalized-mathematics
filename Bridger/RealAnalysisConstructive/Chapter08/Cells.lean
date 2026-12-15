import Bridger.RealAnalysisConstructive.Chapter08.Step
import Bridger.RealAnalysisConstructive.Chapter08.Singular

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real Set Filter Topology MeasureTheory Chapter04 Chapter05 Chapter07

section Transfer
variable {f : ℝ → ℝ} {a b V : ℝ}

lemma startsIntegral (o : a < b) (i : IntervalIntegrable f volume a b)
    (u : Chapter05.LocalUC f (Ioc a b)) (s : Starts f a b V) : V = ∫ x in a..b, f x := by
  have h := intervalIntegral.continuousOn_primitive_interval' i right_mem_uIcc
  rw [uIcc_of_le o.le] at h
  have t := ((h a ⟨le_rfl,o.le⟩).tendsto.mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT o) Ioc_subset_Icc_self))).neg
  rw [← intervalIntegral.integral_symm b a] at t
  apply tendsto_nhds_unique s
  apply t.congr'
  filter_upwards [Ioc_mem_nhdsGT o] with x j
  rw [areaEq j.2 (ucCont (u j ⟨o,le_rfl⟩)),intervalIntegral.integral_symm b x]

lemma endsIntegral (o : a < b) (i : IntervalIntegrable f volume a b)
    (u : Chapter05.LocalUC f (Ico a b)) (s : Ends f a b V) : V = ∫ x in a..b, f x := by
  have h := intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc
  rw [uIcc_of_le o.le] at h
  have t := (h b ⟨o.le,le_rfl⟩).tendsto.mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT o) Ico_subset_Icc_self))
  apply tendsto_nhds_unique s
  apply t.congr'
  filter_upwards [Ico_mem_nhdsLT o] with x j
  exact (areaEq j.1 (ucCont (u ⟨le_rfl,o⟩ j))).symm

lemma cellIntegral (o : a ≤ b) (i : IntervalIntegrable f volume a b)
    (s : CellValue f a b V) : V = ∫ x in a..b, f x := by
  have splitAt {c : ℝ} (l : a < c) (r : c < b) :
      IntervalIntegrable f volume a c ∧ IntervalIntegrable f volume c b := by
    have t : c ∈ uIcc a b := by rw [uIcc_of_le o]; exact ⟨l.le,r.le⟩
    exact ⟨i.mono_set (uIcc_subset_uIcc_left t),i.mono_set (uIcc_subset_uIcc_right t)⟩
  rcases s with ⟨u,rfl⟩|⟨l,u,v⟩|⟨l,u,v⟩|⟨c,l,r,u,v,x,y,m,n,rfl⟩|⟨u,c,⟨l,r⟩,x,y,m,n,rfl⟩
  · exact areaEq o (ucCont u)
  · exact startsIntegral l i u v
  · exact endsIntegral l i u v
  · obtain ⟨p,q⟩ := splitAt l r
    rw [endsIntegral l p u m,startsIntegral r q v n,intervalIntegral.integral_add_adjacent_intervals p q]
  obtain ⟨p,q⟩ := splitAt l r
  rw [startsIntegral l p (localRestrict u (fun _ j => ⟨j.1,j.2.trans_lt r⟩)) m,
    endsIntegral r q (localRestrict u (fun _ j => ⟨l.trans_le j.1,j.2⟩)) n,
    intervalIntegral.integral_add_adjacent_intervals p q]

theorem p292_l37 (i : IntervalIntegrable f volume a b) (s : RiemannValue f a b V) :
    V = ∫ x in a..b, f x := by
  obtain ⟨n,p,v,w,u,rfl⟩ := s
  have j (k : ℕ) (h : k < n) : IntervalIntegrable f volume (p k) (p (k+1)) :=
    i.mono_set (uIcc_subset_uIcc
      (Icc_subset_uIcc (node w h.le)) (Icc_subset_uIcc (node w h)))
  have e := intervalIntegral.sum_integral_adjacent_intervals (a := p) j
  rw [w.1,w.2.1] at e
  exact (Finset.sum_congr rfl fun k h => cellIntegral (w.2.2 k (Finset.mem_range.mp h))
    (j k (Finset.mem_range.mp h)) (u k (Finset.mem_range.mp h))).trans e

theorem exercise_8_0_5_witnessed (o : a ≤ b) (i : IntervalIntegrable f volume a b)
    {M : ℝ → ℝ} (h : ∀ w, RiemannValue (fun x => f x*sin (w*x)) a b (M w)) :
    Tendsto M atTop (𝓝 0) := by
  have t := exercise_8_0_5_corrected o (fun x => (f x:ℂ)) (castIntegral i)
  have m := ((Complex.continuous_im.tendsto _).comp t).neg
  simp only [Complex.zero_im,neg_zero] at m
  apply m.congr'
  filter_upwards with w
  have k : IntervalIntegrable
      (fun x => Complex.exp (↑(-(w*x))*Complex.I)*(f x:ℂ)) volume a b :=
    (castIntegral i).continuousOn_mul (by fun_prop)
  rw [p292_l37 (i.mul_continuousOn (by fun_prop)) (h w),Function.comp_apply,
    intervalIntegral.integral_of_le o,intervalIntegral.integral_of_le o,
    show Complex.im = (RCLike.im : ℂ → ℝ) by rfl,← _root_.integral_im ((intervalIntegrable_iff_integrableOn_Ioc_of_le o).mp k)]
  simp [Complex.exp_im,mul_comm,MeasureTheory.integral_neg]
end Transfer

theorem exercise_8_0_5_obstruction :
    ∃ (f : ℝ → ℝ) (L : ℝ), RiemannValue f 0 π L ∧ ¬ IntervalIntegrable f volume 0 π := by
  obtain ⟨f,L,M,v,m,_,h⟩ := exercise_8_0_5_counterexample
  exact ⟨f,L,v,fun i => h (exercise_8_0_5_witnessed pi_pos.le i m)⟩
abbrev ConditionalCellOutsideL1 := @exercise_8_0_5_obstruction

lemma punctureCell {a b : ℝ} {f g : ℝ → ℝ} (p : a < b)
    (h : Continuous g) (e : EqOn g f (Ioo a b)) :
    CellValue f a b (∫ x in a..b, f x) := by
  obtain ⟨c,i,j⟩ := exists_between p
  have k := contUC (h.continuousOn (s := Icc a b))
  have u : UC f (Ioo a b) := p156_l04.mpr
    (((p156_l04.mp k).mono Ioo_subset_Icc_self).congr e)
  have r := proposition_5_3_2 ⟨i,j⟩ u k e
  have v := (p156_l04.mp r.1).continuousOn
  have l : Icc a b ∈ 𝓝[>] a :=
    mem_of_superset (Ioc_mem_nhdsGT p) Ioc_subset_Icc_self
  have m : Icc a b ∈ 𝓝[<] b :=
    mem_of_superset (Ico_mem_nhdsLT p) Ico_subset_Icc_self
  refine .inr (.inr (.inr (.inr ⟨localOfCont ordConnected_Ioo (p156_l04.mp u).continuousOn,
    c,⟨i,j⟩, -area g c a,area g c b,?_,?_,?_⟩)))
  · apply (((v a ⟨le_rfl,p.le⟩).tendsto.mono_left (nhdsWithin_le_of_mem l)).neg).congr'
    filter_upwards [Ioo_mem_nhdsGT p] with t z
    change -Primitive g c t = area f t c
    rw [r.2.1 z,areaFlip f c t]
  · apply ((v b ⟨p.le,le_rfl⟩).tendsto.mono_left (nhdsWithin_le_of_mem m)).congr'
    filter_upwards [Ioo_mem_nhdsLT p] with t z; exact r.2.1 z
  rw [intervalIntegral.integral_congr_Ioo_of_le p.le e.symm,← areaEq p.le h.continuousOn,
    ← proposition_5_2_1 ordConnected_Icc (ucCont k) (left_mem_Icc.mpr p.le)
      (right_mem_Icc.mpr p.le) ⟨i.le,j.le⟩,areaFlip g a c,neg_neg]

def realSpike (t : ℝ) := if sin t = 0 then (1:ℝ) else 0
theorem p297_l79_cells :
    liftR realSpike = spike ∧ RiemannValue realSpike (-π) π 0 ∧
    RiemannValue (fun t => ‖spike t‖^2) (-π) π 0 := by
  have cell {a b : ℝ} (p : a < b) (h : ∀ x ∈ Ioo a b, sin x ≠ 0) :
      CellValue realSpike a b 0 := by
    have e : EqOn (fun _ => (0:ℝ)) realSpike (Ioo a b) := fun t i => by simp [realSpike,h t i]
    simpa only [intervalIntegral.integral_congr_Ioo_of_le p.le e.symm,
      intervalIntegral.integral_zero] using punctureCell p continuous_const e
  have l := cell (neg_neg_of_pos pi_pos) (fun t j => by
    have s := sin_pos_of_pos_of_lt_pi (neg_pos.mpr j.2) (by linarith [j.1])
    rw [sin_neg] at s; linarith)
  have r := cell pi_pos (fun t j => (sin_pos_of_pos_of_lt_pi j.1 j.2).ne')
  have v : RiemannValue realSpike (-π) π 0 := by
    refine ⟨2,fun i => if i = 0 then -π else if i = 1 then 0 else π,fun _ => 0,
      ⟨rfl,rfl,?_⟩,?_,by simp⟩
    · intro i h; interval_cases i <;> norm_num <;> linarith [pi_pos]
    intro i h; interval_cases i <;> first | exact l | exact r
  have e : (fun t => ‖spike t‖^2) = realSpike := by
    funext t; by_cases h : sin t = 0 <;> simp [spike,realSpike,h]
  refine ⟨?_,v,by rw [e]; exact v⟩
  funext t; by_cases h : sin t = 0 <;> simp [liftR,realSpike,spike,h]
abbrev SpikeHasCellValues := @p297_l79_cells

theorem p308_l22_cells (w : ℝ → ℝ) (c : Continuous w) :
    RiemannValue (fun x => stair x*w x) (-π) π (moment stair w) := by
  let f (x : ℝ) := stair x*w x
  let p (i : ℕ) := if i = 0 then -π else if i = 1 then 0 else π
  let v (i : ℕ) := ∫ x in p i..p (i+1), f x
  have l : CellValue f (-π) 0 (v 0) :=
    punctureCell (neg_neg_of_pos pi_pos) c.neg (by intro t j; simp [f,stairLeft j])
  have r : CellValue f 0 π (v 1) :=
    punctureCell pi_pos c (by intro t j; simp [f,stairRight j])
  refine ⟨2,p,v,⟨rfl,rfl,?_⟩,?_,?_⟩
  · intro i h; interval_cases i <;> norm_num [p] <;> linarith [pi_pos]
  · intro i h; interval_cases i <;> first | exact l | exact r
  have m : 0 ∈ uIcc (-π) π := by rw [uIcc_of_le orderPi]; exact ⟨neg_nonpos.mpr pi_pos.le,pi_pos.le⟩
  have s : Regular f := stairReg.mul_continuousOn c.continuousOn
  simpa [v,p,moment,f,Finset.sum_range_succ] using
    (intervalIntegral.integral_add_adjacent_intervals (s.mono_set (uIcc_subset_uIcc_left m))
      (s.mono_set (uIcc_subset_uIcc_right m))).symm

theorem exercise_8_0_5_cells {a b : ℝ} {f g : ℝ → ℝ} (p : a < b)
    (u : Continuous g) (i : EqOn g f (Ioo a b)) :
    (∀ w : ℝ, CellValue (fun t => f t*sin (w*t)) a b (∫ t in a..b, f t*sin (w*t))) ∧
    Tendsto (fun w : ℝ => ∫ t in a..b, f t*sin (w*t)) atTop (𝓝 0) := by
  have e (w : ℝ) : EqOn (fun t => g t*sin (w*t)) (fun t => f t*sin (w*t)) (Ioo a b) :=
    fun t j => by dsimp only; rw [i j]
  refine ⟨fun w => punctureCell p (u.mul (by fun_prop)) (e w),?_⟩
  have h := exercise_8_0_5_corrected p.le (fun x => (g x:ℂ)) (castIntegral (u.intervalIntegrable ..))
  have m := ((Complex.continuous_im.tendsto _).comp h).neg
  simp only [Complex.zero_im,neg_zero] at m
  apply m.congr'
  filter_upwards with w
  rw [← intervalIntegral.integral_congr_Ioo_of_le p.le (e w),Function.comp_apply,
    show Complex.im = (RCLike.im : ℂ → ℝ) by rfl,← intervalIntegral.intervalIntegral_im (Continuous.intervalIntegrable (by fun_prop) ..)]
  simp [Complex.exp_im,mul_comm,intervalIntegral.integral_neg]

theorem p308_l62_counterexample : (0:ℝ) ∈ Icc 0 0 ∧ U pulse (fun _ => 0) (Icc 0 0) := by
  refine ⟨⟨le_rfl,le_rfl⟩,fun e p => ⟨0,fun n _ t j => ?_⟩⟩
  obtain rfl := le_antisymm j.2 j.1
  simpa [pulse] using p.le
theorem p308_l62_corrected {a b : ℝ} (o : a < b) :
    (∃ f, U pulse f (Icc a b)) ↔ ∀ k : ℤ, k*π ∉ Icc a b := by
  refine ⟨?_,p308_l62 o.le⟩
  rintro ⟨f,h⟩ k i
  have z : f (k*π) = 0 := tendsto_nhds_unique (point h _ i) (by simp [p309_l03])
  have v := theorem_7_1_13 h (fun _ => contUC (by unfold pulse; fun_prop))
  obtain ⟨d,p,r⟩ := v (1/2) (by norm_num)
  have l : ∃ x ∈ Ioo 0 π, x < d ∧ (x+k*π ∈ Icc a b ∨ -x+k*π ∈ Icc a b) := by
    let y := min (d/2) (π/2)
    have j : 0 < y := lt_min (half_pos p) (half_pos pi_pos)
    have t : y < π := (min_le_right ..).trans_lt (half_lt_self pi_pos)
    have w : y < d := (min_le_left ..).trans_lt (half_lt_self p)
    rcases i.2.eq_or_lt with e|e
    · have u := lt_min j (sub_pos.mpr o)
      refine ⟨_,⟨u,(min_le_left ..).trans_lt t⟩,(min_le_left ..).trans_lt w,.inr ?_⟩
      constructor <;> linarith [min_le_right y (b-a)]
    have u := lt_min j (sub_pos.mpr e)
    refine ⟨_,⟨u,(min_le_left ..).trans_lt t⟩,(min_le_left ..).trans_lt w,.inl ?_⟩
    constructor <;> linarith [min_le_right y (b-k*π),i.1]
  obtain ⟨x,j,w,s⟩ := l
  have bnd := (p308_l64 k j).2.2
  have m : |(-1:ℝ)^k| = 1 := by rw [← cos_int_mul_pi,abs_cos_int_mul_pi]
  rcases s with s|s
  · have t := r _ s _ i (by simpa [abs_of_pos j.1] using w)
    rw [tendsto_nhds_unique (point h _ s) bnd,z,sub_zero,m] at t; norm_num at t
  have n : Tendsto (fun n => pulse n (-x+k*π)) atTop (𝓝 (-((-1:ℝ)^k))) := by
    apply bnd.neg.congr'; filter_upwards with n
    rw [pulseShift,pulseShift]; simp [pulse,mul_neg,neg_div,Finset.sum_neg_distrib]
  have t := r _ s _ i (by simpa [abs_of_pos j.1] using w)
  rw [tendsto_nhds_unique (point h _ s) n,z,sub_zero,abs_neg,m] at t; norm_num at t

abbrev ImproperStepProducts := @p308_l22_cells
abbrev DecayOnExtendibleCells := @exercise_8_0_5_cells
abbrev StepSingleton := @p308_l62_counterexample
abbrev StepIntervalCriterion := @p308_l62_corrected

abbrev PartitionComparison := @p292_l37
abbrev CertifiedSineDecay := @exercise_8_0_5_witnessed

end
end Bridger.RealAnalysisConstructive.Chapter08
