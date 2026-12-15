import Bartle.RealAnalysis.Chapter04.Tails

/-! §4.3 exercises 3–5. Nonexistence at a two-sided pole excludes both orders of infinity. -/
namespace Bartle.RealAnalysis.Chapter04
noncomputable section
open Set Filter Topology Real
variable {a x c : ℝ} {A B C : Set ℝ} {f : ℝ → ℝ}

theorem invCriterion {F : Filter ℝ} (p : ∀ᶠ x in F, 0 < f x) :
    Tendsto f F atTop ↔ Tendsto (fun x => 1/f x) F (𝓝 0) := by
  refine ⟨fun h => by simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp h,?_⟩
  intro h
  have t : Tendsto (fun x => 1/f x) F (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,p.mono fun _ hx => div_pos zero_lt_one hx⟩
  simpa [Function.comp_def,one_div] using example_4_3_9_a.1.comp t

theorem exercise_4_3_4 (p : ∀ x > c, 0 < f x) :
    Tendsto f (approach (Ioi c) c) atTop ↔ Has (Ioi c) c (fun x => 1/f x) 0 :=
  invCriterion ((inputs (Ioi c) c).mono fun x hx => p x hx.1)

abbrev invHalf (x : ℝ) := |x|^(-(1/2:ℝ))

theorem invHalf_eq (x : ℝ) : invHalf x = 1/√|x| := by
  rw [invHalf,Real.rpow_neg (abs_nonneg x),← Real.sqrt_eq_rpow,one_div]

theorem hint_4_3_3 (ha : 0 < a) (hp : 0 < x) (e : x < 1/a^2) :
    √x < 1/a ∧ a < invHalf x := by
  have t : √x < 1/a := by
    have h : x < (1/a)^2 := by simpa [div_pow] using e
    exact (Real.sqrt_lt' (by positivity)).mpr h
  rw [invHalf_eq,abs_of_pos hp]
  exact ⟨t,(lt_one_div ha (by positivity)).mpr t⟩

theorem exercise_4_3_3 : Tendsto invHalf (𝓝[>] 0) atTop ∧ Tendsto invHalf (𝓝[<] 0) atTop := by
  have t : Tendsto invHalf (approach {0}ᶜ 0) atTop := by
    apply (definition_4_3_5_i (deletedAccum 0)).mpr
    intro b
    have p : 0 < max 1 b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨1/(max 1 b)^2,by positivity,fun x _ hx h => ?_⟩
    rw [sub_zero] at hx h
    have e := (hint_4_3_3 p hx h).2
    simp only [invHalf,abs_abs] at e
    exact (le_max_right 1 b).trans_lt e
  rw [← rightRay,← leftRay]
  exact ⟨t.mono_left (narrow fun _ h => ne_of_gt h),t.mono_left (narrow fun _ h => ne_of_lt h)⟩

def splitPole (A : Set ℝ) (c : ℝ) (f : ℝ → ℝ) :=
  NoLimit A c f ∧ ¬ Tendsto f (approach A c) atTop ∧ ¬ Tendsto f (approach A c) atBot

theorem oppositeInfinities (hb : Accum B c) (hc : Accum C c) (sb : B ⊆ A) (sc : C ⊆ A)
    (r : Tendsto f (approach B c) atTop) (l : Tendsto f (approach C c) atBot) :
    splitPole A c f := by
  haveI : (approach B c).NeBot := accPt_principal_iff_nhdsWithin.mp hb
  haveI : (approach C c).NeBot := accPt_principal_iff_nhdsWithin.mp hc
  refine ⟨?_,?_,?_⟩
  · rintro ⟨L,h⟩
    exact not_tendsto_nhds_of_tendsto_atTop r L (h.mono_left (narrow sb))
  · intro h
    obtain ⟨x,p,q⟩ := ((aboveAll.mp (h.mono_left (narrow sc)) 0).and (belowAll.mp l 0)).exists
    exact lt_asymm p q
  · intro h
    obtain ⟨x,p,q⟩ := ((aboveAll.mp r 0).and (belowAll.mp (h.mono_left (narrow sb)) 0)).exists
    exact lt_asymm p q

theorem hint_4_3_5_a (ha : 1 < a) (hx : 1 < x) (h : x < a/(a-1)) : a < x/(x-1) := by
  rw [lt_div_iff₀ (by linarith : 0 < a-1)] at h
  rw [lt_div_iff₀ (by linarith)]
  linarith

theorem exercise_4_3_5_a : Tendsto (fun x : ℝ => x/(x-1)) (𝓝[>] 1) atTop := by
  apply aboveAll.mpr
  intro a
  let b := max 2 a
  have h : 1 < b := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left _ _)
  have k : 1 < b/(b-1) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds k)] with x hx e
  exact (le_max_right 2 a).trans_lt (hint_4_3_5_a h hx e)

theorem exercise_4_3_5_b : splitPole {1}ᶜ 1 (fun x => x/(x-1)) := by
  apply oppositeInfinities (rightAccum (le_refl (1:ℝ))) (leftAccum 1)
    (fun _ h => ne_of_gt h) (fun _ h => ne_of_lt h)
  · rw [rightRay]; exact exercise_4_3_5_a
  · have t := inputLim (Iio 1) 1
    have u : Tendsto (fun x => x-1) (approach (Iio 1) 1) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using t.sub_const 1,?_⟩
      exact (inputs (Iio 1) 1).mono fun x hx => mem_Iio.mpr (sub_neg.mpr (mem_Iio.mp hx.1))
    simpa only [Function.comp_def,one_div,div_eq_mul_inv,one_mul] using
      t.pos_mul_atBot zero_lt_one (example_4_3_9_a.2.comp u)

theorem hint_4_3_5_c (hx : 0 < x) : 2/√x < (x+2)/√x :=
  (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)

theorem exercise_4_3_5_c : Tendsto (fun x : ℝ => (x+2)/√x) (𝓝[>] 0) atTop := by
  have t : Tendsto (fun x : ℝ => 2*invHalf x) (𝓝[>] 0) atTop :=
    tendsto_const_nhds.pos_mul_atTop (by norm_num) exercise_4_3_3.1
  refine tendsto_atTop_mono' _ ?_ t
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  change 0 < x at hx
  rw [invHalf_eq,abs_of_pos hx,mul_one_div]
  exact (hint_4_3_5_c hx).le

theorem exercise_4_3_5_d : Tendsto (fun x : ℝ => (x+2)/√x) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ Real.tendsto_sqrt_atTop
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [le_div_iff₀ (by positivity),← sq,Real.sq_sqrt hx.le]
  linarith

abbrev radicalQuotient (x : ℝ) := √(x+1)/x

theorem hint_4_3_5_e (hx : 0 < x) : 1/√x < radicalQuotient x := by
  rw [radicalQuotient,div_lt_div_iff₀ (by positivity) hx,one_mul]
  have l : √x < √(x+1) := sqrt_lt_sqrt hx.le (by linarith)
  nlinarith [mul_lt_mul_of_pos_right l (sqrt_pos.mpr hx),sq_sqrt hx.le]

theorem p130_l41 : Tendsto radicalQuotient (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ ?_ exercise_4_3_3.1
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  change 0 < x at hx
  rw [invHalf_eq,abs_of_pos hx]
  exact (hint_4_3_5_e hx).le

theorem exercise_4_3_5_e : Tendsto radicalQuotient (approach (Ioo (-1) 0) 0) atBot ∧
    splitPole (Ioi (-1) \ {0}) 0 radicalQuotient := by
  have t := inputLim (Ioo (-1) 0) 0
  have p : Has (Ioo (-1) 0) 0 (fun x => √(x+1)) 1 := by simpa using (t.add_const 1).sqrt
  have l : Tendsto (fun x => x) (approach (Ioo (-1) 0) 0) (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨t,(inputs _ _).mono fun _ h => h.1.2⟩
  have u : Tendsto radicalQuotient (approach (Ioo (-1) 0) 0) atBot := by
    change Tendsto (fun x : ℝ => √(x+1)/x) _ _
    simpa only [radicalQuotient,Function.comp_def,div_eq_mul_inv,one_mul] using
      p.pos_mul_atBot zero_lt_one (example_4_3_9_a.2.comp l)
  refine ⟨u,oppositeInfinities (rightAccum (le_refl (0:ℝ)))
    (openIntervalAccum (a := -1) (b := 0) (by norm_num) ⟨by norm_num,le_rfl⟩)
    (fun x hx => ⟨lt_trans (by norm_num : (-1:ℝ) < 0) hx,ne_of_gt hx⟩)
    (fun _ hx => ⟨hx.1,hx.2.ne⟩) ?_ u⟩
  rw [rightRay]
  exact p130_l41

theorem exercise_4_3_5_f : Tendsto radicalQuotient atTop (𝓝 0) := by
  have t := (example_4_3_12_a.1.add example_4_3_12_b.1).sqrt
  rw [zero_add,sqrt_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change √(1/x+1/x^2) = √(x+1)/x
  rw [show 1/x+1/x^2 = (x+1)/x^2 by field_simp,
    sqrt_div (by positivity),sqrt_sq hx.le]

theorem exercise_4_3_5_g : Tendsto (fun x : ℝ => (√x-5)/(√x+3)) atTop (𝓝 1) := by
  have u : Tendsto (fun x : ℝ => √x+3) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) Real.tendsto_sqrt_atTop
  have t := ((tendsto_const_nhds (x := (8:ℝ))).div_atTop u).const_sub 1
  rw [sub_zero] at t
  apply t.congr'
  exact Eventually.of_forall fun x => by field_simp; ring

theorem exercise_4_3_5_h : Tendsto (fun x : ℝ => (√x-x)/(√x+x)) atTop (𝓝 (-1)) := by
  have t := example_4_3_12_a.1.comp Real.tendsto_sqrt_atTop
  have u := (t.sub_const 1).div (t.add_const 1) (by norm_num)
  simp only [Function.comp_def,zero_sub,zero_add,div_one] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have e : 1/√x*x = √x := by
    calc
      _ = 1/√x*(√x*√x) := by rw [← sq,sq_sqrt hx.le]
      _ = √x := by rw [← mul_assoc,div_mul_cancel₀ _ (sqrt_pos.mpr hx).ne',one_mul]
  change (1/√x-1)/(1/√x+1) = _
  rw [← mul_div_mul_right (1/√x-1) (1/√x+1) hx.ne',sub_mul,add_mul,e,one_mul]

abbrev PositiveReciprocalCriterion := @exercise_4_3_4
abbrev InverseHalfThreshold := @hint_4_3_3
abbrev InverseHalfBothSides := @exercise_4_3_3
abbrev PoleCutoffAtOne := @hint_4_3_5_a
abbrev PoleFromAbove := @exercise_4_3_5_a
abbrev PoleAcrossOne := @exercise_4_3_5_b
abbrev RootPoleComparison := @hint_4_3_5_c
abbrev RootPoleFromRight := @exercise_4_3_5_c
abbrev GrowingRootRatio := @exercise_4_3_5_d
abbrev RadicalMinorant := @hint_4_3_5_e
abbrev RadicalPositivePole := @p130_l41
abbrev RadicalAcrossZero := @exercise_4_3_5_e
abbrev RadicalQuotientTail := @exercise_4_3_5_f
abbrev RootOverRootTail := @exercise_4_3_5_g
abbrev RootAgainstLinearTail := @exercise_4_3_5_h

end
end Bartle.RealAnalysis.Chapter04
