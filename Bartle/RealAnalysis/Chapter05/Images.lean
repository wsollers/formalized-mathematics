import Bartle.RealAnalysis.Chapter05.Intermediate

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Real Topology Chapter04
variable {a b : ℝ}
abbrev square (x : ℝ) := x^2
abbrev bell (x : ℝ) := 1/(x^2+1)
abbrev decay (x : ℝ) := 1/(x+1)
abbrev cube (x : ℝ) := x^3

theorem squaresPlus (h : 0 ≤ a) : StrictMonoOn square (Ici a) :=
  fun _ hx _ _ l => pow_lt_pow_left₀ l (h.trans hx) (by decide)
theorem squaresMinus (h : b ≤ 0) : StrictAntiOn square (Iic b) := by
  intro x hx y hy l
  unfold square; nlinarith [show y ≤ 0 from hy.trans h]

theorem exercise_5_3_15 (h : a < b) :
    (0 ≤ a → square '' Ioo a b = Ioo (a^2) (b^2) ∧ square '' Icc a b = Icc (a^2) (b^2)) ∧
    (b ≤ 0 → square '' Ioo a b = Ioo (b^2) (a^2) ∧ square '' Icc a b = Icc (b^2) (a^2)) := by
  have t : ContinuousOn square (Icc a b) := example_5_1_6_c.continuousOn
  constructor
  · intro l
    have m := (squaresPlus l).mono (Icc_subset_Ici_self : Icc a b ⊆ Ici a)
    exact ⟨t.image_Ioo_of_strictMonoOn h.le m,t.image_Icc_of_monotoneOn h.le m.monotoneOn⟩
  · intro l
    have m := (squaresMinus l).mono (Icc_subset_Iic_self : Icc a b ⊆ Iic b)
    exact ⟨t.image_Ioo_of_strictAntiOn h.le m,t.image_Icc_of_antitoneOn h.le m.antitoneOn⟩

theorem hint_5_3_15 (h : a < 0) (k : 0 < b) :
    square '' Ioo a b = Ico 0 (max (a^2) (b^2)) ∧
    square '' Icc a b = Icc 0 (max (a^2) (b^2)) := by
  have t : Continuous square := example_5_1_6_c
  have l : StrictAntiOn square (Icc a 0) := (squaresMinus le_rfl).mono Icc_subset_Iic_self
  have r : StrictMonoOn square (Icc 0 b) := (squaresPlus le_rfl).mono Icc_subset_Ici_self
  rw [show Ioo a b = Ioc a 0 ∪ Ico 0 b by ext; simp; grind,
    show Icc a b = Icc a 0 ∪ Icc 0 b by ext; simp; grind,image_union,image_union,
    t.continuousOn.image_Ioc_of_strictAntiOn h.le l,t.continuousOn.image_Ico_of_strictMonoOn k.le r,
    t.continuousOn.image_Icc_of_antitoneOn h.le l.antitoneOn,
    t.continuousOn.image_Icc_of_monotoneOn k.le r.monotoneOn]
  constructor <;> ext <;> simp [square,lt_max_iff,le_max_iff] <;> tauto

theorem hint_5_3_15_rays (a : ℝ) :
    (0 ≤ a → square '' Ioi a = Ioi (a^2) ∧ square '' Ici a = Ici (a^2)) ∧
    (a ≤ 0 → square '' Iio a = Ioi (a^2) ∧ square '' Iic a = Ici (a^2)) ∧
    ∀ S : Set ℝ, (Ici 0 ⊆ S ∨ Iic 0 ⊆ S) → square '' S = Ici 0 := by
  have t : Continuous square := example_5_1_6_c
  have u : Tendsto square atTop atTop := example_4_3_16_a (by decide : 1 ≤ 2)
  have v : Tendsto square atBot atTop := (example_4_3_16_b (by decide : 1 ≤ 2)).1 (by decide)
  refine ⟨fun h => ⟨t.continuousOn.image_Ioi_of_strictMonoOn (squaresPlus h) u,
    t.continuousOn.image_Ici_of_monotoneOn (squaresPlus h).monotoneOn u⟩,
    fun h => ⟨t.continuousOn.image_Iio_of_strictAntiOn (squaresMinus h) v,
    t.continuousOn.image_Iic_of_antitoneOn (squaresMinus h).antitoneOn v⟩,fun S s => ?_⟩
  refine Subset.antisymm (image_subset_iff.mpr fun x _ => sq_nonneg x) fun y hy => ?_
  rcases s with l|r
  · exact ⟨√y,l (sqrt_nonneg _),sq_sqrt hy⟩
  · exact ⟨-√y,r (neg_nonpos.mpr (sqrt_nonneg _)),by simp [square,sq_sqrt hy]⟩

theorem decayOn : ContinuousOn decay (Ici 0) :=
  continuousOn_const.div (continuousOn_id.add continuousOn_const) fun x hx =>
    ne_of_gt (by change 0 ≤ x at hx; linarith)
theorem decayAnti : StrictAntiOn decay (Ici 0) := fun x hx y _ e =>
  one_div_lt_one_div_of_lt (by change 0 ≤ x at hx; linarith) (by linarith)

theorem exercise_5_3_16 (h : 0 ≤ a) (k : a ≤ b) :
    decay '' Ioo a b = Ioo (decay b) (decay a) ∧
    decay '' Icc a b = Icc (decay b) (decay a) ∧
    decay '' Ico a b = Ioc (decay b) (decay a) ∧
    ∀ S : Set ℝ, bell '' S = decay '' (square '' S) := by
  have s : Icc a b ⊆ Ici 0 := fun _ hx => h.trans hx.1
  have p := decayOn.mono s
  have q := decayAnti.mono s
  exact ⟨p.image_Ioo_of_strictAntiOn k q,p.image_Icc_of_antitoneOn k q.antitoneOn,
    p.image_Ico_of_strictAntiOn k q,fun S => (image_image decay square S).symm⟩
theorem hint_5_3_16 (l : a < b) :
    (a < 0 → 0 < b → bell '' Ioo a b = Ioc (min (bell a) (bell b)) 1) ∧
    (0 < a → bell '' Ioo a b = Ioo (bell b) (bell a)) ∧ bell '' Icc (-1) 1 = Icc (1/2) 1 := by
  have E := (exercise_5_3_16 (a := 0) (b := 1) le_rfl zero_le_one).2.2.2
  constructor
  · intro h k
    rw [E,hint_5_3_15 h k |>.1,(exercise_5_3_16 le_rfl ((sq_nonneg a).trans (le_max_left _ _))).2.2.1]
    have m := decayAnti.antitoneOn
    rcases le_total (a^2) (b^2) with u|u
    · rw [max_eq_right u,min_eq_right (show bell b ≤ bell a from m (mem_Ici.mpr (sq_nonneg _)) (mem_Ici.mpr (sq_nonneg _)) u)]
      simp [decay,bell]
    · rw [max_eq_left u,min_eq_left (show bell a ≤ bell b from m (mem_Ici.mpr (sq_nonneg _)) (mem_Ici.mpr (sq_nonneg _)) u)]
      simp [decay,bell]
  constructor
  · intro h
    rw [E,((exercise_5_3_15 l).1 h.le).1]
    exact (exercise_5_3_16 (sq_nonneg _) ((squaresPlus h.le) (mem_Ici.mpr le_rfl) (mem_Ici.mpr l.le) l).le).1
  · rw [E,(hint_5_3_15 (by norm_num : (-1:ℝ)<0) zero_lt_one).2]
    norm_num only [neg_one_sq,one_pow,max_self]
    rw [(exercise_5_3_16 (a := 0) (b := 1) le_rfl zero_le_one).2.1]
    norm_num [decay]

theorem exercise_5_3_16_rays (h : 0 ≤ a) :
    decay '' Ici a = Ioc 0 (decay a) ∧ decay '' Ioi a = Ioo 0 (decay a) := by
  have E (x : ℝ) (hx : 0 < x) : decay (1/x-1) = x := by simp [decay]
  have H (x : ℝ) (hx : 0 < x) (e : x ≤ decay a) : a ≤ 1/x-1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hx,mul_comm]; exact (le_div_iff₀ (by positivity)).mp e
  constructor
  · refine Subset.antisymm ?_ fun y hy => ⟨_,H y hy.1 hy.2,E y hy.1⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨one_div_pos.mpr (by change a ≤ x at hx; linarith),decayAnti.antitoneOn h (h.trans hx) hx⟩
  · refine Subset.antisymm ?_ fun y hy => ⟨_,?_,E y hy.1⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨one_div_pos.mpr (by change a < x at hx; linarith),decayAnti h (h.trans hx.le) hx⟩
    · change a < 1/y-1
      rw [lt_sub_iff_add_lt,lt_div_iff₀ hy.1,mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hy.2

theorem exercise_5_3_16_cube (a b : ℝ) :
    cube '' Ioo a b = Ioo (a^3) (b^3) ∧ cube '' Icc a b = Icc (a^3) (b^3) ∧
    cube '' Ioi a = Ioi (a^3) ∧ cube '' Ici a = Ici (a^3) ∧ cube '' Iio b = Iio (b^3) ∧
    cube '' Iic b = Iic (b^3) := by
  have t : Continuous cube := continuous_id.pow _
  have m : StrictMono cube := (show Odd 3 by decide).strictMono_pow
  have u : Tendsto cube atTop atTop := example_4_3_16_a (by decide : 1 ≤ 3)
  have v : Tendsto cube atBot atBot := (example_4_3_16_b (by decide : 1 ≤ 3)).2 (by decide)
  exact ⟨t.image_Ioo_of_strictMono m,t.image_Icc_of_strictMono m,
    t.continuousOn.image_Ioi_of_strictMonoOn (m.strictMonoOn _) u,
    t.continuousOn.image_Ici_of_monotoneOn (m.monotone.monotoneOn _) u,
    t.continuousOn.image_Iio_of_strictMonoOn (m.strictMonoOn _) v,
    t.continuousOn.image_Iic_of_monotoneOn (m.monotone.monotoneOn _) v⟩

theorem figure_5_3_4 : Continuous bell ∧ (∀ x, bell (-x) = bell x ∧ 0 < bell x) ∧
    StrictAntiOn bell (Ici 0) ∧ bell 0 = 1 ∧ bell 1 = 1/2 :=
  ⟨continuous_const.div (example_5_1_6_c.add continuous_const) (fun x => by positivity),
    fun x => ⟨by simp [bell],by unfold bell; positivity⟩,
    fun x hx y hy e => decayAnti (sq_nonneg x) (sq_nonneg y) (squaresPlus le_rfl hx hy e),
    by norm_num [bell],by norm_num [bell]⟩
theorem p146_l27 : bell '' Ioo (-1) 1 = Ioc (1/2) 1 ∧ ¬ IsOpen (bell '' Ioo (-1) 1) ∧
    bell '' Ici 0 = Ioc 0 1 ∧ ¬ IsClosed (bell '' Ici 0) := by
  have E : bell '' Ioo (-1) 1 = Ioc (1/2) 1 := by
    convert (hint_5_3_16 (by norm_num : (-1:ℝ)<1)).1 (by norm_num) zero_lt_one using 1 <;> norm_num [bell]
  have H : bell '' Ici 0 = Ioc 0 1 := by
    rw [(exercise_5_3_16 (a := 0) (b := 1) le_rfl zero_le_one).2.2.2,
      (hint_5_3_15_rays 0).2.2 _ (Or.inl Subset.rfl),(exercise_5_3_16_rays le_rfl).1]
    norm_num [decay]
  rw [E,H]
  refine ⟨rfl,fun o => ?_,rfl,fun cl => ?_⟩
  · obtain ⟨d,hd,h⟩ := Metric.isOpen_iff.mp o 1 (by norm_num)
    have q := h (show 1+d/2 ∈ Metric.ball (1:ℝ) d by
      simp [Metric.mem_ball,Real.dist_eq,abs_of_pos hd,abs_of_pos (half_pos hd),half_lt_self hd])
    linarith [q.2]
  · have z := cl.closure_eq
    rw [closure_Ioc zero_ne_one] at z
    have := z ▸ (show (0:ℝ) ∈ Icc 0 1 by norm_num)
    norm_num at this

abbrev SquareIntervals := @exercise_5_3_15
abbrev SquareAcrossZero := @hint_5_3_15
abbrev SquareRays := @hint_5_3_15_rays
abbrev BellIntervals := @exercise_5_3_16
abbrev BellCases := @hint_5_3_16
abbrev BellRays := @exercise_5_3_16_rays
abbrev CubeIntervals := @exercise_5_3_16_cube
abbrev BellGraph := @figure_5_3_4
abbrev ChangedIntervalType := @p146_l27

end
end Bartle.RealAnalysis.Chapter05
