import Bartle.RealAnalysis.Chapter04.Sides
import Mathlib.Topology.Algebra.Order.Field

/-! §§4.3.5–9. Infinite output is an order filter, not a real value. -/
namespace Bartle.RealAnalysis.Chapter04
noncomputable section
open Set Filter Topology Real
variable {A : Set ℝ} {c x a : ℝ} {f g : ℝ → ℝ} {F : Filter ℝ}

theorem aboveAll : Tendsto f F atTop ↔ ∀ a, ∀ᶠ x in F, a < f x :=
  ⟨fun h a => h.eventually (eventually_gt_atTop a),fun h => tendsto_atTop.mpr
    fun a => (h a).mono fun _ e => e.le⟩

theorem belowAll : Tendsto f F atBot ↔ ∀ b, ∀ᶠ x in F, f x < b :=
  ⟨fun h b => h.eventually (eventually_lt_atBot b),fun h => tendsto_atBot.mpr
    fun b => (h b).mono fun _ e => e.le⟩

theorem puncturedWindow {P : ℝ → Prop} :
    (∀ᶠ x in approach A c, P x) ↔
      ∃ δ > 0, ∀ x ∈ A, 0 < |x-c| → |x-c| < δ → P x := by
  change {x | P x} ∈ 𝓝[A \ {c}] c ↔ _
  rw [Metric.mem_nhdsWithin_iff]
  constructor
  · rintro ⟨δ,hd,H⟩
    exact ⟨δ,hd,fun x hx hn e => H ⟨by simpa [Metric.mem_ball,Real.dist_eq] using e,
      hx,p110_l44.mp hn⟩⟩
  · rintro ⟨δ,hd,H⟩
    exact ⟨δ,hd,fun x hx => H x hx.2.1 (p110_l44.mpr hx.2.2)
      (by simpa [Metric.mem_ball,Real.dist_eq] using hx.1)⟩

theorem definition_4_3_5_i (_hc : Accum A c) : Tendsto f (approach A c) atTop ↔
    ∀ a, ∃ δ > 0, ∀ x ∈ A, 0 < |x-c| → |x-c| < δ → a < f x := by
  simp only [aboveAll,puncturedWindow]

theorem definition_4_3_5_ii (_hc : Accum A c) : Tendsto f (approach A c) atBot ↔
    ∀ b, ∃ δ > 0, ∀ x ∈ A, 0 < |x-c| → |x-c| < δ → f x < b := by
  simp only [belowAll,puncturedWindow]

theorem p126_l51 (ha : 0 < a) (hx : 0 < |x|) (e : |x| < 1/√a) :
    x^2 < 1/a ∧ a < 1/x^2 := by
  have p : 0 < x^2 := sq_pos_of_ne_zero (abs_pos.mp hx)
  have k : x^2 < 1/a := by
    have l : |x|^2 < (1/√a)^2 := by nlinarith
    rwa [sq_abs,div_pow,one_pow,sq_sqrt ha.le] at l
  exact ⟨k,(lt_one_div ha p).mpr k⟩

theorem example_4_3_6_a : Tendsto (fun x => 1/x^2) (approach {0}ᶜ 0) atTop := by
  apply (definition_4_3_5_i (deletedAccum 0)).mpr
  intro a
  let b := max 1 a
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨1/√b,by positivity,fun x _ hn e => ?_⟩
  rw [sub_zero] at hn e
  exact (le_max_right 1 a).trans_lt (p126_l51 hb hn e).2

theorem unboundedOfTop (hc : Accum A c) (t : Tendsto f (approach A c) atTop) :
    ¬ definition_4_2_1 A c f := by
  rintro ⟨r,hr,M,_,B⟩
  obtain ⟨δ,hd,H⟩ := (definition_4_3_5_i hc).mp t M
  obtain ⟨x,hx,hn,he⟩ := definition_4_1_1.mp hc _ (lt_min hr hd)
  obtain ⟨l,u⟩ := lt_min_iff.mp he
  exact (H x hx (p110_l44.mpr hn) u).not_ge ((le_abs_self _).trans (B x hx l))

theorem p126_l22 : ¬ definition_4_2_1 {0}ᶜ 0 (fun x => 1/x^2) ∧
    NoLimit {0}ᶜ 0 (fun x => 1/x^2) := by
  have h := unboundedOfTop (deletedAccum 0) example_4_3_6_a
  exact ⟨h,fun ⟨_,l⟩ => h (theorem_4_2_2 (deletedAccum 0) l)⟩

theorem p127_l01 (ha : 0 < a) {b : ℝ} (hb : b < 0) :
    (∀ x < (0 : ℝ), 1/x < a) ∧ ∀ x > (0 : ℝ), b < 1/x :=
  ⟨fun _ h => (div_neg_of_pos_of_neg zero_lt_one h).trans ha,
    fun _ h => hb.trans (div_pos zero_lt_one h)⟩

theorem example_4_3_6_b :
    ¬ Tendsto (fun x => 1/x) (approach {0}ᶜ 0) atTop ∧
    ¬ Tendsto (fun x => 1/x) (approach {0}ᶜ 0) atBot := by
  constructor
  · intro h
    obtain ⟨δ,hd,H⟩ := (definition_4_3_5_i (deletedAccum 0)).mp h 1
    obtain ⟨x,hx,hn,e⟩ := definition_4_1_1.mp (leftAccum 0) δ hd
    exact lt_asymm ((p127_l01 zero_lt_one neg_one_lt_zero).1 x hx) (H x hn (p110_l44.mpr hn) e)
  · intro h
    obtain ⟨δ,hd,H⟩ := (definition_4_3_5_ii (deletedAccum 0)).mp h (-1)
    obtain ⟨x,hx,hn,e⟩ := definition_4_1_1.mp (rightAccum (le_refl (0:ℝ))) δ hd
    exact lt_asymm ((p127_l01 zero_lt_one neg_one_lt_zero).2 x hx) (H x hn (p110_l44.mpr hn) e)

theorem theorem_4_3_7_a (_hc : Accum A c) (e : ∀ x ∈ A, x ≠ c → f x ≤ g x)
    (p : Tendsto f (approach A c) atTop) : Tendsto g (approach A c) atTop :=
  tendsto_atTop_mono' _ ((inputs A c).mono fun x hx => e x hx.1 hx.2) p

theorem theorem_4_3_7_b (_hc : Accum A c) (e : ∀ x ∈ A, x ≠ c → f x ≤ g x)
    (p : Tendsto g (approach A c) atBot) : Tendsto f (approach A c) atBot :=
  belowAll.mpr fun b => ((belowAll.mp p b).and (inputs A c)).mono fun x hx =>
    (e x hx.2.1 hx.2.2).trans_lt hx.1

theorem definition_4_3_8 (_hc : Accum (A ∩ Ioi c) c) :
    (Tendsto f (fromRight A c) atTop ↔
      ∀ a, ∃ δ > 0, ∀ x ∈ A, 0 < x-c → x-c < δ → a < f x) ∧
    (Tendsto f (fromRight A c) atBot ↔
      ∀ a, ∃ δ > 0, ∀ x ∈ A, 0 < x-c → x-c < δ → f x < a) := by
  constructor <;> simp only [aboveAll,belowAll,rightWindow]

theorem p127_l29 (_hc : Accum (A ∩ Iio c) c) :
    (Tendsto f (fromLeft A c) atTop ↔
      ∀ a, ∃ δ > 0, ∀ x ∈ A, 0 < c-x → c-x < δ → a < f x) ∧
    (Tendsto f (fromLeft A c) atBot ↔
      ∀ a, ∃ δ > 0, ∀ x ∈ A, 0 < c-x → c-x < δ → f x < a) := by
  constructor <;> simp only [aboveAll,belowAll,leftWindow]

theorem example_4_3_9_a :
    Tendsto (fun x : ℝ => 1/x) (𝓝[>] 0) atTop ∧
    Tendsto (fun x : ℝ => 1/x) (𝓝[<] 0) atBot := by
  simp only [one_div]
  exact ⟨tendsto_inv_nhdsGT_zero,tendsto_inv_nhdsLT_zero⟩

theorem figure_4_3_3 (x : ℝ) (hx : x ≠ 0) : 0 < 1/x^2 ∧ 1/(-x)^2 = 1/x^2 ∧
    StrictAntiOn (fun x : ℝ => 1/x^2) (Ioi 0) ∧ StrictMonoOn (fun x : ℝ => 1/x^2) (Iio 0) := by
  refine ⟨by positivity,by rw [neg_sq],?_,?_⟩
  · intro x hx y _ h
    change 0 < x at hx
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  · intro x _ y hy h
    change y < 0 at hy
    exact one_div_lt_one_div_of_lt (sq_pos_of_ne_zero hy.ne) (by nlinarith)

theorem figure_4_3_4 (x : ℝ) : 1/(-x) = -(1/x) ∧
    StrictAntiOn (fun x : ℝ => 1/x) (Ioi 0) ∧ StrictAntiOn (fun x : ℝ => 1/x) (Iio 0) :=
  ⟨div_neg _ _,fun _ hx _ _ h => one_div_lt_one_div_of_lt hx h,
    fun _ _ _ hy h => one_div_lt_one_div_of_neg_of_lt hy h⟩

abbrev PositiveInfiniteLimit := @definition_4_3_5_i
abbrev NegativeInfiniteLimit := @definition_4_3_5_ii
abbrev InverseSquareWindow := @p126_l51
abbrev InverseSquareAtZero := @example_4_3_6_a
abbrev InverseSquareUnbounded := @p126_l22
abbrev ReciprocalSignObstructions := @p127_l01
abbrev ReciprocalNeitherInfinity := @example_4_3_6_b
abbrev InfinityComparisonAbove := @theorem_4_3_7_a
abbrev InfinityComparisonBelow := @theorem_4_3_7_b
abbrev RightInfiniteLimits := @definition_4_3_8
abbrev LeftInfiniteLimits := @p127_l29
abbrev ReciprocalSideInfinities := @example_4_3_9_a
abbrev InverseSquareGraph := @figure_4_3_3
abbrev ReciprocalGraph := @figure_4_3_4

end
end Bartle.RealAnalysis.Chapter04
