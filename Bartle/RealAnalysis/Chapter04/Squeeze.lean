import Bartle.RealAnalysis.Chapter04.Algebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! §4.2.8. Two-sided squeezes, with the sign change under division made explicit. -/
namespace Bartle.RealAnalysis.Chapter04
noncomputable section
open Filter Set Topology Real

variable {A : Set ℝ} {x c : ℝ} {f g : ℝ → ℝ}

theorem deletedAccum (c : ℝ) : Accum {c}ᶜ c := by
  simpa only [Set.compl_eq_univ_sdiff] using (p109_l59 (A := univ)).mpr (fullAccum c)

theorem absSqueeze (t : Has A c g 0) (e : ∀ᶠ x in approach A c, |f x| ≤ g x) :
    Has A c f 0 :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using t.neg : Has A c (fun x => -g x) 0)
    t (e.mono fun _ h => (abs_le.mp h).1) (e.mono fun _ h => (abs_le.mp h).2)

theorem p121_l04 (hx : 0 < x) (hu : x ≤ 1) :
    x ≤ x^(1/2:ℝ) ∧ x^(1/2:ℝ) ≤ 1 ∧ x^2 ≤ x^(3/2:ℝ) ∧ x^(3/2:ℝ) ≤ x := by
  have E : x^(3/2:ℝ) = x * x^(1/2:ℝ) := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hx,Real.rpow_one]
  rw [E,← Real.sqrt_eq_rpow]
  have l : x ≤ √x := Real.le_sqrt_of_sq_le (by nlinarith)
  have r : √x ≤ 1 := Real.sqrt_le_one.mpr hu
  exact ⟨l,r,by nlinarith,by nlinarith⟩

theorem example_4_2_8_a : Has (Ioi 0) 0 (fun x => x^(3/2:ℝ)) 0 := by
  have q := inputLim (Ioi 0) 0
  have e : ∀ᶠ x in approach (Ioi 0) 0, x^2 ≤ x^(3/2:ℝ) ∧ x^(3/2:ℝ) ≤ x := by
    filter_upwards [inputs (Ioi 0) 0,q.eventually (gt_mem_nhds zero_lt_one)] with x hx h
    exact (p121_l04 hx.1 (le_of_lt h)).2.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using q.pow 2 :
    Has (Ioi 0) 0 (fun x => x^2) 0) q (e.mono fun _ h => h.1) (e.mono fun _ h => h.2)

theorem p121_l16 (hx : 0 ≤ x) : -x ≤ sin x ∧ sin x ≤ x :=
  abs_le.mp (by simpa [abs_of_nonneg hx] using (Real.abs_sin_le_abs (x := x)))

theorem example_4_2_8_b : Has univ 0 Real.sin 0 :=
  absSqueeze (g := fun x => |x|) (by simpa using (inputLim univ 0).abs)
    (Eventually.of_forall fun _ => Real.abs_sin_le_abs)

theorem p121_l25 (x : ℝ) : 1-x^2/2 ≤ cos x ∧ cos x ≤ 1 :=
  ⟨Real.one_sub_sq_div_two_le_cos,Real.cos_le_one x⟩

theorem lowerParabola (A : Set ℝ) (a : ℝ) : Has A 0 (fun x => 1-x^2/a) 1 := by
  simpa using (((inputLim A 0).pow 2).div_const a).const_sub 1

theorem example_4_2_8_c : Has univ 0 Real.cos 1 :=
  theorem_4_2_7 (fullAccum 0) (lowerParabola _ 2) (h := fun _ => 1)
    tendsto_const_nhds (fun x _ _ => p121_l25 x)

theorem p121_l36 (hx : 0 < x) : -x/2 ≤ (cos x-1)/x ∧ (cos x-1)/x ≤ 0 := by
  obtain ⟨l,r⟩ := p121_l25 x
  rw [le_div_iff₀ hx,div_le_iff₀ hx]
  constructor <;> nlinarith

theorem p121_l39 (hx : x < 0) : 0 ≤ (cos x-1)/x ∧ (cos x-1)/x ≤ -x/2 := by
  obtain ⟨l,r⟩ := p121_l25 x
  rw [le_div_iff_of_neg hx,div_le_iff_of_neg hx]
  constructor <;> nlinarith

def lowerRamp (x : ℝ) := if 0 ≤ x then -x/2 else 0
def upperRamp (x : ℝ) := if 0 ≤ x then 0 else -x/2

theorem p121_l41 : Has {0}ᶜ 0 lowerRamp 0 ∧ Has {0}ᶜ 0 upperRamp 0 ∧
    ∀ x : ℝ, x ≠ 0 → lowerRamp x ≤ (cos x-1)/x ∧ (cos x-1)/x ≤ upperRamp x := by
  have t : Has {0}ᶜ 0 (fun x => |x|) 0 := by simpa using (inputLim {0}ᶜ 0).abs
  have E (x : ℝ) : |-x/2| ≤ |x| := by
    rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg x]
  refine ⟨absSqueeze t (Eventually.of_forall fun x => ?_),
    absSqueeze t (Eventually.of_forall fun x => ?_),fun x hx => ?_⟩
  · unfold lowerRamp
    split
    · exact E x
    · simp
  · unfold upperRamp
    split
    · simp
    · exact E x
  · rcases hx.lt_or_gt with l|r
    · simpa [lowerRamp,upperRamp,not_le.mpr l] using p121_l39 l
    · simpa [lowerRamp,upperRamp,r.le] using p121_l36 r

theorem example_4_2_8_d : Has {0}ᶜ 0 (fun x => (cos x-1)/x) 0 :=
  theorem_4_2_7 (deletedAccum 0) p121_l41.1 p121_l41.2.1 (fun x _ => p121_l41.2.2 x)

theorem p121_l58 (hx : 0 ≤ x) : x-x^3/6 ≤ sin x ∧ sin x ≤ x :=
  ⟨Real.sin_ge_sub_cube hx,(p121_l16 hx).2⟩

theorem p121_l64 (hx : x ≤ 0) : x ≤ sin x ∧ sin x ≤ x-x^3/6 := by
  obtain ⟨l,r⟩ := p121_l58 (neg_nonneg.mpr hx)
  rw [sin_neg] at l r
  constructor <;> linarith

theorem p121_l68 (hx : x ≠ 0) : 1-x^2/6 ≤ sin x/x ∧ sin x/x ≤ 1 := by
  rcases hx.lt_or_gt with l|r
  · obtain ⟨a,b⟩ := p121_l64 l.le
    rw [le_div_iff_of_neg l,div_le_iff_of_neg l]
    constructor <;> linarith
  · obtain ⟨a,b⟩ := p121_l58 r.le
    rw [le_div_iff₀ r,div_le_iff₀ r]
    constructor <;> linarith

theorem example_4_2_8_e : Has {0}ᶜ 0 (fun x => sin x/x) 1 :=
  theorem_4_2_7 (deletedAccum 0) (lowerParabola _ 6) (h := fun _ => 1)
    tendsto_const_nhds (fun _ _ h => p121_l68 h)

theorem p122_l05 (x : ℝ) : -|x| ≤ x*sin (1/x) ∧ x*sin (1/x) ≤ |x| := by
  rw [← abs_le,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

theorem example_4_2_8_f : Has {0}ᶜ 0 (fun x => x*sin (1/x)) 0 :=
  absSqueeze (g := fun x => |x|) (by simpa using (inputLim {0}ᶜ 0).abs)
    (Eventually.of_forall fun x => abs_le.mpr (p122_l05 x))

abbrev ThreeHalvesSandwich := @p121_l04
abbrev ThreeHalvesLimit := @example_4_2_8_a
abbrev SineBounds := @p121_l16
abbrev SineLimit := @example_4_2_8_b
abbrev CosineBounds := @p121_l25
abbrev CosineLimit := @example_4_2_8_c
abbrev CosineRightSlope := @p121_l36
abbrev CosineLeftSlope := @p121_l39
abbrev CosineRamps := @p121_l41
abbrev CosineIncrementLimit := @example_4_2_8_d
abbrev PositiveCubicBound := @p121_l58
abbrev NegativeCubicBound := @p121_l64
abbrev SineRatioBounds := @p121_l68
abbrev SineRatioLimit := @example_4_2_8_e
abbrev DampedSineBounds := @p122_l05
abbrev DampedSineLimit := @example_4_2_8_f

end
end Bartle.RealAnalysis.Chapter04
