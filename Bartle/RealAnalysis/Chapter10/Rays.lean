import Bartle.RealAnalysis.Chapter10.Unbounded
import Bartle.RealAnalysis.Chapter10.EndpointTests
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Filter Topology Real MeasureTheory
open scoped Classical
variable {a b c L K : ℝ} {f g F : ℝ → ℝ} {E : Set ℝ}

theorem rayUnique (h : HasRay f a L) (k : HasRay f a K) : L = K :=
  tendsto_nhds_unique (theorem_10_3_2.mp h).2 (theorem_10_3_2.mp k).2

theorem example_10_3_3_a (h : HasRay f a L) (k : HasRay g a K) : HasRay (fun x => f x+g x) a (L+K) := by
  obtain ⟨H,T⟩ := theorem_10_3_2.mp h; obtain ⟨J,U⟩ := theorem_10_3_2.mp k
  apply theorem_10_3_2.mpr; refine ⟨fun x i => (H x i).add (J x i),(T.add U).congr' ?_⟩
  filter_upwards [eventually_gt_atTop a] with x i; exact ((((H x i).val i.le).add ((J x i).val i.le)).val i.le).symm

theorem HasRay.scale (h : HasRay f a L) (c : ℝ) : HasRay (fun t => c*f t) a (c*L) := by
  obtain ⟨H,T⟩ := theorem_10_3_2.mp h
  exact theorem_10_3_2.mpr ⟨fun x i => (H x i).scale c,(T.const_mul c).congr' (by
    filter_upwards [eventually_gt_atTop a] with x i; exact ((((H x i).val i.le).scale c).val i.le).symm)⟩

theorem example_10_3_3_b (p : a < c) : HasRay f a L ↔ G f a c ∧ HasRay f c (L-GI f a c) := by
  rw [theorem_10_3_2,theorem_10_3_2]; constructor
  · rintro ⟨H,T⟩; refine ⟨H c p,fun x i => (H x (p.trans i)).subinterval p.le i.le le_rfl,(T.sub_const _).congr' ?_⟩
    filter_upwards [eventually_gt_atTop c] with x i; rw [(H x (p.trans i)).cut p.le i.le]; ring
  rintro ⟨k,H,T⟩
  have J (x) (i : a < x) : G f a x := by
    rcases le_or_gt x c with j|j
    · exact k.subinterval le_rfl i.le j
    exact ((theorem_10_1_8 p j).1).mpr ⟨k,H _ j⟩
  refine ⟨J,?_⟩; have V := T.const_add (GI f a c); rw [add_sub_cancel] at V
  apply V.congr'; filter_upwards [eventually_gt_atTop c] with x i; exact ((J _ (p.trans i)).cut p.le i.le).symm

theorem splitRay (p : a < c) : Ray f a ↔ G f a c ∧ Ray f c := by
  constructor
  · rintro ⟨L,h⟩; obtain ⟨i,j⟩ := (example_10_3_3_b p).mp h; exact ⟨i,_,j⟩
  rintro ⟨h,L,i⟩; exact ⟨L+GI f a c,(example_10_3_3_b p).mpr ⟨h,by simpa using i⟩⟩

theorem theorem_10_3_5 (h : E.Countable) (C : ContinuousOn F (Ici a)) (T : Tendsto F atTop (𝓝 L))
    (D : ∀ x > a, x ∉ E → HasDerivAt F (f x) x) : HasRay f a (L-F a) := by
  have H (x : ℝ) (i : a < x) := theorem_10_1_9 (f := f) i (h.insert a)
    (C.mono Icc_subset_Ici_self) (fun t j k => (D _ (lt_of_le_of_ne j.1 (Ne.symm fun e => k (.inl e)))
      (fun e => k (.inr e))).hasDerivWithinAt)
  exact theorem_10_3_2.mpr ⟨fun _ i => ⟨_,H _ i⟩,(T.sub_const _).congr' (by
    filter_upwards [eventually_gt_atTop a] with x i; exact ((H x i).val i.le).symm)⟩

theorem leftFTC (h : E.Countable) (C : ContinuousOn F (Iic b)) (T : Tendsto F atBot (𝓝 L))
    (D : ∀ x < b, x ∉ E → HasDerivAt F (f x) x) : HasLeft f b (F b-L) := by
  have H (x : ℝ) (i : x < b) := theorem_10_1_9 (f := f) i (h.insert b)
    (C.mono Icc_subset_Iic_self) (fun t j k => (D _ (lt_of_le_of_ne j.2 (fun e => k (.inl e)))
      (fun e => k (.inr e))).hasDerivWithinAt)
  exact p310_l48.mpr ⟨fun _ i => ⟨_,H _ i⟩,(T.const_sub _).congr' (by
    filter_upwards [eventually_lt_atBot b] with x i; exact ((H x i).val i.le).symm)⟩

theorem theorem_10_3_7 (h : E.Countable) (C : Continuous F) (T : Tendsto F atTop (𝓝 L))
    (U : Tendsto F atBot (𝓝 K)) (D : ∀ x ∉ E, HasDerivAt F (f x) x) : HasLine f (L-K) := by
  have H (x y : ℝ) (i : x < y) := theorem_10_1_9 (f := f) i h C.continuousOn fun t _ j => (D _ j).hasDerivWithinAt
  apply theorem_10_3_6.mpr; refine ⟨fun _ _ i => ⟨_,H _ _ i⟩,((T.comp tendsto_snd).sub (U.comp tendsto_fst)).congr' ?_⟩
  filter_upwards [(eventually_lt_atBot (0:ℝ)).prod_mk (eventually_gt_atTop (0:ℝ))] with z i
  exact ((H _ _ (i.1.trans i.2)).val (i.1.trans i.2).le).symm

theorem example_10_3_8_a : HasLine (fun x => 1/(x^2+1)) π := by
  convert! theorem_10_3_7 (f := fun x => 1/(x^2+1)) countable_empty continuous_arctan
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds) (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds) (fun t _ => by simpa [add_comm] using hasDerivAt_arctan t) using 1 <;> simp [Pi.neg_apply, Pi.pow_apply] <;> ring

def gaussianPrimitive (x : ℝ) := if 0 ≤ x then (1-exp (-(x^2)))/2 else -(1-exp (-(x^2)))/2

theorem example_10_3_8_b : HasLine (fun x => |x| * exp (-(x^2))) 1 := by
  have C : Continuous gaussianPrimitive := by
    apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id'
    intro x h; change 0 = x at h; simp [← h]
  have T : Tendsto (fun x : ℝ => exp (-(x^2))) atTop (𝓝 0) := tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)))
  have U : Tendsto (fun x : ℝ => exp (-(x^2))) atBot (𝓝 0) := by simpa [Function.comp_def] using T.comp tendsto_neg_atBot_atTop
  have R : Tendsto gaussianPrimitive atTop (𝓝 (1/2)) := by
    simpa using (((T.const_sub 1).div_const 2).congr' (f₂ := gaussianPrimitive)
      ((eventually_ge_atTop 0).mono fun _ i => (if_pos i).symm))
  have S : Tendsto gaussianPrimitive atBot (𝓝 (-1/2)) := by
    simpa using ((((U.const_sub 1).neg).div_const 2).congr' (f₂ := gaussianPrimitive)
      ((eventually_lt_atBot 0).mono fun _ i => (if_neg i.not_ge).symm))
  rw [show (1:ℝ) = 1/2-(-1/2) by norm_num] -- value only
  apply theorem_10_3_7 (countable_singleton 0) C R S
  intro x i; have A := ((((hasDerivAt_id' x).pow 2).neg.exp).const_sub 1)
  rcases lt_or_gt_of_ne (show x ≠ 0 from i) with r|r
  · rw [abs_of_neg r]; apply HasDerivAt.congr_of_eventuallyEq _ ((gt_mem_nhds r).mono fun _ j => if_neg j.not_ge)
    convert! A.neg.div_const 2 using 1 <;> simp [Pi.neg_apply, Pi.pow_apply] <;> ring
  rw [abs_of_pos r]; apply HasDerivAt.congr_of_eventuallyEq _ ((lt_mem_nhds r).mono fun _ j => if_pos j.le)
  convert! A.div_const 2 using 1 <;> simp [Pi.neg_apply, Pi.pow_apply] <;> ring

theorem localValue (p : a < b) (h : Leb f a b) : GI f a b = J f a b := by
  rw [h.val p,J,intervalIntegral.integral_of_le p.le,localVol,integral_Icc_eq_integral_Ioc]

theorem rayFromInt (h : IntegrableOn f (Ioi a)) : HasRay f a (∫ t in Ioi a, f t) := by
  have H (y : ℝ) (i : a < y) : Leb f a y := (p302_l35 i).mpr
    ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr (h.mono_set Ioc_subset_Ioi_self))
  exact theorem_10_3_2.mpr ⟨fun _ i => (H _ i).1,(intervalIntegral_tendsto_integral_Ioi a h tendsto_id).congr'
    ((eventually_gt_atTop a).mono fun x i => (localValue i (H x i)).symm)⟩

theorem lineFromInt (h : Integrable f) : HasLine f (∫ t, f t) := by
  have H (x y : ℝ) (i : x < y) : Leb f x y := (p302_l35 i).mpr h.integrableOn
  exact theorem_10_3_6.mpr ⟨fun _ _ i => (H _ _ i).1,(intervalIntegral_tendsto_integral h tendsto_fst tendsto_snd).congr'
    (((eventually_lt_atBot (0:ℝ)).prod_mk (eventually_gt_atTop (0:ℝ))).mono fun z i =>
      (localValue (i.1.trans i.2) (H _ _ (i.1.trans i.2))).symm)⟩

theorem rayBridge : RayLeb f a ↔ IntegrableOn f (Ioi a) := by
  refine ⟨?_,fun h => ⟨⟨_,rayFromInt h⟩,⟨_,rayFromInt h.abs⟩⟩⟩
  rintro ⟨⟨_,h⟩,⟨L,k⟩⟩
  have H (x : ℝ) (i : a < x) : Leb f a x := ⟨(theorem_10_3_2.mp h).1 x i,(theorem_10_3_2.mp k).1 x i⟩
  apply integrableOn_Ioi_of_intervalIntegral_norm_tendsto L a _ tendsto_id
  · apply (theorem_10_3_2.mp k).2.congr'; filter_upwards [eventually_gt_atTop a] with x i
    simpa [J] using localValue i ((p302_l35 i).mpr ((p302_l35 i).mp (H x i)).abs)
  intro x; rcases lt_or_ge a x with i|i
  · exact IntegrableOn.mono_set ((p302_l35 i).mp (H x i)) Ioc_subset_Icc_self
  simp [Ioc_eq_empty_of_le i]

theorem example_10_3_4_a {r : ℝ} (p : 1 < r) : HasRay (fun x => x^(-r)) 1 (1/(r-1)) := by
  have H := rayFromInt (integrableOn_Ioi_rpow_of_lt (by linarith : -r < -1) zero_lt_one)
  rw [integral_Ioi_rpow_of_lt (by linarith : -r < -1) zero_lt_one,one_rpow] at H
  rw [show 1/(r-1) = -1/(-r+1) by rw [show -r+1 = -(r-1) by ring,neg_div_neg_eq]] ; exact H

def unitSteps (v : ℕ → ℝ) := stepsAt (fun n => (n:ℝ)) v

theorem p309_l03 (v : ℕ → ℝ) (n : ℕ) (x : ℝ) (i : x ∈ Ico (n:ℝ) (n+1)) :
    unitSteps v x = v n ∧ ∃ r, |r| ≤ |v n| ∧ HasG (unitSteps v) 0 x (partials v n+r) := by
  have j : x ∈ Ico (n:ℝ) (↑(n+1:ℕ)) := by simpa using i
  exact ⟨by simpa [unitSteps] using onStep (c := Nat.cast) Nat.strictMono_cast v j,
    stepPrefix Nat.strictMono_cast (by simp) v j⟩

theorem example_10_3_4_b {v : ℕ → ℝ} : HasRay (unitSteps v) 0 L ↔ Tendsto (partials v) atTop (𝓝 L) := by
  rw [theorem_10_3_2]; constructor
  · intro h; exact (h.2.comp tendsto_natCast_atTop_atTop).congr fun n =>
      (stepFull Nat.strictMono_cast (by simp) v n).val (Nat.cast_nonneg _)
  intro T; refine ⟨?_,stepEnd Nat.strictMono_cast (by simp) (fun _ => eventually_gt_atTop _) (Eventually.of_forall exists_nat_gt) T⟩
  intro x i; obtain ⟨n,j⟩ := findStep (c := Nat.cast) (by simp) i.le (exists_nat_gt x)
  obtain ⟨r,_,h⟩ := stepPrefix Nat.strictMono_cast (by simp) v j; exact ⟨_,h⟩

theorem example_10_3_4_c {v : ℕ → ℝ} : RayLeb (unitSteps v) 0 ↔ ∃ L, Tendsto (partials (fun n => |v n|)) atTop (𝓝 L) := by
  have E : (fun t => |unitSteps v t|) = unitSteps (fun n => |v n|) := absSteps _ _ Nat.strictMono_cast
  constructor
  · rintro ⟨_,L,h⟩; rw [E] at h; exact ⟨_,example_10_3_4_b.mp h⟩
  rintro ⟨L,H⟩
  have A : Summable v := Summable.of_norm ((hasSum_iff_tendsto_nat_of_nonneg (fun n => norm_nonneg (v n)) L).mpr
    (by unfold partials at H; exact H)).summable
  exact ⟨⟨_,example_10_3_4_b.mpr A.tendsto_sum_tsum_nat⟩,⟨L,by rw [E]; exact example_10_3_4_b.mpr H⟩⟩

abbrev AddOnRightRay := @example_10_3_3_a
abbrev SplitRightRay := @example_10_3_3_b
abbrev InversePowerTail := @example_10_3_4_a
abbrev UnitWidthSeries := @example_10_3_4_b
abbrev UnitStepRemainder := @p309_l03
abbrev UnitStepsAbsolute := @example_10_3_4_c
abbrev FirstFundamentalRightRay := @theorem_10_3_5
abbrev FirstFundamentalLeftRay := @leftFTC
abbrev FirstFundamentalLine := @theorem_10_3_7
abbrev WholeLineArctangent := @example_10_3_8_a
abbrev AbsoluteGaussianMoment := @example_10_3_8_b

end
end Bartle.RealAnalysis.Chapter10
