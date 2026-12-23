import Tao.Analysis2.Chapter03.Powers
import Tao.Analysis1.Chapter07.Positive

/-! Exercise 3.2.2(b,c). The geometric series begins at exponent one (PDF 59). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Filter Topology Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07

abbrev openSegment := Ioo (-1 : ℝ) 1
def openPower (n : ℕ) (x : openSegment) := (x : ℝ)^n

theorem exercise_3_2_2_b :
    PointwiseIn RealDistance openPower (fun _ => 0) ∧
    ¬ ∃ f, UniformLimitIn RealDistance openPower f := by
  have hp : PointwiseIn RealDistance openPower (fun _ => 0) :=
    fun x => convergenceBridge.mpr (tendsto_pow_atTop_nhds_zero_iff.mpr (abs_lt.mpr x.property))
  refine ⟨hp,?_⟩
  rintro ⟨f,h⟩
  rw [remark_3_2_8 example_1_1_4 h hp] at h
  obtain ⟨N,_,ht⟩ := h (1/2) (by norm_num)
  obtain ⟨x,hx,hp'⟩ := largePowerNearOne (N+1)
  have hb := ht (N+1) (by omega) ⟨x,by linarith [hx.1],hx.2⟩
  change |x^(N+1) - 0| < 1/2 at hb
  rw [sub_zero] at hb
  exact hp'.not_ge ((le_abs_self _).trans hb.le)

abbrev OpenSegmentPowerLimits := exercise_3_2_2_b

def geometricPartial (n : ℕ) (x : ℝ) := Prefix (fun i => x^(i+1)) n

theorem restoreConstant (x : ℝ) (n : ℕ) :
    geometricPartial n x + 1 = Prefix (fun i => x^i) (n+1) := by
  unfold geometricPartial
  induction n with
  | zero => simp [prefix_succ]
  | succ n ih =>
    rw [prefix_succ _ (n+1),← ih,prefix_succ]
    ring

theorem exercise_3_2_2_c :
    PointwiseIn RealDistance (fun n (x : openSegment) => geometricPartial n x)
      (fun x => (x : ℝ)/(1-x)) ∧
    ¬ ∃ f : openSegment → ℝ,
      UniformLimitIn RealDistance (fun n (x : openSegment) => geometricPartial n x) f := by
  constructor
  · intro x
    have hx : |(x : ℝ)| < 1 := abs_lt.mpr x.property
    have h := (ShiftLimit _ _ 1).mp (((lemma_7_3_3 (x : ℝ)).2 hx).2)
    have hh := (show Tendsto _ atTop (𝓝 _) from h).sub_const 1
    rw [show 1/(1-(x : ℝ))-1 = (x : ℝ)/(1-x) by
      field_simp [sub_ne_zero.mpr x.property.2.ne']; ring] at hh
    apply convergenceBridge.mpr
    exact hh.congr fun n => by rw [← restoreConstant,add_sub_cancel_right]
  · rintro ⟨f,h⟩
    obtain ⟨N,_,ht⟩ := h (1/4) (by norm_num)
    obtain ⟨x,hx,hp⟩ := largePowerNearOne (N+2)
    let t : openSegment := ⟨x,by linarith [hx.1],hx.2⟩
    have h₁ := ht (N+1) (by omega) t
    have h₂ := ht (N+2) (by omega) t
    change |geometricPartial (N+1) x - f t| < 1/4 at h₁
    change |geometricPartial (N+2) x - f t| < 1/4 at h₂
    have hs : geometricPartial (N+2) x = geometricPartial (N+1) x + x^(N+2) :=
      prefix_succ _ (N+1)
    linarith [(abs_lt.mp h₁).1,(abs_lt.mp h₂).2]

abbrev GeometricPointwiseOnly := exercise_3_2_2_c

theorem exercise_3_2_2_c_closed :
    (∀ x : ℝ, |x| = 1 → ¬ ∃ L, ConvergesIn RealDistance 1 (fun n => geometricPartial n x) L) ∧
    (¬ ∃ f : ↥(Icc (-1 : ℝ) 1) → ℝ,
      PointwiseIn RealDistance (fun n (x : ↥(Icc (-1 : ℝ) 1)) => geometricPartial n x) f) ∧
    ¬ ∃ f : ↥(Icc (-1 : ℝ) 1) → ℝ,
      UniformLimitIn RealDistance (fun n (x : ↥(Icc (-1 : ℝ) 1)) => geometricPartial n x) f := by
  have bad (x : ℝ) (hx : |x| = 1) :
      ¬ ∃ L, ConvergesIn RealDistance 1 (fun n => geometricPartial n x) L := by
    rintro ⟨L,h⟩
    apply (lemma_7_3_3 x).1 hx.ge
    refine ⟨L+1,(ShiftLimit _ _ 1).mpr ?_⟩
    exact ((convergenceBridge.mp h).add_const 1).congr (restoreConstant x)
  have hp : ¬ ∃ f : ↥(Icc (-1 : ℝ) 1) → ℝ,
      PointwiseIn RealDistance (fun n (x : ↥(Icc (-1 : ℝ) 1)) => geometricPartial n x) f := by
    rintro ⟨f,h⟩
    exact bad 1 abs_one ⟨_,h ⟨1,by norm_num⟩⟩
  exact ⟨bad,hp,fun ⟨f,h⟩ => hp ⟨f,exercise_3_2_2_a example_1_1_4 h⟩⟩

abbrev GeometricEndpointDivergence := exercise_3_2_2_c_closed

theorem p053_l15 :
    (∀ {X Y : Type*} {ρ : Y → Y → ℝ} {F : ℕ → X → Y} {f}, MetricLaws ρ →
      UniformLimitIn ρ F f → PointwiseIn ρ F f) ∧
    ∃ F : ℕ → openSegment → ℝ, (∃ f, PointwiseIn RealDistance F f) ∧
      ¬ ∃ f, UniformLimitIn RealDistance F f :=
  ⟨fun hρ h => exercise_3_2_2_a hρ h,openPower,⟨_,exercise_3_2_2_b.1⟩,exercise_3_2_2_b.2⟩

abbrev StrictlyStrongerUniformConvergence := @p053_l15

end

end Tao.Analysis2.Chapter03
