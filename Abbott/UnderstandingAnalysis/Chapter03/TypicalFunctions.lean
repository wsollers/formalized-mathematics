import Abbott.UnderstandingAnalysis.Chapter03.Category
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Maps.Proper.Basic

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

open Real

abbrev Segment := Icc (0:ℝ) 1
abbrev Paths := C(↥Segment, ℝ)

def DifferentiableSomewhere : Set Paths :=
  {f | ∃ (x : Segment) (u : ℝ → ℝ), (∀ y : Segment, u y = f y) ∧
    DifferentiableWithinAt ℝ u Segment x}

def SlopeClass (n : ℕ) : Set Paths :=
  {f | ∃ x : Segment, ∀ y : Segment, dist y x < 1/((n:ℝ)+1) →
    dist (f y) (f x) ≤ (n:ℝ)*dist y x}

theorem SlopeClassClosed (n : ℕ) : IsClosed (SlopeClass n) := by
  let S : Set (Paths × ↥Segment) := {p | ∀ y : Segment, dist y p.2 < 1/((n:ℝ)+1) →
    dist (p.1 y) (p.1 p.2) ≤ (n:ℝ)*dist y p.2}
  have hc : IsClosed S := by
    unfold S
    rw [setOf_forall]
    apply isClosed_iInter
    intro y
    apply isClosed_imp
    · exact isOpen_lt (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) (by fun_prop)
  have he : SlopeClass n = Prod.fst '' S := by
    ext f
    constructor
    · rintro ⟨x,hx⟩; exact ⟨(f,x),hx,rfl⟩
    · rintro ⟨⟨g,x⟩,hx,rfl⟩; exact ⟨x,hx⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hc

theorem DerivativeSlopeBound : DifferentiableSomewhere ⊆ ⋃ n, SlopeClass n := by
  rintro f ⟨x,u,hu,hd⟩
  obtain ⟨c,hc⟩ := hd.isBigO_sub.bound
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhdsWithin_iff.mp hc
  obtain ⟨n,hn,hn'⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop c) |>.and ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε))).exists
  refine mem_iUnion.mpr ⟨n,x,fun y hy => ?_⟩
  have h := hb (show y.val ∈ ball x.val ε ∩ Segment from ⟨hy.trans hn',y.property⟩)
  change ‖u y - u x‖ ≤ c * ‖y.val-x.val‖ at h
  rw [hu,hu,← dist_eq_norm,← dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right hn.le dist_nonneg)

theorem SineVariation (t : ℝ) :
    ¬ ( |-sin t - sin t| < 1/4 ∧ ( |cos t - sin t| < 1/4 ∨ |-cos t - sin t| < 1/4)) := by
  simp only [abs_lt]
  rintro ⟨h,hc|hc⟩ <;>
    have hs : sin t ^ 2 < (1/2:ℝ)^2 := by
      nlinarith [show -(1/2:ℝ) < sin t by linarith,show sin t < 1/2 by linarith]
  all_goals
    have hh : -(1/2:ℝ) < cos t ∧ cos t < 1/2 := by constructor <;> linarith
    nlinarith [sin_sq_add_cos_sq t]

theorem SlopeClassThin (n : ℕ) : IsNowhereDense (SlopeClass n) := by
  rw [(SlopeClassClosed n).isNowhereDense_iff,eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hf)
  let a := ε/2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (a/8) (by positivity)
  obtain ⟨h,hh,hl⟩ := exists_between (show (0:ℝ) < min (min δ (1/2)) (min (1/((n:ℝ)+1)) (a/8/((n:ℝ)+1))) by positivity)
  simp only [lt_min_iff] at hl
  have hsmall : (n:ℝ)*h < a/8 := by
    have := (lt_div_iff₀ (by positivity : (0:ℝ)<n+1)).mp hl.2.2
    nlinarith
  let w := π/h
  let g : Paths := ⟨fun x => f x + a*sin (w*x.val),by fun_prop⟩
  have hg : g ∈ ball f ε := by
    apply (ContinuousMap.dist_lt_iff hε).2
    intro x
    change dist (f x + a*sin (w*x.val)) (f x) < ε
    rw [Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_pos ha]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ha.le (abs_sin_le_one _)) (by unfold a; linarith)
  obtain ⟨x,hx⟩ := hball hg
  have small (y : Segment) (hy : dist y x ≤ h) : |sin (w*y.val) - sin (w*x.val)| < 1/4 := by
    have h1 := (hx y (hy.trans_lt hl.2.1)).trans_lt
      ((mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg n)).trans_lt hsmall)
    have h2 := hd (hy.trans_lt hl.1.1)
    rw [Real.dist_eq,abs_lt] at h1 h2
    change - (a/8) < f y+a*sin (w*y.val)-(f x+a*sin (w*x.val)) ∧
      f y+a*sin (w*y.val)-(f x+a*sin (w*x.val)) < a/8 at h1
    apply lt_of_mul_lt_mul_left _ ha.le
    rw [← abs_of_pos ha,← abs_mul,abs_of_pos ha,abs_lt]
    constructor <;> linarith
  have hw : w*h=π := div_mul_cancel₀ _ hh.ne'
  apply SineVariation (w*x.val)
  by_cases hleft : x.val ≤ 1/2
  · let y : Segment := ⟨x.val+h,by constructor <;> linarith [x.property.1,hl.1.2]⟩
    let z : Segment := ⟨x.val+h/2,by constructor <;> linarith [x.property.1,hl.1.2]⟩
    have hy := small y (by change |x.val+h-x.val| ≤ h; rw [abs_le]; constructor <;> linarith)
    have hz := small z (by change |x.val+h/2-x.val| ≤ h; rw [abs_le]; constructor <;> linarith)
    rw [show w*y.val=w*x.val+π by dsimp [y]; rw [mul_add,hw],sin_add_pi] at hy
    rw [show w*z.val=w*x.val+π/2 by dsimp [z]; rw [mul_add,← mul_div_assoc,hw],sin_add_pi_div_two] at hz
    exact ⟨hy,Or.inl hz⟩
  · let y : Segment := ⟨x.val-h,by constructor <;> linarith [x.property.2,hl.1.2]⟩
    let z : Segment := ⟨x.val-h/2,by constructor <;> linarith [x.property.2,hl.1.2]⟩
    have hy := small y (by change |x.val-h-x.val| ≤ h; rw [abs_le]; constructor <;> linarith)
    have hz := small z (by change |x.val-h/2-x.val| ≤ h; rw [abs_le]; constructor <;> linarith)
    rw [show w*y.val=w*x.val-π by dsimp [y]; rw [mul_sub,hw],sin_sub_pi] at hy
    rw [show w*z.val=w*x.val-π/2 by dsimp [z]; rw [mul_sub,← mul_div_assoc,hw],sin_sub_pi_div_two] at hz
    exact ⟨hy,Or.inr hz⟩

theorem theorem_P121L035 : CompleteSpace Paths ∧ ∀ f g : Paths, dist f g = ⨆ x : Segment, |f x-g x| :=
  ⟨inferInstance,fun f g => by simp only [ContinuousMap.dist_eq_iSup,Real.dist_eq]⟩
abbrev ContinuousFunctionSpaceComplete := @theorem_P121L035

theorem theorem_P121L038 : IsMeagre DifferentiableSomewhere :=
  (isMeagre_iUnion fun n => (SlopeClassThin n).isMeagre).mono DerivativeSlopeBound
abbrev DifferentiabilitySomewhereMeagre := @theorem_P121L038

theorem theorem_P121L040 : DifferentiableSomewhereᶜ ∈ residual Paths ∧ Dense DifferentiableSomewhereᶜ :=
  ⟨theorem_P121L038,dense_of_mem_residual theorem_P121L038⟩
abbrev TypicalPathsNowhereDifferentiable := @theorem_P121L040

end Abbott.UnderstandingAnalysis.Chapter03
