import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.RiemannThresholds
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
set_option autoImplicit false

theorem helper_ereal_coe_max (x y : ℝ) : ((max x y : ℝ):EReal)=max (x:EReal) (y:EReal) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h,max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h,max_eq_left (EReal.coe_le_coe_iff.mpr h)]
abbrev RealMaximumAgreesWithExtendedRealMaximum := @helper_ereal_coe_max

theorem helper_ereal_coe_min (x y : ℝ) : ((min x y : ℝ):EReal)=min (x:EReal) (y:EReal) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h,min_eq_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [min_eq_right h,min_eq_right (EReal.coe_le_coe_iff.mpr h)]
abbrev RealMinimumAgreesWithExtendedRealMinimum := @helper_ereal_coe_min

theorem helper_extended_add_vanishing (u e : ℕ → ℝ) (b : EReal)
    (hu : Tendsto (fun n => (u n:EReal)) atTop (𝓝 b)) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ((u n+e n:ℝ):EReal)) atTop (𝓝 b) := by
  have he' : Tendsto (fun n => (e n:EReal)) atTop (𝓝 (0:EReal)) := by
    simpa only [EReal.coe_zero] using EReal.tendsto_coe.mpr he
  have hc := EReal.continuousAt_add (p := (b,0)) (Or.inr (by simp)) (Or.inr (by simp))
  have hh := hc.tendsto.comp (hu.prodMk_nhds he')
  simpa only [Function.comp_def,EReal.coe_add,add_zero] using hh
abbrev AddingAVanishingRealErrorPreservesAnyExtendedLimit := @helper_extended_add_vanishing

theorem helper_extended_real_targets (a : EReal) : ∃ A : ℕ → ℝ,Tendsto (fun n => (A n:EReal)) atTop (𝓝 a) := by
  cases a using EReal.rec with
  | bot =>
    refine ⟨fun n => -(n:ℝ),?_⟩
    apply EReal.tendsto_coe_nhds_bot_iff.mpr
    exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  | coe a => exact ⟨fun _ => a,tendsto_const_nhds⟩
  | top => exact ⟨fun n => (n:ℝ),EReal.tendsto_coe_nhds_top_iff.mpr tendsto_natCast_atTop_atTop⟩
abbrev FiniteRealThresholdsCanApproachEitherInfiniteEndpoint := @helper_extended_real_targets

theorem helper_riemann_endpoint_limits (p q A B : ℕ → ℝ) (P Q : ℕ → ℕ) (a b : EReal)
    (hab : a ≤ b) (hP : StrictMono P) (hQ : StrictMono Q)
    (hp : Tendsto p atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    (hA : Tendsto (fun n => (A n:EReal)) atTop (𝓝 a))
    (hB : Tendsto (fun n => (B n:EReal)) atTop (𝓝 b))
    (hstep : ∀ n,helper_riemann_transition p q (A n) (B n) (P n,Q n) (P (n+1),Q (n+1))) :
    Tendsto (fun n => ((helper_prefix p (P (n+1))-helper_prefix q (Q n):ℝ):EReal)) atTop (𝓝 b) ∧
    Tendsto (fun n => ((helper_prefix p (P (n+1))-helper_prefix q (Q (n+1)):ℝ):EReal)) atTop (𝓝 a) := by
  let U := fun n => helper_prefix p (P (n+1))-helper_prefix q (Q n)
  let L := fun n => helper_prefix p (P n)-helper_prefix q (Q n)
  let ep := fun n => p (P (n+1)-1)
  let eq := fun n => q (Q (n+1)-1)
  have hep : Tendsto ep atTop (𝓝 0) := hp.comp ((tendsto_sub_atTop_nat 1).comp (hP.tendsto_atTop.comp (tendsto_add_atTop_nat 1)))
  have heq : Tendsto eq atTop (𝓝 0) := hq.comp ((tendsto_sub_atTop_nat 1).comp (hQ.tendsto_atTop.comp (tendsto_add_atTop_nat 1)))
  have hUlo (n : ℕ) : B n ≤ U n := (hstep n).2.2.1.le
  have hLhi (n : ℕ) : L (n+1) ≤ A n := (hstep n).2.2.2.2.1.le
  have hUhi (n : ℕ) : U (n+1) ≤ max (A n) (B (n+1))+ep (n+1) := by
    have hh := (hstep (n+1)).2.2.2.1
    have hmax := max_le_max (hLhi n) (le_refl (B (n+1)))
    exact hh.trans (add_le_add hmax le_rfl)
  have hLlo (n : ℕ) : min (B n) (A n)-eq n ≤ L (n+1) := by
    have hh := (hstep n).2.2.2.2.2
    have hmin := min_le_min (hUlo n) (le_refl (A n))
    exact (sub_le_sub_right hmin _).trans hh
  have hBshift : Tendsto (fun n => (B (n+1):EReal)) atTop (𝓝 b) := hB.comp (tendsto_add_atTop_nat 1)
  have hmax : Tendsto (fun n => ((max (A n) (B (n+1)):ℝ):EReal)) atTop (𝓝 b) := by
    simpa only [helper_ereal_coe_max,max_eq_right hab] using hA.max hBshift
  have hmin : Tendsto (fun n => ((min (B n) (A n):ℝ):EReal)) atTop (𝓝 a) := by
    simpa only [helper_ereal_coe_min,min_eq_right hab] using hB.min hA
  have hupper := helper_extended_add_vanishing _ (fun n => ep (n+1)) b hmax (hep.comp (tendsto_add_atTop_nat 1))
  have hlower := helper_extended_add_vanishing _ (fun n => -eq n) a hmin (by simpa only [neg_zero] using heq.neg)
  constructor
  · apply (tendsto_add_atTop_iff_nat 1).mp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hBshift hupper
      (fun n => EReal.coe_le_coe_iff.mpr (hUlo (n+1))) (fun n => EReal.coe_le_coe_iff.mpr (hUhi n))
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hA
    · intro n
      exact EReal.coe_le_coe_iff.mpr (by simpa only [L,sub_eq_add_neg] using hLlo n)
    · exact fun n => EReal.coe_le_coe_iff.mpr (hLhi n)
abbrev AlternatingBlockEndpointsHaveThePrescribedExtendedLimits := @helper_riemann_endpoint_limits
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
