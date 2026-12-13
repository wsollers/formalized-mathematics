import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.IntegralTest
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

variable {s : ℝ}
def exercise_6_16_zeta (s : ℝ) := ∑' n : ℕ, ((n:ℝ)+1)^(-s)
noncomputable abbrev RealZetaSeries := @exercise_6_16_zeta

def exercise_6_16_floor (s t : ℝ) := (⌊t⌋:ℝ)*(s*t^(-s-1))
noncomputable abbrev ZetaFloorDensity := @exercise_6_16_floor

def exercise_6_16_fraction (s t : ℝ) := (t-(⌊t⌋:ℝ))*(s*t^(-s-1))
noncomputable abbrev ZetaFractionDensity := @exercise_6_16_fraction

theorem helper_zeta_proper (s : ℝ) (h : 1 ≤ a) (l : a ≤ b) :
    RiemannIntegrable (fun t => s*t^(-s-1)) a b ∧
    RiemannIntegrable (ZetaFloorDensity s) a b ∧
    RiemannIntegrable (ZetaFractionDensity s) a b := by
  have H : RiemannIntegrable (fun t => s*t^(-s-1)) a b := by
    apply theorem_6_8 l (monotone_id.monotoneOn _)
    intro t ht
    have p : 0 < t := lt_of_lt_of_le zero_lt_one (h.trans ht.1)
    exact ((Real.hasDerivAt_rpow_const (p := -s-1) (.inl p.ne')).const_mul s).continuousAt.continuousWithinAt
  have K : RiemannIntegrable (fun t => (⌊t⌋:ℝ)) a b :=
    theorem_6_9 l (monotone_id.monotoneOn _) continuousOn_id
      (.inl (fun _ _ _ _ e => Int.cast_le.mpr (Int.floor_mono e)))
  exact ⟨H,theorem_6_13 K H,theorem_6_13 (helper_sub_integral
    (theorem_6_8 l (monotone_id.monotoneOn _) continuousOn_id) K).1 H⟩
noncomputable abbrev ZetaProperTruncations := @helper_zeta_proper

theorem exercise_6_16_convergence (hs : 0 < s) :
    ∃ L, HasImproperIntegralAtInfinity (ZetaFractionDensity s) 1 L := by
  have K (b : ℝ) (hb : 1 ≤ b) := helper_zeta_proper s le_rfl hb
  refine (helper_dominated_infinite (M := 1) (fun b hb => (K b hb).2.2)
    (fun b hb => (K b hb).1) ?_ ?_).2
  · intro t ht
    have p := zero_lt_one.trans_le ht
    unfold ZetaFractionDensity exercise_6_16_fraction
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t)),abs_of_pos (by positivity : 0 < s*t^(-s-1))]
    exact mul_le_of_le_one_left (by positivity) (by linarith [Int.lt_floor_add_one t])
  intro b hb
  have D (t : ℝ) (ht : 1 ≤ t) : HasDerivAt (fun u : ℝ => -(u^(-s))) (s*t^(-s-1)) t := by
    simpa using! (Real.hasDerivAt_rpow_const (p := -s) (.inl (zero_lt_one.trans_le ht).ne')).neg
  rw [theorem_6_21 (K b hb).1 (F := fun u => -(u^(-s)))
    (fun t ht => (D t ht.1).continuousAt.continuousWithinAt) (fun t ht => D t ht.1.le),Real.one_rpow]
  have := zero_lt_one.trans_le hb
  linarith [show 0 < b^(-s) by positivity]
noncomputable abbrev FractionalRemainderConvergesForPositiveExponents := @exercise_6_16_convergence

theorem helper_zeta_partial (s : ℝ) (n : ℕ) :
    RiemannIntegral (ZetaFloorDensity s) 1 (n+1) =
      (∑ k ∈ Finset.range n, ((k:ℝ)+1)^(-s)) - (n:ℝ)*((n:ℝ)+1)^(-s) := by
  induction n with
  | zero =>
    simpa using (show RiemannIntegral (ZetaFloorDensity s) 1 1 = 0 from
      (helper_singleton _ _ _).2)
  | succ n ih =>
    let a := (n:ℝ)+1
    have h : 1 ≤ a := by unfold a; simp
    have l := (lt_add_one a).le
    have D (t : ℝ) (ht : a ≤ t) :
        HasDerivAt (fun u : ℝ => -a*u^(-s)) (-a*(-s*t^(-s-1))) t :=
      (Real.hasDerivAt_rpow_const (.inl (zero_lt_one.trans_le (h.trans ht)).ne')).const_mul _
    have T := theorem_6_21 (helper_zeta_proper s h l).2.1 (F := fun u => -a*u^(-s))
      (fun t ht => (D t ht.1).continuousAt.continuousWithinAt) (fun t ht => by
        have E : ⌊t⌋ = (n:ℤ)+1 := Int.floor_eq_iff.mpr (by push_cast; exact ⟨ht.1.le,ht.2⟩)
        unfold ZetaFloorDensity exercise_6_16_floor
        rw [E]; push_cast
        convert! D t ht.1.le using 1
        unfold a; ring)
    have Q : RiemannIntegral (ZetaFloorDensity s) 1 a +
        RiemannIntegral (ZetaFloorDensity s) a (a+1) = RiemannIntegral (ZetaFloorDensity s) 1 (a+1) :=
      (theorem_6_12_c (helper_zeta_proper s le_rfl (h.trans l)).2.1 h l).2.2
    rw [Nat.cast_succ,← Q,T,Finset.sum_range_succ]
    unfold a
    rw [ih]; ring
noncomputable abbrev ZetaIntegralAtIntegerCutoffs := @helper_zeta_partial

theorem exercise_6_16 (hs : 1 < s) :
    HasImproperIntegralAtInfinity (ZetaFloorDensity s) 1 (RealZetaSeries s) ∧
    HasImproperIntegralAtInfinity (ZetaFractionDensity s) 1 (s/(s-1)-RealZetaSeries s) := by
  obtain ⟨L,K,V⟩ := exercise_6_16_convergence (zero_lt_one.trans hs)
  have H (b : ℝ) (hb : 1 ≤ b) := (helper_zeta_proper s le_rfl hb).2.1
  have E (b : ℝ) (hb : 1 ≤ b) :
      RiemannIntegral (ZetaFloorDensity s) 1 b + RiemannIntegral (ZetaFractionDensity s) 1 b =
        s/(s-1) - s/(s-1)*b^(-(s-1)) := by
    let F := fun u : ℝ => -(s/(s-1))*u^(-(s-1))
    have D (t : ℝ) (ht : 1 ≤ t) : HasDerivAt F
        (ZetaFloorDensity s t + ZetaFractionDensity s t) t := by
      have p := zero_lt_one.trans_le ht
      convert! (Real.hasDerivAt_rpow_const (p := -(s-1)) (.inl p.ne')).const_mul (-(s/(s-1))) using 1
      unfold ZetaFloorDensity ZetaFractionDensity exercise_6_16_floor exercise_6_16_fraction
      rw [show -(s-1)-1 = -s by ring,Real.rpow_sub_one p.ne']
      have := sub_pos.mpr hs
      field_simp; ring
    have Q := theorem_6_12 (H b hb) (K b hb)
    apply Q.2.symm.trans
    apply (theorem_6_21 Q.1 (F := F) (fun t ht => (D t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => D t ht.1.le)).trans
    unfold F; rw [Real.one_rpow]; ring
  have U := tendsto_rpow_neg_atTop (sub_pos.mpr hs)
  have T : Tendsto (fun b => RiemannIntegral (ZetaFloorDensity s) 1 b) atTop (𝓝 (s/(s-1)-L)) := by
    have R := ((U.const_mul (s/(s-1))).const_sub (s/(s-1))).sub V
    rw [mul_zero,sub_zero] at R
    apply R.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
    exact (eq_sub_of_add_eq (E b hb)).symm
  have S : Summable (fun n : ℕ => ((n:ℝ)+1)^(-s)) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -s < -1))
  have Y : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => (lt_add_one _).le) tendsto_natCast_atTop_atTop
  have Z : Tendsto (fun n : ℕ => RiemannIntegral (ZetaFloorDensity s) 1 (n+1)) atTop
      (𝓝 (RealZetaSeries s)) := by
    have R := (S.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub (U.comp Y)
    rw [sub_zero] at R
    apply R.congr'
    filter_upwards with n
    simp only [Function.comp_apply,Finset.sum_range_succ,helper_zeta_partial]
    rw [show -(s-1) = -s+1 by ring,Real.rpow_add_one (by positivity)]
    ring
  have e := tendsto_nhds_unique (T.comp Y) Z
  exact ⟨⟨H,e ▸ T⟩,K,by rw [← e,sub_sub_cancel]; exact V⟩
noncomputable abbrev ZetaFloorAndFractionalIntegralFormulas := @exercise_6_16

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
