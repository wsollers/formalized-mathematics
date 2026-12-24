import Tao.Analysis2.Chapter04.UniformPowerSeries
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Theorem 4.1.6(e) (PDF 80–81). Fit the closed interval inside a
smaller symmetric interval and invoke Corollary 3.6.2. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter01 Chapter03 Set Tao.Analysis1.Chapter07 Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11
open scoped ENNReal

variable {a y z : ℝ} {c : ℕ → ℝ}

theorem integratedPowerTerm (a : ℝ) (c : ℕ → ℝ) (n : ℕ) (hyz : y ≤ z) :
    RI (Icc y z) (PowerTerm a c n)
      (c n * ((z-a)^(n+1) - (y-a)^(n+1)) / ((n+1:ℕ):ℝ)) := by
  rcases hyz.eq_or_lt with rfl|h
  · simp only [sub_self,mul_zero,zero_div]
    exact Has.small (positiveId _) (by rw [Icc_self]; exact Set.subsingleton_singleton) _
  let F (x : ℝ) := c n / ((n+1:ℕ):ℝ) * (x-a)^(n+1)
  have hd : Antiderivative (Icc y z) (PowerTerm a c n) F := by
    intro x hx
    refine definition_10_1_1_iff.mpr ⟨hx,closedCluster h hx,HasDerivAt.hasDerivWithinAt ?_⟩
    apply HasDerivAt.congr_deriv ((((hasDerivAt_id' x).sub_const a).fun_pow (n+1)).const_mul
      (c n / ((n+1:ℕ):ℝ)))
    simp only [PowerTerm,definition_4_1_1,Nat.add_sub_cancel]
    field_simp
  obtain ⟨A,hA⟩ := corollary_11_5_2 (show ContinuousOn (PowerTerm a c n) (Icc y z) by
    unfold PowerTerm definition_4_1_1
    fun_prop)
  have he : A = c n * ((z-a)^(n+1) - (y-a)^(n+1)) / ((n+1:ℕ):ℝ) := by
    rw [theorem_11_9_4 h hA hd]
    unfold F
    ring
  exact he ▸ hA

theorem uniformOnClosedSubinterval (hyz : y ≤ z)
    (h : Icc y z ⊆ convergenceInterval a c) :
    SeriesOnInterval y z (indexedPowers a c) (PowerSeriesSum a c) := by
  have hy := h (left_mem_Icc.mpr hyz)
  have hz := h (right_mem_Icc.mpr hyz)
  obtain ⟨r,hr,hR,hr'⟩ := smallerRadius hy
  obtain ⟨s,hs,hS,hs'⟩ := smallerRadius hz
  have hh : ENNReal.ofReal (max r s) < Radius c := by
    rcases le_total r s with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hsub : Icc y z ⊆ Icc (a-max r s) (a+max r s) :=
    Icc_subset_Icc (by linarith [hr'.1,le_max_left r s]) (by linarith [hs'.2,le_max_right r s])
  intro ε hε
  obtain ⟨N,hN,hb⟩ := (theorem_4_1_6_c_uniform a (lt_max_of_lt_left hr) hh).1 ε hε
  exact ⟨N,hN,fun n hn x => hb n hn ⟨x.val,hsub x.property⟩⟩

theorem theorem_4_1_6_e (hyz : y ≤ z) (h : Icc y z ⊆ convergenceInterval a c) :
    ∃ A, RI (Icc y z) (PowerSeriesSum a c) A ∧
      SumsTo (fun n => c n * ((z-a)^(n+1) - (y-a)^(n+1)) / ((n+1:ℕ):ℝ)) A := by
  exact integrateSeriesOnSet (F := indexedPowers a c)
    (s := fun i => c (i-1) * ((z-a)^i - (y-a)^i) / (i:ℝ))
    (fun i hi => by
      cases i with
      | zero => omega
      | succ n => exact integratedPowerTerm a c n hyz)
    (uniformOnClosedSubinterval hyz h)

abbrev IntegratePowerSeries := @theorem_4_1_6_e
abbrev exercise_4_1_1_e := @theorem_4_1_6_e
abbrev VerifyPowerSeriesIntegral := @exercise_4_1_1_e

end

end Tao.Analysis2.Chapter04
