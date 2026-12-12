import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.FixedPoints
import Mathlib.Dynamics.FixedPoints.Topology

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

open Function
variable {c : ℝ}

noncomputable def exercise_5_23 (x : ℝ) := (x^3+1)/3
noncomputable abbrev CubicIteration := @exercise_5_23

theorem exercise_5_23_roots :
    ∃ a ∈ Ioo (-2:ℝ) (-1), ∃ b ∈ Ioo (0:ℝ) 1, ∃ c ∈ Ioo (1:ℝ) 2,
      IsFixedPt exercise_5_23 a ∧ IsFixedPt exercise_5_23 b ∧ IsFixedPt exercise_5_23 c := by
  let g := fun t => exercise_5_23 t - t
  have H : Continuous g := by unfold g exercise_5_23; fun_prop
  obtain ⟨a,ha,ea⟩ := (theorem_4_23 (by norm_num : (-2:ℝ) ≤ -1) H.continuousOn).1
    (show (0:ℝ) ∈ Ioo (g (-2)) (g (-1)) by norm_num [g,exercise_5_23])
  obtain ⟨b,hb,eb⟩ := (theorem_4_23 zero_le_one H.continuousOn).2
    (show (0:ℝ) ∈ Ioo (g 1) (g 0) by norm_num [g,exercise_5_23])
  obtain ⟨c,hc,ec⟩ := (theorem_4_23 (by norm_num : (1:ℝ) ≤ 2) H.continuousOn).1
    (show (0:ℝ) ∈ Ioo (g 1) (g 2) by norm_num [g,exercise_5_23])
  exact ⟨a,ha,b,hb,c,hc,sub_eq_zero.mp ea,sub_eq_zero.mp eb,sub_eq_zero.mp ec⟩
noncomputable abbrev ThreeCubicFixedPoints := @exercise_5_23_roots

theorem helper_cubic_factor (hab : a < b) (hbc : b < c)
    (A : IsFixedPt exercise_5_23 a) (B : IsFixedPt exercise_5_23 b)
    (C : IsFixedPt exercise_5_23 c) (t : ℝ) :
    3*(exercise_5_23 t-t) = (t-a)*(t-b)*(t-c) := by
  unfold IsFixedPt exercise_5_23 at *
  have p : a^2+a*b+b^2-3 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab.ne)
    linear_combination 3*A - 3*B
  have q : a^2+a*c+c^2-3 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hab.trans hbc).ne)
    linear_combination 3*A - 3*C
  have s : a+b+c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hbc.ne)
    linear_combination p - q
  linear_combination 3*A + (t-a)*p + (t-a)*(t-b)*s
noncomputable abbrev CubicDisplacementFactorization := @helper_cubic_factor

theorem exercise_5_23_limits (hab : a < b) (hbc : b < c)
    (A : IsFixedPt exercise_5_23 a) (B : IsFixedPt exercise_5_23 b)
    (C : IsFixedPt exercise_5_23 c) (x : ℝ) :
    let z := fun n : ℕ => exercise_5_23^[n] x
    (x < a → Tendsto z atTop atBot) ∧ (x ∈ Ioo a c → Tendsto z atTop (𝓝 b)) ∧
    (c < x → Tendsto z atTop atTop) := by
  intro z
  have M : Monotone exercise_5_23 := by
    intro t u h
    unfold exercise_5_23
    gcongr (?_ + 1) / 3
    exact (Odd.strictMono_pow (by decide : Odd 3)).monotone h
  have F := helper_cubic_factor hab hbc A B C
  have R (y : ℝ) (l : Tendsto z atTop (𝓝 y)) : y = a ∨ y = b ∨ y = c := by
    have h : exercise_5_23 y = y := isFixedPt_of_tendsto_iterate (f := exercise_5_23) l
      (by unfold exercise_5_23; fun_prop)
    have P := (F y).symm
    rw [h,sub_self,mul_zero] at P
    simpa [mul_eq_zero,sub_eq_zero,or_assoc] using P
  have P := F x
  refine ⟨fun hx => ?_,fun hx => ?_,fun hx => ?_⟩
  · have k : exercise_5_23 x ≤ x := by
      have H := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.le) (sub_nonpos.mpr (hx.trans hab).le))
        (sub_nonpos.mpr ((hx.trans hab).trans hbc).le)
      linarith
    have D := M.antitone_iterate_of_map_le k
    refine (tendsto_atTop_of_antitone D).resolve_right ?_
    rintro ⟨l,h⟩
    have E : l ≤ x := le_of_tendsto h (Eventually.of_forall fun n => D (Nat.zero_le n))
    rcases R l h with rfl|rfl|rfl <;> linarith
  · rcases le_total x b with H|H
    · have K := mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1.le) (sub_nonpos.mpr H))
        (sub_nonpos.mpr hx.2.le)
      have D := M.monotone_iterate_of_le_map (show x ≤ exercise_5_23 x by linarith)
      have U (n : ℕ) : z n ≤ b := (M.iterate n H).trans_eq (B.iterate n)
      have L := tendsto_atTop_ciSup D ⟨b,forall_mem_range.mpr U⟩
      have J := le_of_tendsto L (Eventually.of_forall U)
      have I : x ≤ _ := ge_of_tendsto L (Eventually.of_forall fun n => D (Nat.zero_le n))
      rcases R _ L with e|e|e
      · linarith [hx.1]
      · rwa [← e]
      linarith
    have K := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr H)) (sub_nonpos.mpr hx.2.le)
    have D := M.antitone_iterate_of_map_le (show exercise_5_23 x ≤ x by linarith)
    have U (n : ℕ) : b ≤ z n := (B.iterate n).symm.trans_le (M.iterate n H)
    have L := tendsto_atTop_ciInf D ⟨b,forall_mem_range.mpr U⟩
    have J := ge_of_tendsto L (Eventually.of_forall U)
    have I : _ ≤ x := le_of_tendsto L (Eventually.of_forall fun n => D (Nat.zero_le n))
    rcases R _ L with e|e|e
    · linarith
    · rwa [← e]
    linarith [hx.2]
  have K := mul_nonneg (mul_nonneg (sub_nonneg.mpr ((hab.trans hbc).trans hx).le)
    (sub_nonneg.mpr (hbc.trans hx).le)) (sub_nonneg.mpr hx.le)
  have D := M.monotone_iterate_of_le_map (show x ≤ exercise_5_23 x by linarith)
  refine (tendsto_atTop_of_monotone D).resolve_right ?_
  rintro ⟨l,h⟩
  have E : x ≤ l := ge_of_tendsto h (Eventually.of_forall fun n => D (Nat.zero_le n))
  rcases R l h with rfl|rfl|rfl <;> linarith
noncomputable abbrev CubicIterationBasinsAndEscape := @exercise_5_23_limits

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
