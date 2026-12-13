import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Continuity
import Mathlib.Analysis.Calculus.MeanValue

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {u v : ℕ → ℝ → Y} {g : ℝ → Y}

theorem helper_increment
    (D : ∀ n t, t ∈ Icc a b → HasDerivWithinAt (u n) (v n t) (Icc a b) t)
    (T : TendstoUniformlyOn v g atTop (Icc a b)) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      ‖u n y-u m y-(u n x-u m x)‖ ≤ ε*‖y-x‖ := by
  obtain ⟨N,H⟩ := theorem_7_8.mp ⟨g,T⟩ ε he
  refine ⟨N,fun n hn m hm x hx y hy => ?_⟩
  exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => u n t-u m t) (f' := fun t => v n t-v m t)
    (fun t ht => (D n t ht).sub (D m t ht))
    (fun t ht => by rw [← dist_eq_norm]; exact H n hn m hm t ht) hx hy
noncomputable abbrev UniformIncrementEstimate := @helper_increment

theorem theorem_7_17 (hx : x ∈ Icc a b)
    (D : ∀ n t, t ∈ Icc a b → HasDerivWithinAt (u n) (v n t) (Icc a b) t)
    (C : ∃ y, Tendsto (fun n => u n x) atTop (𝓝 y))
    (T : TendstoUniformlyOn v g atTop (Icc a b)) :
    ∃ f, TendstoUniformlyOn u f atTop (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt f (g t) (Icc a b) t := by
  have U : ∃ f, TendstoUniformlyOn u f atTop (Icc a b) := by
    apply theorem_7_8.mpr
    intro ε he
    obtain ⟨y,L⟩ := C
    obtain ⟨N,R⟩ := Metric.cauchySeq_iff.mp L.cauchySeq _ (half_pos he)
    obtain ⟨δ,p,K⟩ := Chapter06.helper_budget (b-a) (half_pos he)
    obtain ⟨M,H⟩ := helper_increment D T p
    refine ⟨max N M,fun n hn m hm t ht => ?_⟩
    have A := R n (le_of_max_le_left hn) m (le_of_max_le_left hm)
    have B := H n (le_of_max_le_right hn) m (le_of_max_le_right hm) x hx t ht
    have W : ‖t-x‖ ≤ b-a := by
      rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith [hx.1,hx.2,ht.1,ht.2]
    rw [dist_eq_norm] at A ⊢
    exact (norm_le_norm_sub_add _ (u n x-u m x)).trans (by
      linarith [B.trans (mul_le_mul_of_nonneg_left W p.le)])
  obtain ⟨f,F⟩ := U
  refine ⟨f,F,fun t ht => ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let S := Icc a b \ {t}
  have H : ∃ q, TendstoUniformlyOn (fun n => slope (u n) t) q atTop S := by
    apply theorem_7_8.mpr
    intro ε he
    obtain ⟨N,R⟩ := helper_increment D T he
    refine ⟨N,fun n hn m hm y hy => ?_⟩
    have p : 0 < ‖y-t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.2)
    rw [dist_eq_norm,slope_def_module,slope_def_module,← smul_sub,norm_smul,norm_inv,
      inv_mul_le_iff₀ p,mul_comm]
    rw [show u n y-u n t-(u m y-u m t) = u n y-u m y-(u n t-u m t) by abel]
    exact R n hn m hm t ht y hy.1
  obtain ⟨q,Q⟩ := H
  have E : EqOn q (slope f t) S := by
    intro y hy
    apply tendsto_nhds_unique (Q.tendsto_at hy)
    simp only [slope_def_module]
    exact ((F.tendsto_at hy.1).sub (F.tendsto_at ht)).const_smul _
  rcases eq_or_ne (𝓝[S] t) ⊥ with e|e
  · change Tendsto _ (𝓝[S] t) _
    rw [e]; exact tendsto_bot
  haveI : (𝓝[S] t).NeBot := ⟨e⟩
  obtain ⟨z,P,L⟩ := theorem_7_11 (l := 𝓝[S] t) (A := fun n => v n t)
    self_mem_nhdsWithin Q (fun n => hasDerivWithinAt_iff_tendsto_slope.mp (D n t ht))
  rw [tendsto_nhds_unique (T.tendsto_at ht) P]
  exact L.congr' (eventually_of_mem self_mem_nhdsWithin fun _ h => E h)
noncomputable abbrev UniformDerivativeLimit := @theorem_7_17

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
