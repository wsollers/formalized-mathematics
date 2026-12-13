import Abbott.UnderstandingAnalysis.Chapter07.Jumps

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

open Chapter04 Chapter05 Real
noncomputable def halfWave (x : ℝ) := if 0 < x then powerSin 2 x else 0

theorem exercise_7_6_14_a : HasDerivAt halfWave 0 0 := by
  rw [theorem_P156L012]
  have t := (theorem_P156L012.mp theorem_P157L052).norm
  rw [norm_zero] at t
  refine squeeze_zero_norm' ?_ t
  filter_upwards with z
  simp [halfWave,powerSin]
  split <;> simp
  positivity
abbrev HalfWaveOrigin := @exercise_7_6_14_a

theorem exercise_7_6_14_b (h : x ≠ 0) :
    HasDerivAt halfWave (if 0 < x then -C x + 2*x*S x else 0) x := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [if_neg h.not_gt]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz using if_neg (not_lt.mpr hz.le)
  · rw [if_pos h]
    apply (theorem_P157L059 x h.ne').congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz using if_pos hz
abbrev HalfWaveDerivative := @exercise_7_6_14_b

theorem halfSample (e : 0 < ε) (r : ℝ) (h : sin r = 0) :
    ∃ z ∈ Ioo (0:ℝ) ε, deriv halfWave z = -cos r := by
  obtain ⟨i,hi⟩ := ((phaseRight r).eventually (Ioo_mem_nhdsGT e)).exists
  refine ⟨_,hi,?_⟩
  rw [(exercise_7_6_14_b hi.1.ne').deriv,if_pos hi.1,phaseCos]
  simp [S,phase,sin_add_nat_mul_two_pi,h]

theorem exercise_7_6_14_c : (∀ δ : ℝ, 0 < δ → Icc (-1:ℝ) 1 ⊆ deriv halfWave '' Ioo (-δ) δ) ∧
    ¬ ContinuousAt (deriv halfWave) 0 := by
  constructor
  · intro δ h y hy
    obtain ⟨u,hu,eu⟩ := halfSample h 0 sin_zero
    obtain ⟨v,hv,ev⟩ := halfSample h π sin_pi
    rw [cos_zero] at eu
    rw [cos_pi,neg_neg] at ev
    rcases hy.1.eq_or_lt with r|r
    · exact ⟨u,⟨by linarith [hu.1],hu.2⟩,eu.trans r⟩
    rcases hy.2.eq_or_lt with s|s
    · exact ⟨v,⟨by linarith [hv.1],hv.2⟩,ev.trans s.symm⟩
    have d : ∀ z : ℝ, HasDerivAt halfWave (deriv halfWave z) z := by
      intro z
      by_cases hz : z = 0
      · subst z; rw [exercise_7_6_14_a.deriv]; exact exercise_7_6_14_a
      rw [(exercise_7_6_14_b hz).deriv]; exact exercise_7_6_14_b hz
    rcases le_total u v with k|k
    · obtain ⟨z,hz,w⟩ := theorem_5_2_7 k (fun z _ => (d z).hasDerivWithinAt)
        (L := y) (Or.inl (by rw [eu,ev]; exact ⟨r,s⟩))
      exact ⟨z,⟨by linarith [hu.1,hz.1],hz.2.trans hv.2⟩,w⟩
    · obtain ⟨z,hz,w⟩ := theorem_5_2_7 k (fun z _ => (d z).hasDerivWithinAt)
        (L := y) (Or.inr (by rw [eu,ev]; exact ⟨r,s⟩))
      exact ⟨z,⟨by linarith [hv.1,hz.1],hz.2.trans hu.2⟩,w⟩
  · intro h
    apply theorem_P158L013.2
    refine ⟨_,(h.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    have k : 0 < z := hz
    rw [(exercise_7_6_14_b k.ne').deriv,if_pos k,(theorem_P157L059 z k.ne').deriv]
abbrev HalfWaveOscillation := @exercise_7_6_14_c

end Abbott.UnderstandingAnalysis.Chapter07
