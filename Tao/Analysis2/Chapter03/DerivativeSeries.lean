import Tao.Analysis2.Chapter03.UniformDerivatives
import Tao.Analysis2.Chapter03.TermwiseDifferentiation

/-! Application of the derivative series test for the relative slope representation
used in Exercise 4.7.10(d). The closed interval proof is in TermwiseDifferentiation. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Tao.Analysis1.Chapter07 Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11
open scoped Classical

variable {a b x₀ : ℝ} {F D : ℕ → ℝ → ℝ}

theorem finiteDerivativeSums (hd : ∀ n, 0 < n → Antiderivative (Icc a b) (D n) (F n))
    (N : ℕ) : Antiderivative (Icc a b) (FunctionSum D N) (FunctionSum F N) := by
  induction N with
  | zero =>
    intro x hx
    have h := theorem_10_1_13_a (f := fun _ => 0) hx (hd 1 zero_lt_one x hx).2.1
      ⟨0,fun _ _ => rfl⟩
    rw [show FunctionSum F 0 = fun _ => 0 by funext t; simp [FunctionSum,p065_l12],
      show FunctionSum D 0 = fun _ => 0 by funext t; simp [FunctionSum,p065_l12]]
    exact h
  | succ N ih =>
    rw [functionSumSucc,functionSumSucc]
    exact fun x hx => theorem_10_1_13_c (ih x hx) (hd (N+1) (by omega) x hx)

theorem derivativeSeriesOnSet (hd : ∀ n, 0 < n → Antiderivative (Icc a b) (D n) (F n))
    (hc : ∀ n, 0 < n → ContinuousOn (D n) (Icc a b))
    (hs : Absolute (normTerms (fun n (x : ↥(Icc a b)) => D n x)))
    (hx₀ : x₀ ∈ Icc a b) (hl : SeriesConverges (fun i => F (i+1) x₀)) :
    ∃ f g, SeriesOnInterval a b F f ∧ SeriesOnInterval a b D g ∧ Antiderivative (Icc a b) g f := by
  let d (n : ℕ) (x : ↥(Icc a b)) := D n x
  have hc' (n : ℕ) (hn : 0 < n) : ContinuousIn dist RealDistance (d n) :=
    continuousBridge.mpr (continuousOn_iff_continuous_restrict.mp (hc n hn))
  obtain ⟨g,hg,_⟩ := theorem_3_5_7 (distLaws _) (fun n hn => compactSegmentBounded (hc n hn))
    hc' (proposition_7_2_9 hs).choose
  let G (x : ℝ) := if h : x ∈ Icc a b then g ⟨x,h⟩ else 0
  have ht : UniformOnSet (Icc a b) (FunctionSum D) G := by
    intro ε hε
    obtain ⟨N,hN,hb⟩ := hg ε hε
    refine ⟨N,hN,fun n hn x => ?_⟩
    change RealDistance (FunctionSum D n x) (G x) < ε
    rw [show G x = g x from dif_pos x.property]
    exact hb n hn x
  have hD (N : ℕ) (_ : 0 < N) : ContinuousOn (FunctionSum D N) (Icc a b) :=
    continuousOn_iff_continuous_restrict.mpr (continuousBridge.mp
      (exercise_3_5_1_continuous (distLaws _) N fun n hn _ => hc' n hn))
  obtain ⟨L,hL⟩ := hl
  have hl' : ConvergesIn RealDistance 1 (fun n => FunctionSum F n x₀) L := convergenceBridge.mpr hL
  obtain ⟨hφ,hφ'⟩ := uniformDerivativesOnSet (fun N _ => finiteDerivativeSums hd N) hD ht hx₀ hl'
  exact ⟨_,G,hφ,ht,hφ'⟩

end

end Tao.Analysis2.Chapter03
