import Tao.Analysis2.Chapter03.UniformDerivativeLimit
import Tao.Analysis2.Chapter03.UniformSeriesTest

/-! Corollary 3.7.3. Apply the M-test to the derivatives, then Theorem 3.7.1
to the finite sums (PDF 71). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set
open scoped Classical

variable {a b x₀ : ℝ} {F D : ℕ → ℝ → ℝ}

abbrev SeriesOnInterval (a b : ℝ) (D : ℕ → ℝ → ℝ) (g : ℝ → ℝ) :=
  UniformSeries (fun n (x : ↥(Icc a b)) => D n x) (fun x => g x)

theorem compactSegmentBounded {f : ℝ → ℝ} (h : ContinuousOn f (Icc a b)) :
    BoundedRangeIn RealDistance (fun x : ↥(Icc a b) => f x) := by
  have hi : CompactIn (dist : ↥(Icc a b) → ↥(Icc a b) → ℝ) :=
    (compactBridge _).mpr isCompact_Icc
  obtain ⟨M,hM,hb⟩ := compactBound hi (continuousBridge.mpr (continuousOn_iff_continuous_restrict.mp h))
  exact boundedByConstant hM.le hb

theorem finiteSumPrimitive (hd : ∀ n, 0 < n → IntervalPrimitive a b (D n) (F n))
    (N : ℕ) : IntervalPrimitive a b (FunctionSum D N) (FunctionSum F N) := by
  induction N with
  | zero =>
    intro x hx
    rw [show FunctionSum F 0 = fun _ => 0 by funext t; simp [FunctionSum,p065_l12],
      show FunctionSum D 0 = fun _ => 0 by funext t; simp [FunctionSum,p065_l12]]
    exact ⟨(hd 1 zero_lt_one x hx).1, (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt⟩
  | succ N ih =>
    rw [functionSumSucc,functionSumSucc]
    intro x hx
    exact ⟨(ih x hx).1, (ih x hx).2.add (hd (N+1) (Nat.succ_pos N) x hx).2⟩

theorem corollary_3_7_3 (hd : ∀ n, 0 < n → IntervalPrimitive a b (D n) (F n))
    (hc : ∀ n, 0 < n → ContinuousOn (D n) (Icc a b))
    (hs : AbsolutelyConvergentNumericalSeries (normTerms (fun n (x : ↥(Icc a b)) => D n x)))
    (hx₀ : x₀ ∈ Icc a b) (hl : NumericalSeriesConverges (fun i => F (i+1) x₀)) :
    ∃ f g, SeriesOnInterval a b F f ∧ SeriesOnInterval a b D g ∧ IntervalPrimitive a b g f := by
  let d (n : ℕ) (x : ↥(Icc a b)) := D n x
  have hc' (n : ℕ) (hn : 0 < n) : ContinuousIn dist RealDistance (d n) :=
    continuousBridge.mpr (continuousOn_iff_continuous_restrict.mp (hc n hn))
  have bounded (n : ℕ) (hn : 0 < n) : BoundedRangeIn RealDistance (d n) :=
    compactSegmentBounded (hc n hn)
  have nonnegative : (fun i => |normTerms d i|) = normTerms d :=
    funext fun i => abs_of_nonneg (p066_l11 (bounded (i+1) (Nat.succ_pos i)))
  change NumericalSeriesConverges (fun i => |normTerms d i|) at hs
  rw [nonnegative] at hs
  obtain ⟨g,hg,_⟩ := theorem_3_5_7 (distLaws _) bounded hc' hs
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
  obtain ⟨hφ,hφ'⟩ := theorem_3_7_1 (fun N _ => finiteSumPrimitive hd N) hD ht hx₀ hl'
  exact ⟨_,G,hφ,ht,hφ'⟩

abbrev DifferentiateUniformSeries := @corollary_3_7_3
abbrev exercise_3_7_3 := @corollary_3_7_3
abbrev VerifyTermwiseDifferentiation := @exercise_3_7_3

end

end Tao.Analysis2.Chapter03
