import Tao.Analysis2.Chapter06.SmallDerivative
import Tao.Analysis2.Chapter06.CurveChainRule
import Tao.Analysis2.Chapter06.Perturbation
import Tao.Analysis2.Chapter04.ExponentialSeries

/-! PDF 151–152. Integrate along the straight segment component
by component, bounding each scalar Riemann integral between
two constant integrals. Sum the component bounds. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Metric Chapter04 Tao.Analysis1.Chapter11

variable {n : ℕ} [NeZero n] {E : Set (RowVector n)} {x y : RowVector n} {r : ℝ}
variable {g : RowVector n → RowVector n} {A : RowVector n → RowVector n → RowVector n}

theorem p151_l58 (h : DerivativeField E g A)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, x+t • (y-x) ∈ E) (i : Fin n) :
    RI (Icc 0 1) (fun t : ℝ => A (x+t • (y-x)) (y-x) i) (g y i-g x i) := by
  have hc : ContinuousOn (fun t : ℝ => A (x+t • (y-x)) (y-x)) (Icc 0 1) :=
    (h.continuous (y-x)).comp (by fun_prop) (fun _ ht => hs _ ht)
  have hu := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp_continuousOn hc
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => g (x+s • (y-x)) i) (A (x+t • (y-x)) (y-x) i) t := by
    have hl : HasDerivAt (fun s : ℝ => x+s • (y-x)) (y-x) t := by
      simpa using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
    have hv := derivativeInterior (by rw [h.domain.interior_eq]; exact hs _ ht)
      (h.derivative _ (hs _ ht)) (U := univ) (by simp)
    exact rowDerivative.mp (curveChainRule hv hl) i
  simpa [Function.comp_def] using primitiveIntegral zero_le_one hu hd

abbrev SegmentFundamentalTheorem := @p151_l58

theorem p152_l04 (h : DerivativeField E g A) (hs : ball 0 r ⊆ E)
    (hb : ∀ j z, z ∈ ball 0 r → ‖A z (basisRow j)‖ ≤ 1/(2*(n:ℝ)^2))
    (hx : x ∈ ball 0 r) (hy : y ∈ ball 0 r) (i : Fin n) :
    |g y i - g x i| ≤ ‖y-x‖/(2*(n:ℝ)) := by
  have hu (t) (ht : t ∈ Icc (0:ℝ) 1) : x+t • (y-x) ∈ ball 0 r := by
    have he : x+t • (y-x) = (1-t) • x + t • y := by
      rw [sub_smul,one_smul,smul_sub]
      abel
    rw [he]
    exact convex_ball _ _ hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hv := p151_l58 (x := x) (y := y) h (fun t ht => hs (hu t ht)) i
  let M := ‖y-x‖/(2*(n:ℝ))
  have hw (t) (ht : t ∈ Icc (0:ℝ) 1) : |A (x+t • (y-x)) (y-x) i| ≤ M :=
    (coordinateLeNorm _ i).trans (p151_l29 (h.derivative _ (hs (hu t ht))).2.2.1
      (fun j => hb j _ (hu t ht)) _)
  have hl := (RIcc zero_le_one (-M)).mono hv (fun t ht => (abs_le.mp (hw t ht)).1)
  have hr := hv.mono (RIcc zero_le_one M) (fun t ht => (abs_le.mp (hw t ht)).2)
  exact abs_le.mpr ⟨by simpa using hl,by simpa using hr⟩

abbrev ComponentIntegralEstimate := @p152_l04

theorem p152_l10 (h : DerivativeField E g A) (hs : ball 0 r ⊆ E)
    (hb : ∀ j z, z ∈ ball 0 r → ‖A z (basisRow j)‖ ≤ 1/(2*(n:ℝ)^2)) :
    halfPerturbation g r := by
  intro y hy x hx
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  apply le_trans (normLeTaxicab _)
  calc
    _ ≤ ∑ _i : Fin n, ‖y-x‖/(2*(n:ℝ)) := Finset.sum_le_sum fun i _ =>
      p152_l04 h hs hb hx hy i
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

abbrev RemainderHalfBound := @p152_l10

end

end Tao.Analysis2.Chapter06
