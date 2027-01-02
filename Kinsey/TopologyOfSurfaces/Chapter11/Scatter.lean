import Kinsey.TopologyOfSurfaces.Chapter11.DiscDomains
import Kinsey.TopologyOfSurfaces.Chapter11.Fields
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! A small change inside a ball makes the zeros of a map finite in number. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Counting
open Chapter02 Chapter10 Metric Set Filter
open scoped Topology ContDiff
noncomputable section

variable {m : ℕ}

/-- Near any continuous map there is one whose zeros are isolated, by Sard's
theorem. -/
lemma isolate {U : Space m → Space m} (hU : Continuous U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Space m → Space m, Continuous Q ∧ (∀ y, ‖Q y - U y‖ < δ) ∧
      ∀ x, Q x = 0 → ∀ᶠ y in 𝓝 x, Q y = 0 → y = x := by
  obtain ⟨P,smooth,close,-⟩ := hU.exists_contDiff_approx (1 : ℕ∞)
    (continuous_const (y := δ/2)) fun _ => half_pos hδ
  borelize (Space m)
  let vol : MeasureTheory.Measure (Space m) := MeasureTheory.volume
  have hd := smooth.differentiable (by norm_num)
  let B : Set (Space m) := {x | (fderiv ℝ P x).det = 0}
  have null : vol (P '' B) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero vol
      (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt) fun x hx => hx
  obtain ⟨c,hc,out⟩ : ∃ c ∈ ball (0 : Space m) (δ/2), c ∉ P '' B := by
    by_contra! all
    have := MeasureTheory.measure_mono_null (μ := vol) all null
    exact (measure_ball_pos vol (0 : Space m) (half_pos hδ)).ne' this
  refine ⟨fun y => P y - c,smooth.continuous.sub continuous_const,fun y => ?_,fun x hx => ?_⟩
  · have a : ‖P y - U y‖ < δ/2 := by
      have := close y
      rwa [dist_eq_norm] at this
    have e : P y - c - U y = (P y - U y) - c := by abel
    rw [e]
    exact (norm_sub_le _ _).trans_lt (by linarith [mem_ball_zero_iff.mp hc])
  · have e : P x = c := sub_eq_zero.mp hx
    have unit : (fderiv ℝ P x).det ≠ 0 := fun k => out ⟨x,k,e⟩
    have inj : Function.Injective (fderiv ℝ P x).toLinearMap :=
      ((LinearMap.isUnit_iff_ker_eq_bot _).mp
        ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr unit))) |> LinearMap.ker_eq_bot.mp
    obtain ⟨κ,-,k⟩ := (fderiv ℝ P x).toLinearMap.injective_iff_antilipschitz.mp inj
    have n := (hd x).hasFDerivAt.eventually_ne (c := c) ⟨κ,k⟩
    filter_upwards [eventually_nhdsWithin_iff.mp n] with y hy z
    by_contra ne
    exact hy ne (sub_eq_zero.mp z)

theorem scatter {U : Space m → Space m} (hU : Continuous U) {r R ε : ℝ} (hr : r < R)
    (ne : ∀ y, r ≤ ‖y‖ → ‖y‖ ≤ R → U y ≠ 0) (hε : 0 < ε) :
    ∃ V : Space m → Space m, Continuous V ∧ (∀ y, R ≤ ‖y‖ → V y = U y) ∧
      (∀ y, ‖V y - U y‖ < ε) ∧ {y | ‖y‖ ≤ R ∧ V y = 0}.Finite := by
  have K : IsCompact {y : Space m | r ≤ ‖y‖ ∧ ‖y‖ ≤ R} := by
    refine (isCompact_closedBall (0 : Space m) R).of_isClosed_subset ?_ fun y hy =>
      mem_closedBall_zero_iff.mpr hy.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  obtain ⟨κ,κ0,low⟩ := away hU K fun y hy => ne y hy.1 hy.2
  obtain ⟨Q,cQ,close,iso⟩ := isolate hU (lt_min hε κ0)
  let l (y : Space m) : ℝ := min 1 (max 0 ((R-‖y‖)/(R-r)))
  have cl : Continuous l := by unfold l; fun_prop
  have l0 (y) : 0 ≤ l y := le_min zero_le_one (le_max_left _ _)
  have l1 (y) : l y ≤ 1 := min_le_left _ _
  have near (y) : ‖(U y + l y • (Q y - U y)) - U y‖ < min ε κ := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (l0 y)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (l1 y)).trans_lt (close y)
  refine ⟨fun y => U y + l y • (Q y - U y),hU.add (cl.smul (cQ.sub hU)),fun y hy => ?_,
    fun y => (near y).trans_le (min_le_left _ _),?_⟩
  · have : (R-‖y‖)/(R-r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have : l y = 0 := by
      unfold l
      rw [max_eq_left this]
      exact min_eq_right zero_le_one
    change U y + l y • (Q y - U y) = U y
    rw [this,zero_smul,add_zero]
  · have disc : IsDiscrete {y | Q y = 0} := by
      have := (isolated_iff Q).mpr fun x hx => ⟨hx,iso x hx⟩
      exact this
    have fin : ({y | Q y = 0} ∩ closedBall 0 R).Finite :=
      ((isCompact_closedBall _ _).inter_left (isClosed_eq cQ continuous_const)).finite
        (disc.mono inter_subset_left)
    refine fin.subset fun y ⟨a,b⟩ => ⟨?_,mem_closedBall_zero_iff.mpr a⟩
    have small : ‖y‖ < r := by
      by_contra big
      have k := low y ⟨not_lt.mp big,a⟩
      have n := (near y).trans_le (min_le_right _ _)
      have b' : U y + l y • (Q y - U y) = 0 := b
      rw [b',zero_sub,norm_neg] at n
      exact (n.trans_le k).false
    have one : l y = 1 := by
      refine min_eq_left (le_max_of_le_right ?_)
      rw [one_le_div (by linarith)]
      linarith
    have b' : U y + l y • (Q y - U y) = 0 := b
    rw [one,one_smul,add_sub_cancel] at b'
    exact b'

end
end Kinsey.TopologyOfSurfaces.Chapter11.Counting
