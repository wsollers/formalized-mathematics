import Kinsey.TopologyOfSurfaces.Chapter10.Sperner
import Kinsey.TopologyOfSurfaces.Chapter02.FixedPoints
import Kinsey.TopologyOfSurfaces.Chapter06.Balls
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter02 Set Metric
open scoped RealInnerProductSpace
noncomputable section

abbrev Solid (n : ℕ) := ↥(closedBall (0 : Point n) 1)
abbrev Skin (n : ℕ) := ↥(sphere (0 : Point n) 1)

variable {n : ℕ}

lemma bound (x : Solid n) : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
lemma unit (x : Skin n) : ‖x.val‖ = 1 := by simpa [mem_sphere] using x.property

def clip (x : Point n) : Solid n :=
  ⟨(max 1 ‖x‖)⁻¹ • x,by
    have h : 0 < max 1 ‖x‖ := zero_lt_one.trans_le (le_max_left _ _)
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le),
      inv_mul_le_iff₀ h,mul_one]
    exact le_max_right _ _⟩

lemma clip_cont : Continuous (clip (n := n)) :=
  (((continuous_const.max continuous_id.norm).inv₀
    (fun x => (zero_lt_one.trans_le (le_max_left (1:ℝ) ‖x‖)).ne')).smul continuous_id).subtype_mk _

lemma clip_fixed (x : Solid n) : clip x.val = x := by
  apply Subtype.ext
  simp [clip,max_eq_left (bound x)]

private def factor (n : ℕ) : ℝ := 2 * ((n : ℝ)+1)
private lemma factor_pos (n : ℕ) : 0 < factor n := by unfold factor; positivity

private def part (x : Solid n) (i : Fin n) : ℝ := (x.val i + 1) / factor n

private def encode (x : Solid n) : stdSimplex ℝ (Option (Fin n)) := by
  have h (i : Fin n) : |x.val i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans (bound x)
  have mass : ∑ i, part x i ≤ 1 := by
    calc
      _ ≤ ∑ _ : Fin n, 2 / factor n := Finset.sum_le_sum fun i _ =>
        div_le_div_of_nonneg_right (by linarith [(abs_le.mp (h i)).2]) (factor_pos n).le
      _ ≤ 1 := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc]
        rw [div_le_iff₀ (factor_pos _)]
        unfold factor
        linarith
  refine ⟨fun i => Option.elim i (1 - ∑ j, part x j) (part x),?_,?_⟩
  · rintro (_|i)
    · exact sub_nonneg.mpr mass
    · exact div_nonneg (by linarith [(abs_le.mp (h i)).1]) (factor_pos n).le
  · rw [Fintype.sum_option]; simp

private def decode (y : stdSimplex ℝ (Option (Fin n))) : Solid n :=
  clip (WithLp.toLp 2 fun i => y.val (some i) * factor n - 1)

private lemma recovers (x : Solid n) : decode (encode x) = x := by
  unfold decode
  have e : (WithLp.toLp 2 fun i => (encode x).val (some i) * factor n - 1 : Point n) = x.val := by
    ext i
    change (x.val i + 1) / factor n * factor n - 1 = x.val i
    rw [div_mul_cancel₀ _ (factor_pos n).ne',add_sub_cancel_right]
  rw [e,clip_fixed]

theorem theorem_10_2 (n : ℕ) : FixedPointProperty (Solid n) := by
  intro f hf
  have he : Continuous (encode (n := n)) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    rintro (_|i)
    · change Continuous (fun x : Solid n => 1 - ∑ j, part x j)
      unfold part
      fun_prop
    · change Continuous (fun x : Solid n => part x i)
      unfold part
      fun_prop
  have hd : Continuous (decode (n := n)) := by
    unfold decode
    apply clip_cont.comp
    apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    apply continuous_pi
    intro i
    change Continuous (fun y : stdSimplex ℝ (Option (Fin n)) => y.val (some i) * factor n - 1)
    have coordinate : Continuous (fun weights : Option (Fin n) → ℝ => weights (some i)) :=
      continuous_apply (some i)
    have simplexCoordinate : Continuous (fun y : stdSimplex ℝ (Option (Fin n)) => y.val (some i)) :=
      coordinate.comp continuous_subtype_val
    exact (simplexCoordinate.mul continuous_const).sub continuous_const
  obtain ⟨y,hy⟩ := simplexFixed (Option (Fin n)) (encode ∘ f ∘ decode)
    (he.comp (hf.comp hd))
  exact ⟨decode y,(recovers (f (decode y))).symm.trans (congrArg decode hy)⟩
abbrev BrouwerBallFixedPoint := theorem_10_2

def includeSkin (x : Skin n) : Solid n := ⟨x.val,by simp [mem_closedBall,unit x]⟩

theorem p205_l25 (r : Solid n → Skin n) :
    (∀ x, r (includeSkin x) = x) ↔ r ∘ includeSkin = id :=
  ⟨fun h => funext h,fun h x => congrFun h x⟩
abbrev RetractionSplitsBoundaryInclusion := @p205_l25

theorem theorem_10_1 (n : ℕ) :
    ¬ ∃ r : Solid (n+1) → Skin (n+1), Continuous r ∧ ∀ x, r (includeSkin x) = x := by
  rintro ⟨r,hr,h⟩
  let g (x) : Solid (n+1) := includeSkin (-(r x))
  have hc : Continuous g := (continuous_subtype_val.comp hr).neg.subtype_mk _
  obtain ⟨x,hx⟩ := theorem_10_2 _ g hc
  have e : -(r x) = r x := (h (-(r x))).symm.trans (congrArg r hx)
  exact ne_neg_of_mem_unit_sphere ℝ (r x) e.symm
abbrev NoBoundaryRetraction := theorem_10_1

theorem p206_l02 {M : Type} [AddCommGroup M] [Subsingleton M]
    (i : ℤ →+ M) (r : M →+ ℤ) :
    (∀ c, r (i c) = 0) ∧ r.comp i ≠ AddMonoidHom.id ℤ := by
  have h (c) : r (i c) = 0 := by rw [Subsingleton.elim (i c) 0,map_zero]
  exact ⟨h,fun e => one_ne_zero ((DFunLike.congr_fun e (1 : ℤ)).symm.trans (h 1))⟩
abbrev NoIdentityThroughTrivialGroup := @p206_l02

theorem p206_l02_zero :
    Chapter06.Answer (0 : Chapter06.Null →ₗ[ℤ] Chapter06.Pair)
      (0 : Chapter06.Null →ₗ[ℤ] Chapter06.Null) Chapter06.Null Chapter06.Null Chapter06.Pair ∧
    Chapter06.Answer Chapter06.segment (0 : Chapter06.Null →ₗ[ℤ] ℤ)
      Chapter06.Null Chapter06.Null ℤ :=
  ⟨Chapter06.p141_l04,Chapter06.p140_l24⟩
abbrev OrdinaryDegreeZeroGroups := p206_l02_zero

-- 0 < n: added because of Errata Kinsey-043.
theorem p206_l02_corrected (n : ℕ) (hn : 0 < n) :
    Chapter06.Computes
      (0 : Chapter06.sphereCells n n →ₗ[ℤ] Chapter06.sphereCells n (n-1))
      (0 : Chapter06.sphereCells n (n+1) →ₗ[ℤ] Chapter06.sphereCells n n) ℤ ∧
    Chapter06.Computes (Chapter06.ballOut n n) (Chapter06.fill n n) Chapter06.Null := by
  obtain ⟨e⟩ : Nonempty (Chapter06.sphereCells n n ≃ₗ[ℤ] ℤ) := by
    unfold Chapter06.sphereCells Chapter06.vacant
    rw [if_pos (Or.inr rfl)]
    exact ⟨(Finsupp.linearEquivFunOnFinite ℤ ℤ _).trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)⟩
  obtain ⟨h,⟨f⟩⟩ := Chapter06.freeResult (Chapter06.sphereCells n (n-1))
    (Chapter06.sphereCells n n) (Chapter06.sphereCells n (n+1))
  exact ⟨⟨h,⟨f.trans e⟩⟩,(Chapter06.example_6_18 n hn).2 n hn (Nat.le_succ n)⟩
abbrev PositiveDegreeGroups := p206_l02_corrected

abbrev Punctured (n : ℕ) := {x : Solid n // x.val ≠ 0}
def insertRim (x : Skin n) : Punctured n :=
  ⟨includeSkin x,fun h => one_ne_zero ((unit x).symm.trans (by change ‖x.val‖ = 0; simp [show x.val = 0 from h]))⟩

theorem exercise_10_1 (n : ℕ) :
    ∃ r : Punctured (n+1) → Skin (n+1), Continuous r ∧
      (∀ p, (r p).val = ‖p.val.val‖⁻¹ • p.val.val) ∧ ∀ x, r (insertRim x) = x := by
  refine ⟨fun p => ⟨‖p.val.val‖⁻¹ • p.val.val,
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) p.property)⟩,?_,fun _ => rfl,?_⟩
  · have hc : Continuous fun p : Punctured (n+1) => p.val.val :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((hc.norm.inv₀ fun p => norm_ne_zero_iff.mpr p.property).smul hc).subtype_mk _
  · intro x
    apply Subtype.ext
    change ‖x.val‖⁻¹ • x.val = x.val
    rw [unit,inv_one,one_smul]
abbrev RadialRetractionOffCenter := exercise_10_1

end
end Kinsey.TopologyOfSurfaces.Chapter10
