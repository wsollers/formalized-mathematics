import Vasudeva.MetricSpaces.Chapter03.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Filter Topology
open scoped ComplexConjugate
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

-- 126:41-46 Homeomorphisms are bundled equivalences continuous in both directions.
abbrev definition_3_5_1 (X Y : Type*) [MetricSpace X] [MetricSpace Y] := X ≃ₜ Y
abbrev HomeomorphicEquivalence := definition_3_5_1

-- 126:47-48 Open sets correspond under a homeomorphism.
theorem p126_l47 (e : X ≃ₜ Y) (A : Set X) : IsOpen (e '' A) ↔ IsOpen A := by
  rw [e.image_eq_preimage_symm]
  exact e.symm.isOpen_preimage
abbrev OpenSetCorrespondence := @p126_l47

-- 126:49-50 Homeomorphism is reflexive, symmetric and transitive.
theorem p126_l49 : Nonempty (X ≃ₜ X) ∧ (Nonempty (X ≃ₜ Y) → Nonempty (Y ≃ₜ X)) ∧
    (Nonempty (X ≃ₜ Y) → Nonempty (Y ≃ₜ Z) → Nonempty (X ≃ₜ Z)) :=
  ⟨⟨Homeomorph.refl X⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩
abbrev HomeomorphismLaws := @p126_l49

-- 127:1-2 Doubling identifies the two closed segments.
def example_3_5_2_i : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 2 where
  toFun x := ⟨2*x.val, by constructor <;> linarith [x.property.1, x.property.2]⟩
  invFun y := ⟨y.val/2, by constructor <;> linarith [y.property.1, y.property.2]⟩
  left_inv x := Subtype.ext (by dsimp; ring)
  right_inv y := Subtype.ext (by dsimp; ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
abbrev IntervalDoubling := example_3_5_2_i

-- 127:3-5 The positive logarithm is a homeomorphism onto the line.
theorem example_3_5_2_ii : ∃ e : Ioi (0 : ℝ) ≃ₜ ℝ, ∀ x, e x = Real.log x :=
  ⟨Real.expOrderIso.symm.toHomeomorph, fun x => (Real.log_of_pos x.property).symm⟩
abbrev LogarithmHomeomorphism := example_3_5_2_ii

abbrev Disk := {z : ℂ // ‖z‖ ≤ 1}
def diskShift (a z : ℂ) := (z-a)/(1-conj a*z)

lemma shiftDenominator {a z : ℂ} (inside : ‖a‖ < 1) (member : ‖z‖ ≤ 1) :
    1 - conj a*z ≠ 0 := by
  have small : ‖conj a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) member).trans_lt inside
  exact sub_ne_zero.mpr fun equal => small.ne (by rw [← equal, norm_one])

lemma shiftIntoDisk {a : ℂ} (inside : ‖a‖ < 1) (z : Disk) : ‖diskShift a z‖ ≤ 1 := by
  rw [diskShift, norm_div, div_le_one (norm_pos_iff.mpr (shiftDenominator inside z.property))]
  have identity : ‖1 - conj a * z.val‖^2 - ‖z.val-a‖^2 = (1-‖a‖^2)*(1-‖z.val‖^2) := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  have bound := mul_nonneg (show 0 ≤ 1-‖a‖^2 by nlinarith [norm_nonneg a])
    (show 0 ≤ 1-‖z.val‖^2 by nlinarith [z.property, norm_nonneg z.val])
  nlinarith [norm_nonneg (1 - conj a * z.val)]

def shiftMap {a : ℂ} (inside : ‖a‖ < 1) (z : Disk) : Disk :=
  ⟨diskShift a z, shiftIntoDisk inside z⟩

lemma continuousShift {a : ℂ} (inside : ‖a‖ < 1) : Continuous (shiftMap inside) :=
  Continuous.subtype_mk ((continuous_subtype_val.sub continuous_const).div
    (continuous_const.sub (continuous_const.mul continuous_subtype_val))
    (fun z => shiftDenominator inside z.property)) _

lemma undoShift {a : ℂ} (inside : ‖a‖ < 1) (opposite : ‖-a‖ < 1) (z : Disk) :
    shiftMap opposite (shiftMap inside z) = z := by
  apply Subtype.ext
  change diskShift (-a) (diskShift a z) = z.val
  rw [diskShift, div_eq_iff (shiftDenominator opposite (shiftIntoDisk inside z)), map_neg]
  have scaledShift : diskShift a z * (1 - conj a * z.val) = z.val - a :=
    div_mul_cancel₀ (z.val - a) (shiftDenominator inside z.property)
  linear_combination scaledShift

-- 127:6-8 The fractional disk transformation has inverse given by negating the parameter.
def example_3_5_2_iii (a : ℂ) (inside : ‖a‖ < 1) : Disk ≃ₜ Disk where
  toFun := shiftMap inside
  invFun := shiftMap (a := -a) (by simpa)
  left_inv := undoShift inside _
  right_inv z := by
    have opposite : ‖-a‖ < 1 := by simpa
    simpa using undoShift opposite (by simpa) z
  continuous_toFun := continuousShift inside
  continuous_invFun := continuousShift _
abbrev DiskAutomorphism := example_3_5_2_iii

-- 127:9-12 Invariance means transport of a property along every homeomorphism.
def p127_l09 (P : ∀ X : Type, MetricSpace X → Prop) :=
  ∀ (X Y : Type) [d : MetricSpace X] [e : MetricSpace Y], (X ≃ₜ Y) → P X d → P Y e
abbrev TopologicalInvariant := p127_l09

def counting := range (fun n : ℕ => (n : ℝ) + 1)
def reciprocals := range (fun n : ℕ => ((n : ℝ) + 1)⁻¹)
def positiveRange (A : Set ℝ) := ∀ x ∈ A, 0 < x

lemma reciprocalRange : positiveRange counting ∧ positiveRange reciprocals ∧
    MapsTo (·⁻¹) counting reciprocals ∧ MapsTo (·⁻¹) reciprocals counting := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨n,rfl⟩; positivity
  · rintro _ ⟨n,rfl⟩; positivity
  · rintro _ ⟨n,rfl⟩; exact ⟨n,rfl⟩
  · rintro _ ⟨n,rfl⟩; exact ⟨n, by simp⟩

-- 127:13-16 Reciprocation identifies the positive integers with their inverse set.
def example_3_5_3 : counting ≃ₜ reciprocals where
  toFun x := ⟨x.val⁻¹, reciprocalRange.2.2.1 x.property⟩
  invFun y := ⟨y.val⁻¹, reciprocalRange.2.2.2 y.property⟩
  left_inv x := Subtype.ext (inv_inv _)
  right_inv y := Subtype.ext (inv_inv _)
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.inv₀
    fun x => (reciprocalRange.1 x x.property).ne') _
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.inv₀
    fun y => (reciprocalRange.2.1 y y.property).ne') _
abbrev ReciprocalHomeomorphism := example_3_5_3

-- 127:15-18 Completeness and boundedness both change under this correspondence.
theorem p127_l15 : IsClosed counting ∧ IsComplete counting ∧ ¬Bornology.IsBounded counting ∧
    Bornology.IsBounded reciprocals ∧ ¬IsComplete reciprocals := by
  have closed : IsClosed counting := by
    have identity : counting = (fun x : ℝ => x-1) ⁻¹' range ((↑) : ℕ → ℝ) := by
      ext x; simp only [counting, mem_preimage, mem_range, eq_sub_iff_add_eq]
    rw [identity]
    exact Nat.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)
  refine ⟨closed, closed.isComplete, ?_, (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_, ?_⟩
  · intro bounded
    obtain ⟨M, bound⟩ := bounded.bddAbove
    obtain ⟨n, large⟩ := exists_nat_gt M
    exact large.not_ge ((lt_add_one _).le.trans (bound (mem_range_self n)))
  · rintro _ ⟨n,rfl⟩
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩
  · intro complete
    have zero : (0 : ℝ) ∈ reciprocals := complete.isClosed.mem_of_tendsto
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n => ⟨n, by simp [one_div]⟩)
    exact lt_irrefl _ (reciprocalRange.2.1 0 zero)
abbrev ReciprocalChangesMetricProperties := p127_l15

-- 127:19-22 An isometry is injective and uniformly continuous.
theorem p127_l19 {f : X → Y} (preserves : Isometry f) :
    Function.Injective f ∧ UniformContinuous f := ⟨preserves.injective, preserves.uniformContinuous⟩
abbrev IsometricEmbeddingProperties := @p127_l19

-- 127:23-24 Onto isometries are homeomorphisms whereas doubling is not isometric.
-- `X ≃ᵢ Y` is an isometry onto `Y`, because of Errata Vasudeva-027.
theorem p127_l23 (e : X ≃ᵢ Y) :
    (∃ h : X ≃ₜ Y, ∀ x, h x = e x) ∧ ¬Isometry example_3_5_2_i := by
  refine ⟨⟨e.toHomeomorph, fun _ => rfl⟩, fun preserves => ?_⟩
  have equality := preserves.dist_eq ⟨0, by simp⟩ ⟨1, by simp⟩
  norm_num [example_3_5_2_i, Subtype.dist_eq, Real.dist_eq] at equality
abbrev IsometricEquivalenceIsStronger := @p127_l23

-- 127:23-24 Without surjectivity an isometry need not be a homeomorphism of the codomain.
theorem p127_l23_counterexample :
    Isometry (Subtype.val : Ioi (0 : ℝ) → ℝ) ∧ ¬Function.Surjective (Subtype.val : Ioi (0 : ℝ) → ℝ) := by
  refine ⟨Isometry.of_dist_eq fun _ _ => rfl, fun onto => ?_⟩
  obtain ⟨x, equal⟩ := onto 0
  exact x.property.ne' equal
abbrev ProperIsometricEmbedding := p127_l23_counterexample

-- 127:25-29 Isometric equivalence obeys the equivalence laws.
theorem p127_l26 : Nonempty (X ≃ᵢ X) ∧ (Nonempty (X ≃ᵢ Y) → Nonempty (Y ≃ᵢ X)) ∧
    (Nonempty (X ≃ᵢ Y) → Nonempty (Y ≃ᵢ Z) → Nonempty (X ≃ᵢ Z)) :=
  ⟨⟨IsometryEquiv.refl X⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩
abbrev IsometricEquivalenceLaws := @p127_l26

end Vasudeva.MetricSpaces.Chapter03
