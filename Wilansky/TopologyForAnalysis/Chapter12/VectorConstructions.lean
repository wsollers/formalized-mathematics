import Wilansky.TopologyForAnalysis.Chapter12.Duality
import Wilansky.TopologyForAnalysis.Chapter03.BoundedDistances
import Wilansky.TopologyForAnalysis.Chapter10.Summable
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology Filter TopologicalSpace Chapter02
open scoped Pointwise
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

structure p288_l09 (p : E → ℝ) : Prop where
  nonnegative : ∀ x, 0 ≤ p x
  zero : p 0 = 0
  symmetric : ∀ x, p (-x) = p x
  triangle : ∀ x y, p (x+y) ≤ p x + p y
  scales : ∀ {a : ℕ → ℝ} {b : ℝ} {u : ℕ → E} {x : E}, Tendsto a atTop (𝓝 b) →
    Tendsto (fun n => p (u n-x)) atTop (𝓝 0) →
      Tendsto (fun n => p (a n • u n - b • x)) atTop (𝓝 0)
abbrev Paranorm := @p288_l09 -- 288:8-12
theorem p288_l13 {p : E → ℝ} (valid : Paranorm p) :
    IsSemimetric (fun x y => p (x-y)) := by
  refine ⟨fun _ _ => valid.nonnegative _,fun x y => ?_,fun x => by simp [valid.zero],?_⟩
  · simpa using (valid.symmetric (x-y)).symm
  intro x y z
  simpa using valid.triangle (x-y) (y-z)
abbrev ParanormInvariantDistance := @p288_l13 -- 288:13-14
theorem example_12_4_2 {p : E → ℝ} (valid : Paranorm p) :
    VectorTopology (asSpace (p288_l13 valid)).toUniformSpace.toTopologicalSpace := by
  letI := asSpace (p288_l13 valid)
  refine ⟨{ continuous_add := ?_,continuous_neg := ?_ },⟨?_⟩⟩
  · apply SeqContinuous.continuous
    rintro sequence ⟨x,y⟩ limit
    have first := tendsto_iff_dist_tendsto_zero.mp limit.fst_nhds
    have second := tendsto_iff_dist_tendsto_zero.mp limit.snd_nhds
    have upper := first.add second
    rw [zero_add] at upper
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
      (fun _ => dist_nonneg) (fun n => ?_)
    change p ((sequence n).1+(sequence n).2-(x+y)) ≤ _
    rw [show (sequence n).1+(sequence n).2-(x+y) =
      ((sequence n).1-x)+((sequence n).2-y) by abel]
    exact valid.triangle _ _
  · apply Isometry.continuous
    apply Isometry.of_dist_eq
    intro x y
    change p (-x - -y) = p (x-y)
    rw [show -x - -y = -(x-y) by abel,valid.symmetric]
  apply SeqContinuous.continuous
  rintro sequence ⟨a,x⟩ limit
  have small := tendsto_iff_dist_tendsto_zero.mp limit.snd_nhds
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact valid.scales (u := fun n => (sequence n).2) (x := x) limit.fst_nhds small
abbrev ParanormInducesVectorTopology := @example_12_4_2 -- 288:13-16

theorem p288_l16 [t : TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [FirstCountableTopology E] :
    ∃ p : E → ℝ, Paranorm p ∧
      ∀ x : E, (𝓝 x).HasBasis (fun r : ℝ => 0 < r) (fun r => {y | p (y-x) < r}) := by
  haveI : FirstCountableTopology (Multiplicative E) := inferInstanceAs (FirstCountableTopology E)
  have original := (theorem_12_1_1 (G := Multiplicative E)).2
  obtain ⟨m,equal,invariant⟩ := theorem_12_2_3 (G := Multiplicative E)
  let d : E → E → ℝ := @dist (Multiplicative E) m.toDist
  let p (x : E) := d x 0
  have same : (show PseudoMetricSpace E from m).toUniformSpace.toTopologicalSpace = t :=
    (congrArg (fun u : UniformSpace (Multiplicative E) => u.toTopologicalSpace) equal).trans original
  have difference (x y : E) : p (x-y) = d x y := by
    have shifted : d (-y+x) (-y+y) = d x y := invariant (.ofAdd (-y)) (.ofAdd x) (.ofAdd y)
    simpa [p,neg_add_eq_sub] using shifted
  have conversion (u : ℕ → E) (x : E) :
      Tendsto (fun n => p (u n-x)) atTop (𝓝 0) ↔ Tendsto u atTop (𝓝 x) := by
    simp only [difference]
    rw [← same]
    letI : PseudoMetricSpace E := m
    exact tendsto_iff_dist_tendsto_zero.symm
  have laws := p259_l27 invariant (@distSemimetric (Multiplicative E) m)
  refine ⟨p,⟨fun x => laws.nonneg (.ofAdd x),laws.unit,fun x => laws.inverse (.ofAdd x),
    fun x y => laws.triangle (.ofAdd x) (.ofAdd y),?_⟩,fun x => ?_⟩
  · intro a b u x scalars limit
    exact (conversion _ _).mpr (scalars.smul ((conversion u x).mp limit))
  simp only [difference]
  rw [← same]
  exact @Metric.nhds_basis_ball E m x
abbrev FirstCountableVectorTopologyByParanorm := @p288_l16 -- 288:16-20
def p288_l20 (E : Type*) [AddCommGroup E] [Module ℝ E] [MetricSpace E] :=
  VectorTopology (E := E) inferInstance ∧ CompleteSpace E
abbrev CompleteMetricVectorSpace := p288_l20 -- 288:20-21
abbrev p288_l24 (E : Type*) [AddCommGroup E] [Module ℝ E] := Seminorm ℝ E
abbrev RealSeminorm := p288_l24 -- 288:22-27 =Seminorm
theorem example_12_4_3 (p : Seminorm ℝ E) : Paranorm p := by
  refine ⟨apply_nonneg p,map_zero p,map_neg_eq_map p,map_add_le_add p,?_⟩
  intro a b u x scalar small
  have bound := (scalar.abs.mul small).add
    ((scalar.sub (tendsto_const_nhds (x := b))).abs.mul (tendsto_const_nhds (x := p x)))
  simp only [sub_self,abs_zero,mul_zero,zero_mul,add_zero] at bound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound
    (fun _ => apply_nonneg p _) (fun n => ?_)
  rw [equation_12_4_1]
  simpa [map_smul_eq_mul,Real.norm_eq_abs] using
    map_add_le_add p (a n • (u n - x)) ((a n-b) • x)
abbrev SeminormsAreParanorms := @example_12_4_3 -- 288:24-29

theorem example_12_4_3_converse :
    let p := fun x : ℝ => Chapter03.Compress |x|
    Paranorm p ∧ ¬ ∀ a x : ℝ, p (a • x) = |a| * p x := by
  intro p
  have metric := Chapter03.example_3_1_7_a (distSemimetric (X := ℝ))
  refine ⟨⟨fun x => (Chapter03.compressBounds (abs_nonneg x)).1,by simp [p,
    Chapter03.Compress,Chapter03.p048_l24,compress],by intro x; simp [p],?_,?_⟩,?_⟩
  · intro x y
    simpa [Real.dist_eq,p] using metric.triangle (x+y) y 0
  · intro a b u x scalars small
    have limit : Tendsto u atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr
      (by simpa [Real.dist_eq] using (Chapter03.p048_l43 (fun n => abs_nonneg (u n-x))).mp small)
    apply (Chapter03.p048_l43 (fun n => abs_nonneg (a n • u n-b • x))).mpr
    simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp (scalars.smul limit)
  intro homogeneous
  norm_num [p,Chapter03.Compress,Chapter03.p048_l24,compress] at *
  have conflict := homogeneous 2 1
  norm_num at conflict
abbrev CompressedAbsoluteValueIsNotARealSeminorm := example_12_4_3_converse -- 288:30-32

def p288_l33 (p : Seminorm ℝ E) := asSpace (p288_l13 (example_12_4_3 p))
abbrev SeminormedVectorDistance := @p288_l33 -- 288:32-34
def p288_l35 (p : Seminorm ℝ E) := ∀ x, x ≠ 0 → 0 < p x
abbrev PositiveDefiniteSeminorm := @p288_l35 -- 288:32-36
abbrev p288_l36 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := CompleteSpace V
abbrev RealBanachCondition := p288_l36 -- 288:36-37 =CompleteSpace

theorem p288_l38 (n : ℕ+) (S : Type*) :
    (∀ x : Chapter01.RealSpace n, ‖x‖ = 0 ↔ x = 0) ∧
    (∀ x : Chapter10.SummableSpace S, (∑' i, |x i|) = 0 ↔ x = 0) := by
  exact ⟨fun _ => norm_eq_zero,fun x => by rw [← Chapter10.p218_l10,norm_eq_zero]⟩
abbrev EuclideanAndAbsoluteSeriesNormsSeparate := p288_l38 -- 288:37-39 norm_eq_zero

theorem problem_12_4_4_a (S : Submodule ℝ E) (x : E) :
    (↑(S ⊔ Submodule.span ℝ {x}) : Set E) = {z | ∃ s ∈ S, ∃ a : ℝ, s + a • x = z} := by
  ext z
  rw [SetLike.mem_coe,Submodule.mem_sup]
  constructor
  · rintro ⟨s,member,y,span,rfl⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp span
    exact ⟨s,member,a,rfl⟩
  rintro ⟨s,member,a,rfl⟩
  exact ⟨s,member,_,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,rfl⟩
abbrev AdjoiningOneVectorSpan := @problem_12_4_4_a -- 293:42-46
theorem problem_12_4_4_b (S : Submodule ℝ E) {x : E} (outside : x ∉ S)
    (s t : S) (a b : ℝ) (same : (s : E) + a • x = (t : E) + b • x) :
    s = t ∧ a = b := by
  obtain ⟨coordinate,vanishes,unit⟩ :=
    (0 : S →ₗ[ℝ] ℝ).exists_extend_of_notMem outside 1
  have zero (u : S) : coordinate u = 0 := DFunLike.congr_fun vanishes u
  have equal : a = b := by
    simpa [map_add,map_smul,unit,zero] using congrArg coordinate same
  rw [equal] at same
  exact ⟨Subtype.ext (add_right_cancel same),equal⟩
abbrev UniqueCoefficientOffSubspace := @problem_12_4_4_b -- 293:46-49
theorem problem_12_4_5 (S : Submodule ℝ E) {x : E} (outside : x ∉ S)
    (f : S →ₗ[ℝ] ℝ) (value : ℝ) :
    ∃ g : E →ₗ[ℝ] ℝ, ∀ (s : S) (a : ℝ), g ((s : E) + a • x) = f s + a*value := by
  obtain ⟨g,extension,image⟩ := f.exists_extend_of_notMem outside value
  refine ⟨g,fun s a => ?_⟩
  rw [map_add,map_smul,image,show g (s : E) = f s from DFunLike.congr_fun extension s]
  rfl
abbrev PrescribedLinearExtensionAlongNewDirection := @problem_12_4_5 -- 293:50-53 LinearMap.exists_extend_of_notMem

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
theorem problem_12_4_106 [T2Space E] (one : Module.finrank ℝ E = 1) :
    Nonempty (E ≃L[ℝ] ℝ) := by
  haveI : Module.Finite ℝ E := Module.finite_of_finrank_pos (by omega)
  exact FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simpa)
abbrev SeparatedOneDimensionalSpaceIsRealLine := @problem_12_4_106 -- 295:27-31
theorem problem_12_4_108 [Nontrivial E] : ¬ DiscreteTopology E := example_12_4_1
abbrev NontrivialDiscreteVectorTopologyImpossible := @problem_12_4_108 -- 295:34-35
def problem_12_4_16_def (S : Set E) := ∀ U ∈ 𝓝 (0 : E), ∃ a : ℝ, S ⊆ a • U
abbrev VectorBounded := @problem_12_4_16_def -- 294:42-43
theorem problem_12_4_16 (S : Set E) : VectorBounded S ↔
    ∀ (x : ℕ → E) (a : ℕ → ℝ), (∀ n, x n ∈ S) → Tendsto a atTop (𝓝 0) →
      Tendsto (fun n => a n • x n) atTop (𝓝 0) := by
  constructor
  · intro bounded x a inside limit
    have uniform : Bornology.IsVonNBounded ℝ S := by
      rw [(nhds_basis_balanced ℝ E).isVonNBounded_iff]
      rintro U ⟨near,balanced⟩
      obtain ⟨c,sub⟩ := bounded U near
      exact absorbs_iff_norm.mpr ⟨‖c‖,fun _ large => sub.trans (balanced.smul_mono large)⟩
    exact uniform.smul_tendsto_zero (Eventually.of_forall inside) limit
  intro test U near
  let a := fun n : ℕ => (1/2 : ℝ)^n
  have limit : Tendsto a atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have uniform : Bornology.IsVonNBounded ℝ S :=
    Bornology.isVonNBounded_of_smul_tendsto_zero
      (show ∀ᶠ n in atTop, a n ≠ 0 from Eventually.of_forall fun n => by unfold a; positivity)
      (fun x hx => test x a hx limit)
  obtain ⟨M,bound⟩ := absorbs_iff_norm.mp (uniform near)
  exact ⟨|M|+1,bound _ (by rw [Real.norm_eq_abs,abs_of_pos (by positivity)]; linarith [le_abs_self M])⟩
abbrev SequentialTestForVectorBoundedness := @problem_12_4_16 -- 294:43-45 Bornology.isVonNBounded_of_smul_tendsto_zero

section Quotient
variable [TopologicalSpace F] (f : E →ₗ[ℝ] F)
theorem problem_12_4_10_a (quotient : IsQuotientMap f) : VectorTopology (E := F) inferInstance := by
  have projection := AddMonoidHom.isOpenQuotientMap_of_isQuotientMap quotient
  refine ⟨{ continuous_add := ?_,continuous_neg := ?_ },⟨?_⟩⟩
  · rw [← (projection.prodMap projection).continuous_comp_iff]
    simpa [Function.comp_def,Prod.map] using quotient.continuous.comp
      (continuous_add : Continuous fun p : E × E => p.1+p.2)
  · rw [← projection.continuous_comp_iff]
    simpa [Function.comp_def] using quotient.continuous.comp (continuous_neg (G := E))
  rw [← (IsOpenQuotientMap.id.prodMap projection).continuous_comp_iff]
  simpa [Function.comp_def,Prod.map] using quotient.continuous.comp
    (continuous_smul : Continuous fun p : ℝ × E => p.1 • p.2)
abbrev LinearQuotientVectorOperations := @problem_12_4_10_a -- 294:16-18
theorem problem_12_4_10_b (quotient : IsQuotientMap f) :
    (𝓝 (0 : F)).HasBasis (fun U => Balanced ℝ U ∧ f ⁻¹' U ∈ 𝓝 (0 : E)) id := by
  haveI := (problem_12_4_10_a f quotient).1
  haveI := (problem_12_4_10_a f quotient).2
  have same := (AddMonoidHom.isOpenQuotientMap_of_isQuotientMap quotient).map_nhds_eq 0
  rw [map_zero] at same
  have exchange (U : Set F) : f ⁻¹' U ∈ 𝓝 (0 : E) ↔ U ∈ 𝓝 (0 : F) := by
    rw [← same]; exact Iff.rfl
  simpa only [exchange,and_comm] using nhds_basis_balanced ℝ F
abbrev BalancedLinearQuotientBasis := @problem_12_4_10_b -- 294:18-21
theorem problem_12_4_10_c (quotient : IsQuotientMap f) :
    T2Space F ↔ IsClosed (f.ker : Set E) := by
  haveI := (problem_12_4_10_a f quotient).1
  rw [IsTopologicalAddGroup.t2Space_iff_zero_closed,← quotient.isClosed_preimage]
  rfl
abbrev LinearQuotientSeparatedByClosedKernel := @problem_12_4_10_c -- 294:21
theorem problem_12_4_10_d (regular : Continuous f) :
    IsQuotientMap f ↔ IsOpenMap f ∧ Function.Surjective f :=
  ⟨fun quotient => ⟨(AddMonoidHom.isOpenQuotientMap_of_isQuotientMap quotient).isOpenMap,
    quotient.surjective⟩, fun ⟨opened,onto⟩ => opened.isQuotientMap regular onto⟩
abbrev LinearQuotientOpennessCriterion := @problem_12_4_10_d -- 294:21
end Quotient

end Wilansky.TopologyForAnalysis.Chapter12
