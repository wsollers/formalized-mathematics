import Wilansky.TopologyForAnalysis.Chapter08.Comparison
import Wilansky.TopologyForAnalysis.Chapter07.TotalBoundedness
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.Baire.CompleteMetrizable

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Filter Topology Chapter07

namespace Bohr

abbrev Test (A : Type*) [AddCommGroup A] [TopologicalSpace A] :=
  {χ : A →+ UnitAddCircle // Continuous χ}

variable {A : Type*} [AddCommGroup A] [TopologicalSpace A]

def evaluate (A : Type*) [AddCommGroup A] [TopologicalSpace A] : A →+ (Test A → UnitAddCircle) where
  toFun x χ := χ.val x
  map_zero' := funext fun χ => map_zero χ.val
  map_add' x y := funext fun χ => map_add χ.val x y

abbrev Hull (A : Type*) [AddCommGroup A] [TopologicalSpace A] :=
  (evaluate A).range.topologicalClosure

def canonical (A : Type*) [AddCommGroup A] [TopologicalSpace A] : A →+ Hull A :=
  (evaluate A).codRestrict (Hull A) fun x =>
    (evaluate A).range.le_topologicalClosure (AddMonoidHom.mem_range.mpr ⟨x,rfl⟩)

theorem separates : Function.Injective (canonical A) ↔
    ∀ x : A, x ≠ 0 → ∃ χ : Test A, χ.val x ≠ 0 := by
  constructor
  · intro inj x nonzero
    by_contra! vanishes
    apply nonzero
    apply inj
    rw [map_zero]
    exact Subtype.ext (funext vanishes)
  intro detect x y same
  by_contra ne
  obtain ⟨χ,nonzero⟩ := detect (x-y) (sub_ne_zero.mpr ne)
  have equal : χ.val x = χ.val y := congrFun (congrArg Subtype.val same) χ
  exact nonzero (by rw [map_sub,equal,sub_self])

def frequency (t : ℝ) : Test ℝ :=
  ⟨{ toFun := fun x => ↑(x*t)
     map_zero' := by rw [zero_mul,AddCircle.coe_zero]
     map_add' := fun x y => by rw [add_mul,AddCircle.coe_add] },
   (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_id.mul continuous_const)⟩

theorem injectiveLine : Function.Injective (canonical ℝ) := by
  apply separates.mpr
  intro x nonzero
  refine ⟨frequency (x⁻¹ * (1/2)),?_⟩
  change (↑(x * (x⁻¹ * (1/2))) : UnitAddCircle) ≠ 0
  rw [mul_inv_cancel_left₀ nonzero]
  intro zero
  have := (AddCircle.coe_eq_zero_iff_of_mem_Ico
    (show (1/2 : ℝ) ∈ Ico 0 1 by constructor <;> norm_num)).mp zero
  norm_num at this

theorem notEmbeddingLine : ¬ IsEmbedding (canonical ℝ) := by
  intro embedding
  have induced : IsInducing (evaluate ℝ) :=
    (IsEmbedding.subtypeVal.comp embedding).isInducing
  apply problem_7_2_2
  apply (totallyBounded_image_iff (AddMonoidHom.isUniformInducing_of_isInducing induced)).mp
  exact isCompact_univ.totallyBounded.subset (subset_univ _)

-- A common tail on an interval of frequencies controls the differences
-- of those frequencies. Windings by half a turn are then impossible.
private theorem realLimit {v : ℕ → ℝ}
    (tests : ∀ t : ℝ, Tendsto (fun n => (↑(v n * t) : UnitAddCircle)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  let F (N : ℕ) := {t : ℝ | ∀ n ≥ N, ‖(↑(v n * t) : UnitAddCircle)‖ ≤ 1/8}
  have closed (N : ℕ) : IsClosed (F N) := by
    simp only [F,setOf_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_le
      ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.mul continuous_id)).norm
      continuous_const
  have cover : ⋃ N, F N = univ := by
    apply eq_univ_of_forall
    intro t
    have small := (tests t).norm.eventually (gt_mem_nhds
      (show ‖(0 : UnitAddCircle)‖ < 1/8 by norm_num))
    obtain ⟨N,tail⟩ := eventually_atTop.mp small
    exact mem_iUnion.mpr ⟨N,fun n hn => (tail n hn).le⟩
  obtain ⟨N,t,inside⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  obtain ⟨r,pos,interval⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
  have bound (n : ℕ) (hn : N ≤ n) : |v n| * (r/2) ≤ 1/2 := by
    by_contra! large
    have nonzero : v n ≠ 0 := by intro zero; rw [zero,abs_zero,zero_mul] at large; norm_num at large
    let s := (1/2) / v n
    have near : t + s ∈ Metric.ball t r := by
      rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left]
      unfold s
      rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
      apply lt_trans _ (half_lt_self pos)
      exact (div_lt_iff₀ (abs_pos.mpr nonzero)).mpr (by rw [mul_comm]; exact large)
    have winding : (↑(v n * (t+s)) : UnitAddCircle) - ↑(v n * t) = ↑((1:ℝ)/2) := by
      rw [← AddCircle.coe_sub,mul_add,add_sub_cancel_left]
      unfold s
      rw [mul_div_cancel₀ _ nonzero]
    have estimate := (norm_sub_le (↑(v n * (t+s)) : UnitAddCircle) ↑(v n * t)).trans
      (add_le_add (interval near n hn) (interior_subset inside n hn))
    rw [winding,AddCircle.norm_half_period_eq] at estimate
    norm_num at estimate
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  have small := (tests (r/2)).norm.eventually (gt_mem_nhds
    (show ‖(0 : UnitAddCircle)‖ < ε * (r/2) by rw [norm_zero]; positivity))
  filter_upwards [eventually_ge_atTop N,small] with n hn close
  have short : |v n * (r/2)| ≤ |(1 : ℝ)|/2 := by
    rw [abs_mul,abs_of_pos (half_pos pos),abs_one]
    exact bound n hn
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr short,abs_mul,
    abs_of_pos (half_pos pos)] at close
  rw [Real.dist_eq,sub_zero]
  exact (mul_lt_mul_iff_left₀ (half_pos pos)).mp close

end Bohr

-- The injectivity qualification matters: the characters must separate points.
theorem p172_l14 (A : Type*) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] :
    CompactSpace (Bohr.Hull A) ∧ T2Space (Bohr.Hull A) ∧
    Continuous (Bohr.canonical A) ∧ DenseRange (Bohr.canonical A) ∧
    (Function.Injective (Bohr.canonical A) ↔ ∀ x : A, x ≠ 0 → ∃ χ : Bohr.Test A, χ.val x ≠ 0) ∧
    Function.Injective (Bohr.canonical ℝ) ∧ ¬ IsEmbedding (Bohr.canonical ℝ) := by
  refine ⟨isCompact_iff_compactSpace.mp (Bohr.evaluate A).range.isClosed_topologicalClosure.isCompact,
    inferInstance,?_,?_,Bohr.separates,Bohr.injectiveLine,Bohr.notEmbeddingLine⟩
  · have cont : Continuous (Bohr.evaluate A) := continuous_pi fun χ => χ.property
    exact cont.subtype_mk _
  · intro z
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,← range_comp]
    exact z.property
abbrev BohrEvaluationAndStrictCoarsening := @p172_l14

theorem p172_l18_real {u : ℕ → ℝ} {x : ℝ} :
    Tendsto (Bohr.canonical ℝ ∘ u) atTop (𝓝 (Bohr.canonical ℝ x)) ↔
      Tendsto u atTop (𝓝 x) := by
  refine ⟨fun limit => ?_,fun h => ((p172_l14 ℝ).2.2.1.tendsto x).comp h⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ordinary : Tendsto (fun n => u n - x) atTop (𝓝 0) := by
    apply Bohr.realLimit
    intro t
    have cont : Continuous (fun z : Bohr.Hull ℝ => z.val (Bohr.frequency t)) :=
      (continuous_apply _).comp continuous_subtype_val
    have projected : Tendsto (fun n => (↑(u n * t) : UnitAddCircle)) atTop
        (𝓝 (↑(x * t) : UnitAddCircle)) := (cont.tendsto _).comp limit
    simpa only [sub_mul,AddCircle.coe_sub,sub_self] using
      projected.sub (tendsto_const_nhds (x := (↑(x * t) : UnitAddCircle)))
  simpa only [Real.dist_eq,abs_zero] using ordinary.abs
abbrev BohrRealLinePreservesSequenceLimits := @p172_l18_real

end Wilansky.TopologyForAnalysis.Chapter08
