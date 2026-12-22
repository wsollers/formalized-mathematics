import Vasudeva.MetricSpaces.Chapter01.Inequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.GCongr

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter01
open Set
open scoped ENNReal NNReal
variable {X Y : Type*}

structure definition_1_2_1 (d : X → X → ℝ) : Prop where
  points : Nonempty X
  nonneg : ∀ x y, 0 ≤ d x y
  zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
abbrev IsMetric := @definition_1_2_1

lemma metricDist (X : Type*) [Nonempty X] [MetricSpace X] :
    definition_1_2_1 (dist : X → X → ℝ) :=
  ⟨inferInstance, fun _ _ => dist_nonneg, fun _ _ => dist_eq_zero, dist_comm, dist_triangle⟩

def definition_1_2_1.space {d : X → X → ℝ} (laws : definition_1_2_1 d) : MetricSpace X where
  dist := d
  dist_self x := (laws.zero x x).mpr rfl
  dist_comm := laws.symm
  dist_triangle := laws.triangle
  eq_of_dist_eq_zero := fun {x y} => (laws.zero x y).mp

lemma pullMetric [Nonempty X] [MetricSpace Y] {f : X → Y} (injective : Function.Injective f) :
    definition_1_2_1 (fun x y => dist (f x) (f y)) :=
  ⟨inferInstance, fun _ _ => dist_nonneg, fun _ _ => dist_eq_zero.trans injective.eq_iff,
    fun _ _ => dist_comm _ _, fun _ _ _ => dist_triangle _ _ _⟩

theorem p035_l24 [MetricSpace X] (s : Set X) (inhabited : s.Nonempty) :
    definition_1_2_1 (fun x y : s => dist (x : X) y) := by
  letI : Nonempty s := inhabited.to_subtype
  exact metricDist s
abbrev SubspaceDistance := @p035_l24

theorem example_1_2_2_i : definition_1_2_1 (fun x y : ℝ => |x-y|) := by
  simpa only [show (dist : ℝ → ℝ → ℝ) = (fun x y => |x-y|) from funext fun x =>
    funext fun y => Real.dist_eq x y] using metricDist ℝ
abbrev RealAbsoluteDistance := example_1_2_2_i

abbrev Tuple (p : ℝ≥0∞) (n : ℕ) := PiLp p (fun _ : Fin n => ℝ)
variable {n : ℕ}

theorem example_1_2_2_ii (n : ℕ) :
    definition_1_2_1 (fun x y : Tuple 2 n => Real.sqrt (∑ i, (x i - y i)^2)) := by
  have formula : (dist : Tuple 2 n → Tuple 2 n → ℝ) =
      fun x y => Real.sqrt (∑ i, (x i - y i)^2) := by
    funext x y
    simp only [PiLp.dist_eq_of_L2, Real.dist_eq, sq_abs]
  rw [← formula]
  exact metricDist _
abbrev EuclideanMetric := example_1_2_2_ii

theorem p035_l44 (x y : Tuple 2 2) :
    dist x y = Real.sqrt ((x 0 - y 0)^2 + (x 1 - y 1)^2) := by
  simp [PiLp.dist_eq_of_L2, Real.dist_eq, Fin.sum_univ_two]
abbrev PlaneDistance := p035_l44

def pad {p : ℝ≥0∞} (x : Tuple p n) : Tuple p (n+1) := WithLp.toLp p (Fin.snoc x 0)

theorem p037_l01 {p : ℝ≥0∞} [Fact (1 ≤ p)] (positive : 0 < p.toReal)
    (x y : Tuple p n) : dist (pad x) (pad y) = dist x y := by
  rw [PiLp.dist_eq_sum positive, PiLp.dist_eq_sum positive, Fin.sum_univ_castSucc]
  simp [pad, Real.zero_rpow positive.ne']
abbrev PadZeroDistance := @p037_l01

theorem p036_l58 (x y : Tuple 2 n) : dist (pad x) (pad y) = dist x y :=
  p037_l01 (by norm_num) x y
abbrev EuclideanHyperplane := @p036_l58

theorem example_1_2_2_iii {p : ℝ≥0∞} [Fact (1 ≤ p)] (positive : 0 < p.toReal) (n : ℕ) :
    definition_1_2_1 (fun x y : Tuple p n =>
      (∑ i, |x i - y i| ^ p.toReal) ^ (1 / p.toReal)) := by
  have formula : (dist : Tuple p n → Tuple p n → ℝ) =
      fun x y => (∑ i, |x i - y i| ^ p.toReal) ^ (1 / p.toReal) := by
    funext x y
    simp only [PiLp.dist_eq_sum positive, Real.dist_eq]
  rw [← formula]
  exact metricDist _
abbrev FinitePowerMetric := @example_1_2_2_iii

theorem example_1_2_2_iv (n : ℕ) :
    definition_1_2_1 (fun x y : Tuple ∞ n => ⨆ i, |x i - y i|) := by
  have formula : (dist : Tuple ∞ n → Tuple ∞ n → ℝ) =
      fun x y => ⨆ i, |x i - y i| := by
    funext x y
    simp only [PiLp.dist_eq_iSup, Real.dist_eq]
  rw [← formula]
  exact metricDist _
abbrev MaximumMetric := example_1_2_2_iv

theorem p037_l24 : ∃ x y : Fin 2 → ℝ,
    dist (WithLp.toLp 1 x) (WithLp.toLp 1 y) ≠ dist x y := by
  refine ⟨fun _ => 1, fun _ => 0, ?_⟩
  rw [PiLp.dist_eq_of_L1, dist_pi_const]
  norm_num [Fin.sum_univ_two, Real.dist_eq]
abbrev DifferentTupleDistances := p037_l24

open Classical in
def discrete (x y : X) : ℝ := if x = y then 0 else 1

theorem example_1_2_2_v (X : Type*) [Nonempty X] :
    definition_1_2_1 (discrete : X → X → ℝ) := by
  classical
  refine ⟨inferInstance, fun _ _ => ?_, fun _ _ => ?_, fun x y => ?_, fun x y z => ?_⟩
  · unfold discrete; split <;> norm_num
  · simp [discrete]
  · simp [discrete, eq_comm]
  · unfold discrete; split_ifs <;> first | norm_num; done | grind
abbrev DiscreteMetric := @example_1_2_2_v

theorem p037_l34 (s : Set X) (inhabited : s.Nonempty) :
    definition_1_2_1 (fun x y : s => discrete (x : X) y) ∧
      ∀ x y : s, discrete (x : X) y = discrete x y := by
  classical
  have same (x y : s) : discrete (x : X) y = discrete x y := by
    by_cases equal : x = y <;> simp [discrete, Subtype.val_inj, equal]
  letI : Nonempty s := inhabited.to_subtype
  exact ⟨by simp_rw [same]; exact example_1_2_2_v _, same⟩
abbrev DiscreteSubspace := @p037_l34

abbrev BoundedMaps (S E : Type*) [NormedAddCommGroup E] := lp (fun _ : S => E) ∞
abbrev PowerSpace (E : Type*) [NormedAddCommGroup E] (p : ℝ≥0∞) := lp (fun _ : ℕ => E) p

variable {E S : Type*} [NormedAddCommGroup E]

theorem example_1_2_2_viii (S E : Type*) [Nonempty S] [NormedAddCommGroup E] :
    definition_1_2_1 (fun f g : BoundedMaps S E => ⨆ i, ‖f i - g i‖) := by
  have formula : (dist : BoundedMaps S E → BoundedMaps S E → ℝ) =
      fun f g => ⨆ i, ‖f i - g i‖ := by
    funext f g
    rw [dist_eq_norm, lp.norm_eq_ciSup]
    rfl
  rw [← formula]
  exact metricDist _
abbrev UniformMetric := @example_1_2_2_viii

theorem example_1_2_2_vi (E : Type*) [NormedAddCommGroup E] :
    definition_1_2_1 (fun f g : BoundedMaps ℕ E => ⨆ i, ‖f i - g i‖) :=
  example_1_2_2_viii ℕ E
abbrev BoundedSequenceMetric := @example_1_2_2_vi

theorem p038_l35 [Nonempty S] (f g : BoundedMaps S E) {M N : ℝ}
    (left : ∀ i, ‖f i‖ ≤ M) (right : ∀ i, ‖g i‖ ≤ N) :
    0 ≤ dist f g ∧ dist f g ≤ M + N := by
  refine ⟨dist_nonneg, ?_⟩
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (lp.norm_le_of_forall_le' _ left)
    (lp.norm_le_of_forall_le' _ right))
abbrev UniformDifferenceBound := @p038_l35

theorem example_1_2_2_vii {p : ℝ≥0∞} [Fact (1 ≤ p)] (positive : 0 < p.toReal)
    (x y : PowerSpace E p) :
    (Summable fun i => ‖x i - y i‖ ^ p.toReal) ∧
    dist x y = (∑' i, ‖x i - y i‖ ^ p.toReal) ^ (1/p.toReal) := by
  refine ⟨(lp.memℓp (x-y)).summable positive, ?_⟩
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow positive]
  rfl
abbrev SequencePowerDistance := @example_1_2_2_vii

theorem example_1_2_2_ix {a b : ℝ} (order : a ≤ b) (f g : C(Icc a b, E)) :
    dist f g = ⨆ x, ‖f x - g x‖ ∧ ∃ x, dist f g = ‖f x - g x‖ := by
  letI : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr order⟩⟩
  constructor
  · rw [ContinuousMap.dist_eq_iSup]
    simp only [dist_eq_norm]
  obtain ⟨point, _, maximum⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (f.continuous.dist g.continuous).continuousOn
  refine ⟨point, ?_⟩
  rw [← dist_eq_norm]
  exact le_antisymm (ContinuousMap.dist_le_iff_of_nonempty.mpr fun x => maximum (mem_univ x))
    (ContinuousMap.dist_apply_le_dist point)
abbrev MaximumVerticalSeparation := @example_1_2_2_ix

theorem p039_l26 {a b : ℝ} :
    ∃ includeMap : C(Icc a b, E) → BoundedMaps (Icc a b) E,
      Isometry includeMap ∧ ∀ f x, includeMap f x = f x := by
  let includeMap : C(Icc a b, E) → BoundedMaps (Icc a b) E :=
    fun f => ⟨fun x => f x, memℓp_infty (E := fun _ : Icc a b => E) (f := fun x => f x)
      (isCompact_range f.continuous.norm).bddAbove⟩
  refine ⟨includeMap, Isometry.of_dist_eq fun f g => ?_, fun _ _ => rfl⟩
  rw [dist_eq_norm, lp.norm_eq_ciSup, ContinuousMap.dist_eq_iSup]
  change (⨆ x, ‖f x - g x‖) = ⨆ x, dist (f x) (g x)
  simp only [dist_eq_norm]
abbrev ContinuousSubspaceIsometry := @p039_l26

end Vasudeva.MetricSpaces.Chapter01
