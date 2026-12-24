import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! §1.1. Real distance, the four metric axioms and their independence, subspaces
and discrete spaces (PDF 16–17, 19, 22–23). -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Filter Topology
open scoped Classical

variable {X Y : Type*} {d : X → X → ℝ}

/-- A total representative of a sequence whose terms are specified from m on. -/
def p016_l05 (m : ℤ) (u : ℕ → ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, m ≤ N ∧ ∀ n ≥ N, |x - u n| ≤ ε

abbrev RealConvergence := p016_l05

/-- PDF 16, lines 5–9. The sequence can start at any integer m.
An arbitrary natural-indexed extension agrees from m onward and
therefore has exactly the same limits, even when m is negative. -/
theorem realConvergenceOnIntegerTail (m : ℤ) (u : Set.Ici m → ℝ)
    (v : ℕ → ℝ) (agrees : ∀ n : ℕ, ∀ hn : m ≤ (n : ℤ), v n = u ⟨n,hn⟩) (x : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℤ, m ≤ N ∧
      ∀ n : Set.Ici m, N ≤ n.val → |x - u n| ≤ ε) ↔ RealConvergence m v x := by
  constructor
  · intro converges ε positive
    obtain ⟨N,afterStart,tailBound⟩ := converges ε positive
    -- Raising a negative threshold to zero loses only finitely many terms.
    refine ⟨N.toNat,by omega,?_⟩
    intro n beyond
    have validIndex : m ≤ (n : ℤ) := by omega
    rw [agrees n validIndex]
    exact tailBound ⟨n,validIndex⟩ (by change N ≤ (n : ℤ); omega)
  · intro converges ε positive
    obtain ⟨N,afterStart,tailBound⟩ := converges ε positive
    refine ⟨N,afterStart,?_⟩
    intro n beyond
    have validIndex : m ≤ (n.val.toNat : ℤ) := by omega
    have sameTerm : (⟨(n.val.toNat : ℤ),validIndex⟩ : Set.Ici m) = n :=
      Subtype.ext (Int.toNat_of_nonneg (by omega))
    have bound := tailBound n.val.toNat (by omega)
    rwa [agrees n.val.toNat validIndex,sameTerm] at bound

theorem realConvergence_iff (m : ℤ) (u : ℕ → ℝ) (x : ℝ) :
    RealConvergence m u x ↔ Tendsto u atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, _, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact (hN n hn).trans_lt (half_lt_self hε)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨max N m.toNat, by omega, fun n hn => ?_⟩
    rw [abs_sub_comm, ← Real.dist_eq]
    exact (hN n (le_trans (le_max_left ..) hn)).le

def p016_l14 (x y : ℝ) : ℝ := |x - y|

abbrev RealDistance := p016_l14

theorem p016_l15 : RealDistance 3 5 = 2 ∧ RealDistance 5 3 = 2 ∧ RealDistance 3 3 = 0 := by
  norm_num [RealDistance, p016_l14]

abbrev RealDistanceExamples := p016_l15

theorem lemma_1_1_1 (m : ℤ) (u : ℕ → ℝ) (x : ℝ) :
    RealConvergence m u x ↔ RealConvergence m (fun n => RealDistance (u n) x) 0 := by
  unfold RealConvergence p016_l05 RealDistance p016_l14
  simp only [zero_sub, abs_neg, abs_abs, abs_sub_comm x]

abbrev RealLimitByDistance := lemma_1_1_1
abbrev exercise_1_1_1 := lemma_1_1_1
abbrev ProveRealLimitByDistance := exercise_1_1_1

structure definition_1_1_2 (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  self : ∀ x, d x x = 0
  pos : ∀ x y, x ≠ y → 0 < d x y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

abbrev MetricLaws := @definition_1_1_2

theorem remark_1_1_3 (hd : ∀ x y, 0 ≤ d x y) :
    ((∀ x, d x x = 0) ∧ (∀ x y, x ≠ y → 0 < d x y)) ↔
      ∀ x y, d x y = 0 ↔ x = y := by
  constructor
  · rintro ⟨hs, hp⟩ x y
    exact ⟨fun h => by_contra fun hne => (hp x y hne).ne' h, fun h => h ▸ hs _⟩
  · exact fun h => ⟨fun x => (h x x).mpr rfl,
      fun x y hne => (hd x y).lt_of_ne (Ne.symm (mt (h x y).mp hne))⟩

abbrev SeparationCriterion := @remark_1_1_3

theorem definition_1_1_2.zero_iff (hd : MetricLaws d) (x y : X) : d x y = 0 ↔ x = y :=
  (remark_1_1_3 hd.nonneg).mp ⟨hd.self, hd.pos⟩ x y

abbrev asMetricSpace (hd : MetricLaws d) : MetricSpace X where
  dist := d
  dist_self := hd.self
  dist_comm := hd.symm
  dist_triangle := hd.triangle
  eq_of_dist_eq_zero := (hd.zero_iff ..).mp

theorem distLaws (X : Type*) [MetricSpace X] : MetricLaws (dist : X → X → ℝ) :=
  ⟨fun _ _ => dist_nonneg, dist_self, fun _ _ => dist_pos.mpr, dist_comm, dist_triangle⟩

theorem example_1_1_4 : MetricLaws RealDistance :=
  ⟨fun _ _ => abs_nonneg _, fun x => by simp [RealDistance, p016_l14],
    fun _ _ h => abs_pos.mpr (sub_ne_zero.mpr h), abs_sub_comm, abs_sub_le⟩

abbrev RealLineMetric := example_1_1_4
abbrev exercise_1_1_2 := example_1_1_4
abbrev VerifyRealLineMetric := exercise_1_1_2

theorem pullbackLaws (hd : MetricLaws d) (f : Y → X) (hf : Function.Injective f) :
    MetricLaws (fun x y => d (f x) (f y)) :=
  ⟨fun _ _ => hd.nonneg .., fun _ => hd.self _, fun _ _ h => hd.pos _ _ (hf.ne h),
    fun _ _ => hd.symm .., fun _ _ _ => hd.triangle ..⟩

theorem example_1_1_5 (hd : MetricLaws d) (Y : Set X) :
    MetricLaws (fun x y : Y => d x y) :=
  pullbackLaws hd Subtype.val Subtype.val_injective

abbrev InducedMetric := @example_1_1_5
abbrev exercise_1_1_4 := @example_1_1_5
abbrev VerifyInducedMetric := @exercise_1_1_4

theorem p017_l32 (a b : ℝ) :
    MetricLaws (fun x y : ℤ => RealDistance x y) ∧
      MetricLaws (fun x y : Set.Icc a b => RealDistance x y) :=
  ⟨pullbackLaws example_1_1_4 _ Int.cast_injective, example_1_1_5 example_1_1_4 _⟩

abbrev IntegerAndIntervalMetrics := p017_l32

def discreteDistance (x y : X) : ℝ := if x = y then 0 else 1

theorem example_1_1_11 (X : Type*) : MetricLaws (discreteDistance (X := X)) := by
  refine ⟨fun x y => ?_, fun x => ?_, fun x y h => ?_, fun x y => ?_, fun x y z => ?_⟩
  · unfold discreteDistance
    split <;> norm_num
  · simp [discreteDistance]
  · simp [discreteDistance, h]
  · simp [discreteDistance, eq_comm]
  · by_cases h : x = y
    · simp [h, discreteDistance]
    by_cases k : y = z
    · simp [k, discreteDistance]
    unfold discreteDistance
    split <;> norm_num [h, k]

abbrev DiscreteMetric := example_1_1_11
abbrev exercise_1_1_11 := example_1_1_11
abbrev VerifyDiscreteMetric := exercise_1_1_11

theorem exercise_1_1_3_a :
    ∃ d : Bool → Bool → ℝ, (∀ x y, 0 ≤ d x y) ∧ ¬ (∀ x, d x x = 0) ∧
      (∀ x y, x ≠ y → 0 < d x y) ∧ (∀ x y, d x y = d y x) ∧
      ∀ x y z, d x z ≤ d x y + d y z := by
  exact ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun h => one_ne_zero (h false),
    fun _ _ _ => zero_lt_one, fun _ _ => rfl, fun _ _ _ => by norm_num⟩

abbrev SelfAxiomIndependent := exercise_1_1_3_a

theorem exercise_1_1_3_b :
    ∃ d : Bool → Bool → ℝ, (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧
      ¬ (∀ x y, x ≠ y → 0 < d x y) ∧ (∀ x y, d x y = d y x) ∧
      ∀ x y z, d x z ≤ d x y + d y z := by
  exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => rfl,
    fun h => (lt_irrefl _) (h true false (by decide)), fun _ _ => rfl, fun _ _ _ => by simp⟩

abbrev PositivityIndependent := exercise_1_1_3_b

theorem exercise_1_1_3_c :
    ∃ d : Bool → Bool → ℝ, (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧
      (∀ x y, x ≠ y → 0 < d x y) ∧ ¬ (∀ x y, d x y = d y x) ∧
      ∀ x y z, d x z ≤ d x y + d y z := by
  refine ⟨fun x y => if x = y then 0 else if x then 1 else 2, ?_, by simp, ?_, ?_, ?_⟩
  · rintro (_|_) (_|_) <;> norm_num
  · rintro (_|_) (_|_) <;> norm_num
  · intro h
    have := h false true
    norm_num at this
  · rintro (_|_) (_|_) (_|_) <;> norm_num

abbrev SymmetryIndependent := exercise_1_1_3_c

theorem exercise_1_1_3_d :
    ∃ d : Fin 3 → Fin 3 → ℝ, (∀ x y, 0 ≤ d x y) ∧ (∀ x, d x x = 0) ∧
      (∀ x y, x ≠ y → 0 < d x y) ∧ (∀ x y, d x y = d y x) ∧
      ¬ (∀ x y z, d x z ≤ d x y + d y z) := by
  refine ⟨fun x y => if x = y then 0 else if x = 1 ∨ y = 1 then 1 else 3,
    fun x y => ?_, by simp, fun x y h => ?_, fun x y => ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp only [if_neg h]
    split <;> norm_num
  · simp [eq_comm, or_comm]
  · intro h
    have := h 0 1 2
    norm_num [show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (1 : Fin 3) ≠ 2 by decide] at this

abbrev TriangleIndependent := exercise_1_1_3_d

end
end Tao.Analysis2.Chapter01
