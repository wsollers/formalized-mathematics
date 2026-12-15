import Bartle.RealAnalysis.Chapter11.Continuous
import Bartle.RealAnalysis.Chapter03.Cauchy
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.Instances.Rat

/-! §11.4. Keep the distance explicit: the same carrier can have several metrics. -/
namespace Bartle.RealAnalysis.Chapter11
noncomputable section
open Set Filter Topology Chapter03
open scoped Classical
variable {S T : Type*} {d : S → S → ℝ}

structure definition_11_4_1 (d : S → S → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  separates : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x y ≤ d x z + d z y

abbrev MetricLaws := @definition_11_4_1

def p340_l14 (h : MetricLaws d) : MetricSpace S where
  dist := d
  dist_self x := (h.separates x x).mpr rfl
  dist_comm := h.symm
  dist_triangle x y z := h.triangle x z y
  eq_of_dist_eq_zero := (h.separates _ _).mp

lemma laws (S : Type*) [MetricSpace S] : MetricLaws (dist : S → S → ℝ) :=
  ⟨fun _ _ => dist_nonneg,fun _ _ => dist_eq_zero,dist_comm,fun x y z => dist_triangle x z y⟩

lemma pull (h : MetricLaws d) (f : T → S) (i : Function.Injective f) :
    MetricLaws (fun x y => d (f x) (f y)) :=
  ⟨fun _ _ => h.nonneg ..,fun _ _ => (h.separates ..).trans i.eq_iff,
    fun _ _ => h.symm ..,fun _ _ _ => h.triangle ..⟩

theorem example_11_4_2_a : MetricLaws (fun x y : ℝ => |x-y|) :=
  ⟨fun _ _ => abs_nonneg _,fun _ _ => abs_eq_zero.trans sub_eq_zero,abs_sub_comm,
    fun x y z => abs_sub_le x z y⟩

abbrev Plane := ℝ × ℝ
def euclid (p q : Plane) := Real.sqrt ((p.1-q.1)^2 + (p.2-q.2)^2)
def taxi (p q : Plane) := |p.1-q.1| + |p.2-q.2|
def chess (p q : Plane) := max |p.1-q.1| |p.2-q.2|

theorem example_11_4_2_b : MetricLaws euclid := by
  let e : Plane → WithLp 2 Plane := WithLp.toLp 2
  have E : euclid = fun p q => dist (e p) (e q) := by
    funext p q
    rw [WithLp.prod_dist_eq_of_L2,Real.dist_eq,Real.dist_eq,sq_abs,sq_abs] <;> rfl
  rw [E]
  exact pull (laws _) e (fun _ _ h => congrArg WithLp.ofLp h)

theorem hint_11_4_1 (p q r : Plane) :
    taxi p q ≤ (|p.1-r.1|+|r.1-q.1|) + (|p.2-r.2|+|r.2-q.2|) ∧
    (|p.1-r.1|+|r.1-q.1|) + (|p.2-r.2|+|r.2-q.2|) = taxi p r + taxi r q :=
  ⟨add_le_add (abs_sub_le ..) (abs_sub_le ..),by unfold taxi; ring⟩

theorem example_11_4_2_c : MetricLaws taxi ∧ MetricLaws chess := by
  refine ⟨⟨fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _),?_,?_,fun p q r =>
    (hint_11_4_1 p q r).1.trans_eq (hint_11_4_1 p q r).2⟩,?_⟩
  · intro p q
    unfold taxi
    rw [add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _),abs_eq_zero,
      abs_eq_zero,sub_eq_zero,sub_eq_zero,Prod.ext_iff]
  · intro p q; unfold taxi; rw [abs_sub_comm p.1,abs_sub_comm p.2]
  · have e : chess = (dist : Plane → Plane → ℝ) := by
      funext p q
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] <;> rfl
    rw [e]
    exact laws Plane

def discrete (x y : S) : ℝ := if x = y then 0 else 1

theorem hint_11_4_3 (x y z : S) :
    (x ≠ y ↔ discrete x y = 1) ∧
    (x ≠ y → discrete x z + discrete z y = if z = x ∨ z = y then 1 else 2) := by
  refine ⟨by by_cases e : x = y <;> simp [discrete,e],fun h => ?_⟩
  by_cases a : z = x
  · subst z; simp [discrete,h]
  by_cases b : z = y
  · subst z; simp [discrete,h]
  norm_num [discrete,a,Ne.symm a,b,h]

theorem example_11_4_2_f : MetricLaws (discrete : S → S → ℝ) := by
  have p (x y : S) : 0 ≤ discrete x y := by unfold discrete; split <;> norm_num
  refine ⟨p,fun x y => by simp [discrete],fun x y => by simp [discrete,eq_comm],?_⟩
  intro x y z
  by_cases h : x = y
  · subst y; simpa [discrete] using add_nonneg (p x z) (p z x)
  rw [(hint_11_4_3 x y z).1.mp h,(hint_11_4_3 x y z).2 h]
  split <;> norm_num

theorem p341_l12 (h : MetricLaws d) (A : Set S) :
    MetricLaws (fun x y : A => d x y) := pull h _ Subtype.val_injective

theorem p341_l15 : MetricLaws (fun x y : ℚ => |(x:ℝ)-y|) :=
  pull example_11_4_2_a _ Rat.cast_injective

def definition_11_4_3 (d : S → S → ℝ) (x : S) (ε : ℝ) := {y | d x y < ε}
def p341_l28 (d : S → S → ℝ) (x : S) (U : Set S) :=
  ∃ ε > 0, definition_11_4_3 d x ε ⊆ U
abbrev p341_l34 (S : Type*) := Chapter03.p065_l09 S

lemma padSequence (u : p341_l34 S) : ∃ v : ℕ → S, ∀ n : ℕ+, v n = u n :=
  ⟨fun n => if h : 0 < n then u ⟨n,h⟩ else u 1,fun n => by cases n; simp_all⟩

def definition_11_4_4 (d : S → S → ℝ) (u : ℕ → S) (x : S) :=
  ∀ ε > 0, ∃ K : ℕ, 1 ≤ K ∧ ∀ n ≥ K, u n ∈ definition_11_4_3 d x ε
def definition_11_4_6 (d : S → S → ℝ) (u : ℕ → S) :=
  ∀ ε > 0, ∃ H : ℕ, 1 ≤ H ∧ ∀ n ≥ H, ∀ m ≥ H, d (u n) (u m) < ε
def definition_11_4_7 (d : S → S → ℝ) :=
  ∀ u : ℕ → S, definition_11_4_6 d u → ∃ x, definition_11_4_4 d u x

abbrev DistanceBall := @definition_11_4_3
abbrev MetricNeighborhood := @p341_l28
abbrev MetricSequence := @p341_l34
abbrev ConvergesIn := @definition_11_4_4
abbrev CauchyIn := @definition_11_4_6
abbrev CompleteIn := @definition_11_4_7

theorem p341_l43 (h : MetricLaws d) (u : ℕ → S) (x : S) :
    ConvergesIn d u x ↔ Lim (fun n => d (u n) x) 0 := by
  rw [definition_3_1_3]
  simp only [ConvergesIn,definition_11_4_4,DistanceBall,definition_11_4_3,mem_setOf_eq,
    sub_zero,abs_of_nonneg (h.nonneg _ _),h.symm x]

section Standard
variable [PseudoMetricSpace S]

lemma ballBridge (x : S) (r : ℝ) : DistanceBall dist x r = Metric.ball x r := by
  ext y; simp only [DistanceBall,definition_11_4_3,mem_setOf_eq,Metric.mem_ball,dist_comm x]

lemma neighborhoodBridge (x : S) (U : Set S) : MetricNeighborhood dist x U ↔ U ∈ 𝓝 x := by
  simp only [MetricNeighborhood,p341_l28,ballBridge,Metric.mem_nhds_iff]

lemma convergenceBridge {u : ℕ → S} {x : S} :
    ConvergesIn dist u x ↔ Tendsto u atTop (𝓝 x) := by
  simp only [ConvergesIn,definition_11_4_4,ballBridge,Metric.mem_ball,Metric.tendsto_atTop]
  exact ⟨fun h e p => by obtain ⟨n,_,k⟩ := h e p; exact ⟨n,k⟩,
    fun h e p => by obtain ⟨n,k⟩ := h e p; exact ⟨max 1 n,le_max_left ..,
      fun m i => k m ((le_max_right ..).trans i)⟩⟩

lemma cauchyBridge {u : ℕ → S} : CauchyIn dist u ↔ CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  exact ⟨fun h e p => by obtain ⟨n,_,k⟩ := h e p; exact ⟨n,k⟩,
    fun h e p => by obtain ⟨n,k⟩ := h e p; exact ⟨max 1 n,le_max_left ..,
      fun m i r j => k m ((le_max_right ..).trans i) r ((le_max_right ..).trans j)⟩⟩

lemma completeBridge : CompleteIn (dist : S → S → ℝ) ↔ CompleteSpace S := by
  simp only [CompleteIn,definition_11_4_7,cauchyBridge,convergenceBridge]
  refine ⟨Metric.complete_of_cauchySeq_tendsto,?_⟩
  intro c u h
  letI := c
  exact cauchySeq_tendsto_of_complete h
end Standard

abbrev MetricSpaceOfLaws := @p340_l14
abbrev RealDistanceMetric := @example_11_4_2_a
abbrev EuclideanPlaneMetric := @example_11_4_2_b
abbrev CoordinateTriangleSum := @hint_11_4_1
abbrev OtherPlaneMetrics := @example_11_4_2_c
abbrev DiscreteDetour := @hint_11_4_3
abbrev DiscreteDistanceMetric := @example_11_4_2_f
abbrev RestrictMetric := @p341_l12
abbrev RationalDistanceMetric := @p341_l15
abbrev DistanceToLimit := @p341_l43

end
end Bartle.RealAnalysis.Chapter11
