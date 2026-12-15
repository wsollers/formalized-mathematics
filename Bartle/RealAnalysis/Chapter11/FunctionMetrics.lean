import Bartle.RealAnalysis.Chapter11.Metrics
import Bartle.RealAnalysis.Chapter07.ClassExercises
import Bartle.RealAnalysis.Chapter08.Interchange
import Bartle.RealAnalysis.Chapter08.Supremum
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

namespace Bartle.RealAnalysis.Chapter11
noncomputable section
open Set Filter Topology Chapter03 Chapter07 Chapter08 MeasureTheory

abbrev seg := Icc (0:ℝ) 1
abbrev p340_l42 := C(↥seg, ℝ)
abbrev UnitCurve := p340_l42

-- Extension by the end values lets the earlier real-domain predicates apply.
def extendCurve (f : UnitCurve) (x : ℝ) := f (projIcc 0 1 zero_le_one x)

lemma extendOn (f : UnitCurve) {x : ℝ} (hx : x ∈ seg) :
    extendCurve f x = f ⟨x,hx⟩ := by rw [extendCurve,projIcc_of_mem zero_le_one hx]

lemma extendsContinuously (f : UnitCurve) : Continuous (extendCurve f) :=
  f.continuous.comp continuous_projIcc

def supDist (f g : UnitCurve) := SupNorm seg (extendCurve f - extendCurve g)

theorem p340_l47 (f g : UnitCurve) : supDist f g = dist f g := by
  have b := theorem_11_3_5_1 (K := seg) isCompact_Icc
    ((extendsContinuously f).sub (extendsContinuously g)).continuousOn
  apply le_antisymm
  · apply (p242_l53 b dist_nonneg).mpr
    intro x hx
    rw [Pi.sub_apply,extendOn f hx,extendOn g hx,← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist _
  · apply (ContinuousMap.dist_le (supNonneg b)).mpr
    rintro ⟨x,hx⟩
    rw [Real.dist_eq,← extendOn f hx,← extendOn g hx]
    exact leSup b hx

theorem hint_11_4_2 (f g h : UnitCurve) (x : seg) :
    |f x-g x| ≤ |f x-h x|+|h x-g x| ∧
    |f x-h x|+|h x-g x| ≤ supDist f h + supDist h g := by
  rw [p340_l47,p340_l47]
  refine ⟨abs_sub_le ..,?_⟩
  change dist (f x) (h x) + dist (h x) (g x) ≤ _
  exact add_le_add (ContinuousMap.dist_apply_le_dist x) (ContinuousMap.dist_apply_le_dist x)

theorem example_11_4_2_d : MetricLaws supDist := by
  have e : supDist = dist := funext fun f => funext (p340_l47 f)
  rw [e]
  exact laws _

def deviation (f g : UnitCurve) := fun t => |extendCurve f t-extendCurve g t|
def areaDist (f g : UnitCurve) := J (deviation f g) 0 1

lemma devCont (f g : UnitCurve) : Continuous (deviation f g) :=
  ((extendsContinuously f).sub (extendsContinuously g)).abs

lemma devInt (f g : UnitCurve) (a b : ℝ) : IntervalIntegrable (deviation f g) volume a b :=
  (devCont f g).intervalIntegrable a b

theorem p340_l54 (f g : UnitCurve) : HasR (deviation f g) 0 1 (areaDist f g) :=
  value zero_lt_one (theorem_7_2_6 zero_lt_one (devCont f g).continuousOn)

theorem example_11_4_2_e : MetricLaws areaDist := by
  refine ⟨fun f g => intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _),
    ?_,?_,?_⟩
  · intro f g
    constructor
    · intro h
      have z := exercise_7_2_8 zero_lt_one (devCont f g).continuousOn (fun _ _ => abs_nonneg _) h
      ext ⟨x,hx⟩
      simpa only [deviation,extendOn f hx,extendOn g hx,abs_eq_zero,sub_eq_zero] using z x hx
    · rintro rfl; simp [areaDist,J,deviation]
  · intro f g
    have e : deviation f g = deviation g f := funext fun _ => abs_sub_comm ..
    rw [areaDist,areaDist,e]
  · intro f g h
    unfold areaDist J
    rw [← intervalIntegral.integral_add (devInt f h _ _) (devInt h g _ _)]
    exact intervalIntegral.integral_mono_on zero_le_one (devInt f g _ _)
      ((devInt f h _ _).add (devInt h g _ _)) (fun _ _ => abs_sub_le ..)

theorem exercise_11_4_2 : MetricLaws supDist ∧ MetricLaws areaDist :=
  ⟨example_11_4_2_d,example_11_4_2_e⟩

theorem example_11_4_5_b (F : ℕ → UnitCurve) (f : UnitCurve) :
    ConvergesIn supDist F f ↔ UniformLimit (fun n => extendCurve (F n)) (extendCurve f) seg := by
  have b (g : UnitCurve) := theorem_11_3_5_1 (K := seg) isCompact_Icc
    (extendsContinuously g).continuousOn
  rw [p341_l43 example_11_4_2_d,lemma_8_1_8 (fun n _ => b (F n)),and_iff_right (b f)] <;> rfl

theorem p342_l45 {F : ℕ → UnitCurve} (h : CauchyIn supDist F) :
    (∀ ε > 0, ∃ H : ℕ, 1 ≤ H ∧ ∀ n ≥ H, ∀ m ≥ H, ∀ x : seg, |F n x-F m x| < ε) ∧
    ∀ x : seg, CauchySeq (fun n => F n x) := by
  have p : ∀ ε > 0, ∃ H : ℕ, 1 ≤ H ∧ ∀ n ≥ H, ∀ m ≥ H, ∀ x : seg, |F n x-F m x| < ε := by
    intro e he
    obtain ⟨H,l,k⟩ := h e he
    refine ⟨H,l,fun n i m j x => ?_⟩
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist x).trans_lt (by rw [← p340_l47]; exact k n i m j)
  refine ⟨p,fun x => definition_3_5_1.mpr fun e he => ?_⟩
  obtain ⟨H,_,k⟩ := p e he
  exact ⟨H,fun n i m j => k n i m j x⟩

theorem p342_l53 {F : ℕ → UnitCurve} {f : seg → ℝ}
    (t : ∀ x, Lim (fun n => F n x) (f x)) {H : ℕ} {ε : ℝ}
    (k : ∀ n ≥ H, ∀ m ≥ H, ∀ x : seg, |F n x-F m x| < ε) :
    ∀ n ≥ H, ∀ x : seg, |F n x-f x| ≤ ε :=
  fun n i x => le_of_tendsto (tendsto_const_nhds.sub (t x)).abs
    ((eventually_ge_atTop H).mono fun m j => (k n i m j x).le)

theorem example_11_4_8_b : CompleteIn supDist := by
  intro F h
  have c : PairControl (fun n => extendCurve (F n)) seg := by
    intro e p
    obtain ⟨H,l,k⟩ := (p342_l45 h).1 e p
    refine ⟨H,l,fun n i m j x hx => ?_⟩
    dsimp only
    rw [extendOn _ hx,extendOn _ hx]
    exact (k n i m j ⟨x,hx⟩).le
  obtain ⟨g,t⟩ := p244_l21.mpr c
  have cg := theorem_8_2_2 (fun n _ => (extendsContinuously (F n)).continuousOn) t
  let f : UnitCurve := ⟨seg.restrict g,continuousOn_iff_continuous_restrict.mp cg⟩
  refine ⟨f,(example_11_4_5_b F f).mpr (p241_l60.mpr ?_)⟩
  intro e p
  obtain ⟨K,l,r⟩ := p241_l60.mp t e p
  refine ⟨K,l,fun n i x hx => ?_⟩
  rw [extendOn f hx]
  exact r n i x hx

abbrev UnitContinuousFunctions := @p340_l42
abbrev UniformNormIsDistance := @p340_l47
abbrev UniformTrianglePointwise := @hint_11_4_2
abbrev SupremumMetric := @example_11_4_2_d
abbrev AreaRiemannWitness := @p340_l54
abbrev IntegralMetric := @example_11_4_2_e
abbrev VerifyFunctionMetrics := @exercise_11_4_2
abbrev SupremumMetricConvergence := @example_11_4_5_b
abbrev UniformTailPointwiseCauchy := @p342_l45
abbrev PassPairBoundToLimit := @p342_l53
abbrev UniformMetricComplete := @example_11_4_8_b

end
end Bartle.RealAnalysis.Chapter11
