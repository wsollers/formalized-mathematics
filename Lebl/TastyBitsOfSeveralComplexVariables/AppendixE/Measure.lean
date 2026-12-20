import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
open MeasureTheory Set Filter Metric
open scoped ENNReal Pointwise Topology Function

abbrev p229_l11 := MeasurableSpace
abbrev SigmaAlgebra := p229_l11

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem p229_l12 {s : ℕ → Set X} (h : ∀ i, MeasurableSet (s i)) :
    (∀ i, MeasurableSet (s i)ᶜ) ∧ MeasurableSet (⋃ i, s i) ∧ MeasurableSet (⋂ i, s i) :=
  ⟨fun i => (h i).compl, .iUnion h, .iInter h⟩
abbrev SigmaAlgebraOperations := @p229_l12

abbrev p229_l14 := @Measure
abbrev PositiveMeasure := @p229_l14

theorem p229_l15 (μ : Measure X) {s : ℕ → Set X} (h : ∀ i, MeasurableSet (s i))
    (d : Pairwise (Disjoint on s)) :
    μ ∅ = 0 ∧ μ (⋃ i, s i) = ∑' i, μ (s i) :=
  ⟨measure_empty, measure_iUnion d h⟩
abbrev CountableAdditivity := @p229_l15

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem p229_l16 {n : ℕ} (a b : Fin n → ℝ) :
    volume ((fun x : V n => WithLp.ofLp x) ⁻¹' Icc a b) =
      ∏ i, ENNReal.ofReal (b i - a i) := by
  rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
abbrev EuclideanBoxMeasure := @p229_l16

-- Pick one representative in each coset of a rational line.  Steinhaus
-- applies to a measurable core, so completion does not remove the obstruction.
theorem p229_l18 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (m : Measure E) [Measure.IsAddHaarMeasure m] :
    ∃ S : Set E, ¬ NullMeasurableSet S m := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  let C (x : E) := range fun q : ℚ => x + (q : ℝ) • a
  let pick (s : {s : Set E // s.Nonempty}) := s.property.choose
  let r (x : E) := pick ⟨C x, range_nonempty _⟩
  have hr (x) : r x ∈ C x := (show (C x).Nonempty from range_nonempty _).choose_spec
  have same {x y : E} (q : ℚ) (h : y = x + (q : ℝ) • a) : r y = r x := by
    subst y
    apply congrArg pick
    apply Subtype.ext
    change C (x + (q : ℝ) • a) = C x
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨q + p, by simp [add_smul, add_assoc]⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p - q, by simp only [Rat.cast_sub, sub_smul]; abel⟩
  have fixed {x} (hx : x ∈ range r) : r x = x := by
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨q,h⟩ := hr y
    exact same q h.symm
  refine ⟨range r, fun hm => ?_⟩
  have pos : 0 < m (range r) := by
    by_contra! hn
    let T (q : ℚ) := (fun x : E => x + (q : ℝ) • a) ⁻¹' range r
    have ov : (⋃ q, T q) = univ := by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨q,h⟩ := hr x
      exact mem_iUnion.mpr ⟨q, show x + (q : ℝ) • a ∈ range r from ⟨x,h.symm⟩⟩
    have hz : m (⋃ q, T q) = 0 := measure_iUnion_null fun q => by
      unfold T
      rw [measure_preimage_add_right]
      exact nonpos_iff_eq_zero.mp hn
    rw [ov] at hz
    exact (isOpen_univ.measure_pos m univ_nonempty).ne' hz
  obtain ⟨S, sub, ms, ae⟩ := hm.exists_measurable_subset_ae_eq
  rw [← measure_congr ae] at pos
  have nh := Measure.sub_mem_nhds_zero_of_addHaar_pos m S ms pos
  have h : Tendsto (fun t : ℝ => t • a) (𝓝 0) (𝓝 0) := by
    have c : Continuous (fun t : ℝ => t • a) := continuous_id.smul continuous_const
    simpa using c.tendsto 0
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (h nh)
  obtain ⟨q,hq,lt⟩ := exists_rat_btwn hδ
  have mem : (q : ℝ) • a ∈ S - S := hb (show (q : ℝ) ∈ ball 0 δ by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq] using lt)
  obtain ⟨x,hx,y,hy,e⟩ := mem
  change x - y = (q : ℝ) • a at e
  have ex := same q (show x = y + (q : ℝ) • a by rw [← e]; abel)
  rw [fixed (sub hx), fixed (sub hy)] at ex
  exact smul_ne_zero hq.ne' ha (by rw [← e, ex, sub_self])
abbrev NonLebesgueMeasurableTransversal := @p229_l18

abbrev p229_l19 := MeasureSpace
abbrev MeasuredSpace := p229_l19

theorem p229_l20 (f : X → ℝ) : Measurable f ↔ ∀ t, MeasurableSet {x | f x ≤ t} :=
  ⟨fun h _ => h measurableSet_Iic, measurable_of_Iic⟩
abbrev MeasurabilityBySublevels := @p229_l20

theorem p230_l77 [Countable X] [MeasurableSingletonClass X] (s : Set X) :
    MeasurableSet s ∧ Measure.count s = s.encard := by
  have h := (Set.to_countable s).measurableSet
  exact ⟨h, Measure.count_apply h⟩
abbrev CountingMass := @p230_l77

theorem p230_l79 [Countable X] [MeasurableSingletonClass X] (f : X → ℂ)
    (hf : Integrable f Measure.count) :
    ∑' i, f i = ∫ i, f i ∂Measure.count := by
  rw [integral_countable hf]
  simp
abbrev CountingIntegralIsSeries := @p230_l79

theorem p230_l80 [MeasurableSingletonClass X] (f : X → ℝ≥0∞) :
    (∫⁻ x, f x ∂Measure.count) = ∑' x, f x := lintegral_count f
abbrev NonnegativeCountIntegral := @p230_l80

theorem p231_l03 [MeasurableSingletonClass X] (f : X → ℂ) :
    Integrable f Measure.count ↔ Summable (fun x => ‖f x‖) := integrable_count_iff
abbrev AbsoluteSummabilityCriterion := @p231_l03

theorem p231_l05 (P : X → Prop) : (∀ᵐ x ∂μ, P x) ↔ μ {x | ¬ P x} = 0 := ae_iff
abbrev AlmostEverywhereCriterion := @p231_l05

theorem p231_l63 : SigmaFinite μ ↔
    ∃ s : ℕ → Set X, (∀ n, μ (s n) < ∞) ∧ ⋃ n, s n = univ := by
  constructor
  · intro h
    exact ⟨spanningSets μ, measure_spanningSets_lt_top μ, iUnion_spanningSets μ⟩
  · rintro ⟨s, h, cover⟩
    exact sigmaFinite_iff.mpr ⟨⟨s, fun _ => mem_univ _, h, cover⟩⟩
abbrev SigmaFiniteByCover := @p231_l63

theorem p231_l64 (n : ℕ) :
    (∀ k : ℕ, volume (ball (0 : V n) k) < ∞) ∧
      (⋃ k : ℕ, ball (0 : V n) k) = univ ∧ SigmaFinite (volume : Measure (V n)) :=
  ⟨fun _ => measure_ball_lt_top, iUnion_ball_nat _, inferInstance⟩
abbrev BallExhaustion := p231_l64

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
