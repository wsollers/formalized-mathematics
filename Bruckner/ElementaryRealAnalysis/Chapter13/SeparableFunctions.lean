import Bruckner.ElementaryRealAnalysis.Chapter13.Separable
import Bruckner.ElementaryRealAnalysis.Chapter13.FunctionMetricsIntegral
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! §13.7. Rational polynomial approximation and the area metric.
Both metrics use the same continuous maps. Only the second topology in
Exercise 13.7.7 is the topology of integrated vertical separation. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set TopologicalSpace
open scoped Polynomial

variable {a b : ℝ}

def rationalPolynomialOn (a b : ℝ) (q : ℚ[X]) : C(Icc a b, ℝ) :=
  (q.map (algebraMap ℚ ℝ)).toContinuousMapOn (Icc a b)

theorem p869_l18 : Countable ℚ[X] := by
  apply Set.Countable.of_preimage_singleton (f := fun p : ℚ[X] => p.natDegree)
  intro n
  let S := {p : ℚ[X] | p.natDegree = n}
  let code : S → Fin (n + 1) → ℚ := fun p i => p.val.coeff i
  have hinj : Function.Injective code := by
    intro p q h
    apply Subtype.ext
    apply Polynomial.ext
    intro i
    by_cases hi : i < n + 1
    · exact congrFun h ⟨i, hi⟩
    · have hn : n < i := Nat.lt_of_succ_le (le_of_not_gt hi)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((show p.val.natDegree = n from p.property).trans_lt hn),
        Polynomial.coeff_eq_zero_of_natDegree_lt
        ((show q.val.natDegree = n from q.property).trans_lt hn)]
  exact hinj.countable

abbrev RationalCoefficientPolynomialsAreCountable := p869_l18

/- Adjust the constant coefficients, then use continuity of addition and
multiplication by the coordinate function for the remaining coefficients. -/
theorem p869_l12 (a b : ℝ) (p : ℝ[X]) :
    p.toContinuousMapOn (Icc a b) ∈ closure (range (rationalPolynomialOn a b)) := by
  let P := Polynomial.toContinuousMapOnAlgHom (Icc a b)
  change P p ∈ closure (range (rationalPolynomialOn a b))
  induction p using Polynomial.induction_on with
  | C c =>
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_dist_lt c hε
    refine ⟨_, mem_range_self (f := rationalPolynomialOn a b) (Polynomial.C q),
      (ContinuousMap.dist_lt_iff hε).mpr fun x => ?_⟩
    simpa [P, rationalPolynomialOn] using hq
  | add p q hp hq =>
    rw [map_add]
    refine map_mem_closure₂ (f := (· + ·)) continuous_add hp hq ?_
    rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩
    refine ⟨r + s, ?_⟩
    change P ((r + s).map (algebraMap ℚ ℝ)) =
      P (r.map (algebraMap ℚ ℝ)) + P (s.map (algebraMap ℚ ℝ))
    rw [Polynomial.map_add, map_add]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul]
    refine map_mem_closure (f := (· * P Polynomial.X))
      (continuous_id.mul continuous_const) ih ?_
    rintro _ ⟨r, rfl⟩
    refine ⟨r * Polynomial.X, ?_⟩
    change P ((r * Polynomial.X).map (algebraMap ℚ ℝ)) =
      P (r.map (algebraMap ℚ ℝ)) * P Polynomial.X
    rw [Polynomial.map_mul, Polynomial.map_X, map_mul]

abbrev ApproximateRealPolynomialByRationalCoefficients := p869_l12

theorem p869_l09 (f : C(Icc a b, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (p : ℝ[X]) (q : ℚ[X]), dist f (p.toContinuousMapOn (Icc a b)) < ε ∧
      dist (p.toContinuousMapOn (Icc a b)) (rationalPolynomialOn a b q) < ε ∧
      dist f (rationalPolynomialOn a b q) < 2 * ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap a b f ε hε
  have hfp : dist f (p.toContinuousMapOn (Icc a b)) < ε := by
    rw [dist_comm, dist_eq_norm]
    exact hp
  obtain ⟨q, hq⟩ := Metric.mem_closure_range_iff.mp (p869_l12 a b p) ε hε
  exact ⟨p, q, hfp, hq, (dist_triangle _ _ _).trans_lt
    ((add_lt_add hfp hq).trans_eq (two_mul ε).symm)⟩

abbrev WeierstrassThenPerturbCoefficients := @p869_l09

theorem p869_l15 (hab : a ≤ b) (f g : C(Icc a b, ℝ)) :
    IsGreatest (range fun t => |f t - g t|) (dist f g) :=
  (example_13_10 hab).2 f g

abbrev ContinuousSupremumMetricIsAMaximum := @p869_l15

theorem example_13_51 (a b : ℝ) :
    (range (rationalPolynomialOn a b)).Countable ∧ Dense (range (rationalPolynomialOn a b)) ∧
      SeparableSpace C(Icc a b, ℝ) := by
  haveI := p869_l18
  have hd : DenseRange (rationalPolynomialOn a b) := by
    refine Metric.denseRange_iff.mpr fun f ε hε => ?_
    obtain ⟨_, q, _, _, hq⟩ := p869_l09 f (ε / 2) (half_pos hε)
    exact ⟨q, hq.trans_eq (by ring)⟩
  exact ⟨countable_range _, hd, SeparableSpace.of_denseRange _ hd⟩

abbrev RationalPolynomialsWitnessContinuousMapSeparability := example_13_51

private theorem areaDistanceBound (hab : a < b) (f g : C(Icc a b, ℝ)) :
    ContinuousAreaDistance hab f g ≤ (b - a) * dist f g := by
  have hf : Continuous (IccExtend hab.le f) := continuous_IccExtend_iff.mpr f.continuous
  have hg : Continuous (IccExtend hab.le g) := continuous_IccExtend_iff.mpr g.continuous
  calc
    ContinuousAreaDistance hab f g ≤ ∫ _t in a..b, dist f g := by
      refine intervalIntegral.integral_mono_on hab.le
        ((hf.sub hg).abs.intervalIntegrable _ _) intervalIntegrable_const ?_
      intro t ht
      rw [IccExtend_of_mem hab.le _ ht, IccExtend_of_mem hab.le _ ht]
      exact (p869_l15 hab.le f g).2 (mem_range_self (⟨t, ht⟩ : Icc a b))
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

private theorem denseForDistance {Z : Type*} {d : Z → Z → ℝ}
    (h : MetricLaws d) {D : Set Z} (hd : ∀ x, ∀ ε > 0, ∃ y ∈ D, d x y < ε) :
    @Dense Z (metricOfLaws h).toUniformSpace.toTopologicalSpace D := by
  letI := metricOfLaws h
  exact fun x => Metric.mem_closure_iff.mpr (hd x)

theorem exercise_13_7_7 (hab : a < b) :
    (∀ D : Set C(Icc a b, ℝ), Dense D →
      @Dense _ (metricOfLaws (example_13_14 hab)).toUniformSpace.toTopologicalSpace D) ∧
    @SeparableSpace C(Icc a b, ℝ)
      (metricOfLaws (example_13_14 hab)).toUniformSpace.toTopologicalSpace := by
  have transfer (D : Set C(Icc a b, ℝ)) (hd : Dense D) :
      @Dense _ (metricOfLaws (example_13_14 hab)).toUniformSpace.toTopologicalSpace D := by
    apply denseForDistance
    intro f ε hε
    have hba := sub_pos.mpr hab
    obtain ⟨g, hg, hfg⟩ := hd.exists_dist_lt f (div_pos hε hba)
    exact ⟨g, hg, (areaDistanceBound hab f g).trans_lt
      ((lt_div_iff₀' hba).mp hfg)⟩
  obtain ⟨hc, hd, _⟩ := example_13_51 a b
  constructor
  · exact transfer
  · exact @TopologicalSpace.SeparableSpace.mk _ (metricOfLaws (example_13_14 hab)).toUniformSpace.toTopologicalSpace
      ⟨_, hc, transfer _ hd⟩

abbrev UniformDensityImpliesAreaMetricDensity := @exercise_13_7_7

end Bruckner.ElementaryRealAnalysis.Chapter13
