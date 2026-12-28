import OSearcoid.MetricSpaces.Chapter12.Dimension
import OSearcoid.MetricSpaces.Chapter12.PowerNorms
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12

open Set Filter Chapter01 Chapter07
open scoped ENNReal Topology

abbrev definition_12_11_4 (p : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) p
abbrev RealPowerSequences := definition_12_11_4

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem example_12_11_4_membership (finite : p ≠ ∞) (a : ℕ → ℝ) :
    Memℓp a p ↔ Summable (fun i => |a i| ^ p.toReal) := by
  simpa [Real.norm_eq_abs] using (memℓp_gen_iff (f := a)
    (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' finite))
abbrev FinitePowerMembershipByAbsolutePowerSeries := @example_12_11_4_membership

theorem example_12_11_4_bounded {a : ℕ → ℝ} (member : Memℓp a p) : Memℓp a ∞ :=
  member.of_exponent_ge le_top
abbrev PowerSummabilityImpliesBoundedness := @example_12_11_4_bounded

theorem example_12_11_4_norm (finite : p ≠ ∞) (a : RealPowerSequences p) :
    ‖a‖ = (∑' i, |a i| ^ p.toReal) ^ (1 / p.toReal) := by
  simpa [Real.norm_eq_abs] using lp.norm_eq_tsum_rpow
    (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' finite) a
abbrev SequenceNormByTheSumOfAbsolutePowers := @example_12_11_4_norm

theorem p240_l51 (p : ℝ≥0∞) [Fact (1 ≤ p)] : ¬ FiniteDimensional ℝ (RealPowerSequences p) :=
  fun finite => noRelativeCompactness p ((theorem_12_10_2_ii ℝ).mp finite)
abbrev EveryRealPowerSequenceSpaceIsInfiniteDimensional := p240_l51

theorem p240_l52 (p : ℝ≥0∞) [Fact (1 ≤ p)] : CompleteSpace (RealPowerSequences p) :=
  inferInstance
abbrev RealPowerSequenceSpacesAreComplete := p240_l52

section Duality
variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

private theorem onCoordinate (F : RealPowerSequences q →L[ℝ] ℝ) (i : ℕ) (t : ℝ) :
    F (lp.single (E := fun _ : ℕ => ℝ) q i t) = t * F (unitVector q i) := by
  have scale : lp.single (E := fun _ : ℕ => ℝ) q i t = t • unitVector q i := by
    rw [unitVector, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [scale, map_smul, smul_eq_mul]

-- Test F on finite sections of the signed (p - 1)st powers of its coefficients.
-- The value and the qth power of the test-vector norm are the same sum.
private theorem dualCoefficientBound (conj : p.toReal.HolderConjugate q.toReal)
    (F : RealPowerSequences q →L[ℝ] ℝ) (s : Finset ℕ) :
    ∑ i ∈ s, ‖F (unitVector q i)‖ ^ p.toReal ≤ ‖F‖ ^ p.toReal := by
  let a := fun i => F (unitVector q i)
  let b := fun i => if 0 ≤ a i then |a i| ^ (p.toReal - 1) else -(|a i| ^ (p.toReal - 1))
  let v : RealPowerSequences q := ∑ i ∈ s, lp.single (E := fun _ : ℕ => ℝ) q i (b i)
  let S := ∑ i ∈ s, ‖a i‖ ^ p.toReal
  have value : F v = S := by
    unfold v S
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [onCoordinate, Real.norm_eq_abs]
    change b i * a i = |a i| ^ p.toReal
    have power : |a i| ^ (p.toReal - 1) * |a i| = |a i| ^ p.toReal := by
      rw [← Real.rpow_add_one' (y := p.toReal - 1) (abs_nonneg (a i))
        (by rw [sub_add_cancel]; exact conj.ne_zero), sub_add_cancel]
    unfold b
    split
    next h => simpa only [abs_of_nonneg h] using power
    next h => simpa only [abs_of_neg (lt_of_not_ge h), mul_neg, neg_mul] using power
  have size : ‖v‖ ^ q.toReal = S := by
    unfold v S
    rw [lp.norm_sum_single (E := fun _ : ℕ => ℝ) conj.symm.pos b s]
    apply Finset.sum_congr rfl
    intro i _
    have magnitude : ‖b i‖ = |a i| ^ (p.toReal - 1) := by
      unfold b
      split <;> simp only [Real.norm_eq_abs, abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [magnitude, ← Real.rpow_mul (abs_nonneg _), conj.sub_one_mul_conj, Real.norm_eq_abs]
  change S ≤ ‖F‖ ^ p.toReal
  have nonneg : 0 ≤ S := (Real.rpow_nonneg (norm_nonneg v) _).trans_eq size
  rcases nonneg.eq_or_lt with zero | positive
  · rw [← zero]
    exact Real.rpow_nonneg (norm_nonneg _) _
  apply (Real.rpow_inv_le_iff_of_pos nonneg (norm_nonneg F) conj.pos).mp
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos positive q.toReal⁻¹)
  rw [← Real.rpow_add positive, conj.inv_add_inv_eq_one, Real.rpow_one,
    ← size, Real.rpow_rpow_inv (norm_nonneg _) conj.symm.ne_zero, size, ← value]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (F.le_opNorm v))

-- Supplied proof of the identification cited on printed p. 224.
theorem p240_l53 (lower : 1 < p.toReal) (exponent : q.toReal = p.toReal / (p.toReal - 1)) :
    ∃ e : RealPowerSequences p ≃ₗᵢ[ℝ] (RealPowerSequences q →L[ℝ] ℝ),
      ∀ a x, e a x = ∑' i, a i * x i := by
  have conj := (Real.holderConjugate_iff_eq_conjExponent lower).mpr exponent
  haveI : p.HolderConjugate q := ENNReal.HolderConjugate.of_toReal conj
  let pair : RealPowerSequences p →L[ℝ] RealPowerSequences q →L[ℝ] ℝ :=
    lp.dualPairing p q (fun _ : ℕ => ContinuousLinearMap.mul ℝ ℝ) (K := 1)
      (fun _ => ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  have axis (a : RealPowerSequences p) (i : ℕ) : pair a (unitVector q i) = a i := by
    change ∑' j, a j * unitVector q i j = a i
    rw [tsum_eq_single i]
    · rw [unitVector, lp.single_apply_self, mul_one]
    intro j distinct
    rw [unitVector, lp.single_apply_ne _ _ _ distinct, mul_zero]
  have preserves (a : RealPowerSequences p) : ‖pair a‖ = ‖a‖ := by
    apply le_antisymm
    · have bound : ‖pair‖ ≤ 1 :=
        lp.norm_dualPairing (p := p) (q := q) (fun _ : ℕ => ContinuousLinearMap.mul ℝ ℝ)
          (K := 1) (fun _ => ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
      exact (pair.le_opNorm a).trans (mul_le_of_le_one_left (norm_nonneg _) bound)
    apply lp.norm_le_of_forall_sum_le conj.pos (norm_nonneg _)
    intro s
    simpa only [axis] using dualCoefficientBound conj (pair a) s
  have onto : Function.Surjective pair := by
    intro F
    let a : RealPowerSequences p :=
      ⟨fun i => F (unitVector q i), memℓp_gen' (dualCoefficientBound conj F)⟩
    refine ⟨a, ?_⟩
    apply lp.ext_continuousLinearMap (ENNReal.toReal_pos_iff.mp conj.symm.pos).2.ne
    intro i
    apply ContinuousLinearMap.ext
    intro t
    change pair a (lp.single q i t) = F (lp.single q i t)
    rw [onCoordinate, onCoordinate F, axis] <;> rfl
  let embedding : RealPowerSequences p →ₗᵢ[ℝ] (RealPowerSequences q →L[ℝ] ℝ) :=
    { toLinearMap := pair.toLinearMap, norm_map' := preserves }
  exact ⟨LinearIsometryEquiv.ofSurjective embedding onto, fun _ _ => rfl⟩
abbrev RealPowerSequencesAreTheDualAtTheConjugateExponent := @p240_l53

end Duality

theorem p240_l56 (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsNorm ℂ (fun a : lp (fun _ : ℕ => ℂ) p => ‖a‖) ∧
      CompleteSpace (lp (fun _ : ℕ => ℂ) p) := ⟨standardNorm ℂ _, inferInstance⟩
abbrev ComplexPowerSequencesAreBanachIncludingTheSupremumCase := p240_l56

theorem p306_l60 (finite : p ≠ ∞) (a : RealPowerSequences p) :
    HasSum (fun i => |a i| ^ p.toReal) (‖a‖ ^ p.toReal) := by
  have positive := ENNReal.toReal_pos (zero_lt_one.trans_le
    (show 1 ≤ p from Fact.out)).ne' finite
  rw [lp.norm_rpow_eq_tsum positive]
  simpa [Real.norm_eq_abs] using ((lp.memℓp a).summable positive).hasSum
abbrev ThePowerSeriesSumsToTheCorrespondingPowerOfTheNorm := @p306_l60

theorem p306_l66 (finite : p ≠ ∞) (a b : RealPowerSequences p) (s : Finset ℕ) :
    (∑ i ∈ s, ‖a i + b i‖ ^ p.toReal) ^ (1 / p.toReal) ≤
      (∑ i ∈ s, ‖a i‖ ^ p.toReal) ^ (1 / p.toReal) +
      (∑ i ∈ s, ‖b i‖ ^ p.toReal) ^ (1 / p.toReal) ∧
    (∑ i ∈ s, ‖a i‖ ^ p.toReal) ^ (1 / p.toReal) +
      (∑ i ∈ s, ‖b i‖ ^ p.toReal) ^ (1 / p.toReal) ≤ ‖a‖ + ‖b‖ := by
  have lower : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono finite (show 1 ≤ p from Fact.out)
  have positive := zero_lt_one.trans_le lower
  let index := (Fintype.equivFin s).symm
  have reindex (f : ℕ → ℝ) :
      (∑ i, ‖f (index i).val‖ ^ p.toReal) = ∑ i ∈ s, ‖f i‖ ^ p.toReal := by
    rw [index.sum_comp (fun j : s => ‖f j.val‖ ^ p.toReal)]
    exact Finset.sum_attach s (fun i => ‖f i‖ ^ p.toReal)
  have bound (f : RealPowerSequences p) :
      (∑ i ∈ s, ‖f i‖ ^ p.toReal) ^ (1/p.toReal) ≤ ‖f‖ := by
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (norm_nonneg _) positive]
    exact lp.sum_rpow_le_norm_rpow positive f s
  refine ⟨?_, add_le_add (bound a) (bound b)⟩
  rw [← reindex (fun i => a i + b i), ← reindex a, ← reindex b]
  simp only [Real.norm_eq_abs]
  exact (theorem_12_11_3_finite _ lower).triangle
    (fun i => a (index i).val) (fun i => b (index i).val)
abbrev FiniteMinkowskiControlsEveryTruncatedSumByTheFullNorms := @p306_l66

theorem truncatedBound (finite : p ≠ ∞) (a b : RealPowerSequences p) (s : Finset ℕ) :
    ∑ i ∈ s, ‖a i + b i‖ ^ p.toReal ≤ (‖a‖ + ‖b‖) ^ p.toReal := by
  have positive := ENNReal.toReal_pos (zero_lt_one.trans_le
    (show 1 ≤ p from Fact.out)).ne' finite
  obtain ⟨triangle, controls⟩ := p306_l66 finite a b s
  have estimate := triangle.trans controls
  rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) positive] at estimate
  exact estimate

theorem p306_l70 (finite : p ≠ ∞) (a b : RealPowerSequences p) :
    Summable (fun i => ‖a i + b i‖ ^ p.toReal) ∧ ‖a + b‖ ≤ ‖a‖ + ‖b‖ := by
  have positive := ENNReal.toReal_pos (zero_lt_one.trans_le
    (show 1 ≤ p from Fact.out)).ne' finite
  exact ⟨(memℓp_gen' (f := fun i => a i + b i) (truncatedBound finite a b)).summable positive,
    lp.norm_le_of_forall_sum_le positive (by positivity) (truncatedBound finite a b)⟩
abbrev UniformTruncationBoundsGiveSummabilityAndMinkowskiInTheLimit := @p306_l70

theorem exercise_12_25_linear (finite : p ≠ ∞) :
    ∃ S : Submodule ℝ (ℕ → ℝ), ∀ a, a ∈ S ↔ Memℓp a p := by
  have closed {a b : ℕ → ℝ} (ha : Memℓp a p) (hb : Memℓp b p) : Memℓp (a + b) p :=
    memℓp_gen (p306_l70 finite ⟨a, ha⟩ ⟨b, hb⟩).1
  exact ⟨{ carrier := {a | Memℓp a p}, zero_mem' := zero_memℓp,
           add_mem' := fun ha hb => closed ha hb, smul_mem' := fun c _ ha => ha.const_smul c },
    fun _ => Iff.rfl⟩
abbrev RealPowerSummableSequencesFormALinearSubspace := @exercise_12_25_linear

theorem exercise_12_25_norm (finite : p ≠ ∞) :
    IsNorm ℝ (fun a : RealPowerSequences p => (∑' i, |a i| ^ p.toReal) ^ (1 / p.toReal)) := by
  simp_rw [← example_12_11_4_norm finite]
  exact ⟨norm_nonneg, fun _ => norm_eq_zero, norm_smul, fun a b => (p306_l70 finite a b).2⟩
abbrev TheSeriesFormulaDefinesANormByFiniteMinkowski := @exercise_12_25_norm

theorem exercise_12_23 :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ p : ℝ, 1 ≤ p → ¬ Memℓp a (ENNReal.ofReal p) := by
  let a (i : ℕ) := (Real.log i)⁻¹
  have grows := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨a, grows.inv_tendsto_atTop, ?_⟩
  intro r lower member
  have positive : 0 < r := by linarith
  have sum := member.summable (by rw [ENNReal.toReal_ofReal positive.le]; exact positive)
  rw [ENNReal.toReal_ofReal positive.le] at sum
  apply Real.not_summable_one_div_natCast
  apply sum.of_norm_bounded_eventually_nat
  have slow := (isLittleO_log_rpow_rpow_atTop r (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [grows.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually slow] with i logPositive estimate
  change 0 < Real.log i at logPositive
  have compare : Real.log i ^ r ≤ (i : ℝ) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg logPositive.le r)] using estimate
  simp only [a, Real.norm_eq_abs, one_div, abs_inv, abs_of_pos logPositive,
    Nat.abs_cast, Real.inv_rpow logPositive.le]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos logPositive _) compare |>
    fun result => by simpa only [one_div] using result
abbrev ReciprocalLogarithmsVanishWithoutAnyFinitePowerSummability := exercise_12_23

def harmonicRoot (r : ℝ) (i : ℕ) := ((i : ℝ)⁻¹) ^ (1/r)

theorem harmonicThreshold {s : ℝ} (positive : 0 < s) (r : ℝ) :
    Memℓp (harmonicRoot r) (ENNReal.ofReal s) ↔ 1 < (1/r)*s := by
  rw [memℓp_gen_iff (by rw [ENNReal.toReal_ofReal positive.le]; exact positive),
    ENNReal.toReal_ofReal positive.le, ← Real.summable_one_div_nat_rpow]
  apply summable_congr
  intro i
  rw [harmonicRoot, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.rpow_mul
    (by positivity : 0 ≤ (i : ℝ)⁻¹), Real.inv_rpow (by positivity), one_div ((i : ℝ)^_)]

theorem exercise_12_26_example :
    (∀ p : ℝ, 1 < p → Memℓp (harmonicRoot 1) (ENNReal.ofReal p)) ∧
      ¬ Memℓp (harmonicRoot 1) 1 := by
  constructor
  · intro r lower
    simpa using (harmonicThreshold (zero_lt_one.trans lower) 1).mpr (by simpa using lower)
  simpa using mt (harmonicThreshold (s := 1) zero_lt_one 1).mp (by norm_num)
abbrev HarmonicSequenceBelongsToAllHigherPowersButNotTheFirst := exercise_12_26_example

theorem exercise_12_26_strict {r s : ℝ} (lower : 1 ≤ r) (order : r < s) :
    {a : ℕ → ℝ | Memℓp a (ENNReal.ofReal r)} ⊂ {a | Memℓp a (ENNReal.ofReal s)} := by
  have positive := zero_lt_one.trans_le lower
  refine ⟨fun _ member => Memℓp.of_exponent_ge member (ENNReal.ofReal_le_ofReal order.le),
    fun reverse => ?_⟩
  have witness := (harmonicThreshold (positive.trans order) r).mpr (by
    rw [one_div, inv_mul_eq_div, one_lt_div positive]; exact order)
  have impossible := (harmonicThreshold positive r).mp (reverse witness)
  rw [one_div, inv_mul_cancel₀ positive.ne'] at impossible
  exact lt_irrefl _ impossible
abbrev FractionalRootsOfTheHarmonicSequenceSeparateEveryOrderedPairOfExponents :=
  @exercise_12_26_strict

end OSearcoid.MetricSpaces.Chapter12
