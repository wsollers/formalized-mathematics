import Wilansky.TopologyForAnalysis.Chapter03.Fan
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Interval.Finset.Nat

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Filter Set Topology MeasureTheory
open scoped Classical

def counted (U : Set ℕ) (n : ℕ) := (Finset.Ioc 0 n).filter fun k => k ∈ U

private theorem mem_counted {U : Set ℕ} {n k : ℕ} :
    k ∈ counted U n ↔ k ∈ Finset.Ioc 0 n ∧ k ∈ U := by
  simp only [counted, Finset.mem_filter]

def proportion (U : Set ℕ) (n : ℕ) : ℝ := (counted U n).card / (n : ℝ)
def p049_l53 (U : Set ℕ) := Tendsto (proportion U) atTop (𝓝 1)
abbrev DensityOne := p049_l53

theorem densityComplement (U : Set ℕ) :
    DensityOne U ↔ Tendsto (proportion Uᶜ) atTop (𝓝 0) := by
  have identity : proportion Uᶜ =ᶠ[atTop] fun n => 1 - proportion U n := by
    filter_upwards [eventually_gt_atTop 0] with n positive
    have total : (counted U n).card + (counted Uᶜ n).card = n := by
      simpa only [counted,mem_compl_iff,Nat.card_Ioc,Nat.sub_zero] using
        (Finset.Ioc 0 n).card_filter_add_card_filter_not (fun k => k ∈ U)
    have sum : ((counted U n).card : ℝ) + (counted Uᶜ n).card = n := by exact_mod_cast total
    unfold proportion
    rw [eq_sub_iff_add_eq,← add_div,add_comm,sum,div_self (by positivity)]
  rw [tendsto_congr' identity]
  constructor
  · intro limit
    simpa using (show Tendsto (proportion U) atTop (𝓝 1) from limit).const_sub (1 : ℝ)
  · intro limit
    change Tendsto (fun n => proportion U n) atTop (𝓝 1)
    simpa using limit.const_sub (1 : ℝ)

theorem proportionNonnegative (U : Set ℕ) (n : ℕ) : 0 ≤ proportion U n := by
  unfold proportion; positivity

theorem densityOfFiniteComplement {U : Set ℕ} (small : Uᶜ.Finite) : DensityOne U := by
  apply (densityComplement _).2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat (small.toFinset.card : ℝ)) (proportionNonnegative _)
  intro n
  have included : counted Uᶜ n ⊆ small.toFinset :=
    fun _ h => small.mem_toFinset.mpr (mem_counted.mp h).2
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card included)) (by positivity)

def problem_3_1_108_a : TopologicalSpace ℕ :=
  pointed 0 DensityOne (densityOfFiniteComplement (by simp))
    (by
      intro U V full larger
      apply (densityComplement _).2
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((densityComplement _).1 full) (proportionNonnegative _)
      intro n
      have included : counted Vᶜ n ⊆ counted Uᶜ n := by
        intro k member
        obtain ⟨inside,outside⟩ := mem_counted.mp member
        exact mem_counted.mpr ⟨inside,fun h => outside (larger h)⟩
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card included)) (by positivity))
    (by
      intro U V first second
      apply (densityComplement _).2
      have bound := ((densityComplement _).1 first).add ((densityComplement _).1 second)
      rw [zero_add] at bound
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound (proportionNonnegative _)
      intro n
      have included : counted (U ∩ V)ᶜ n ⊆ counted Uᶜ n ∪ counted Vᶜ n := by
        intro k member
        obtain ⟨inside,outside⟩ := mem_counted.mp member
        by_cases left : k ∈ U
        · exact Finset.mem_union_right _ (mem_counted.mpr ⟨inside,fun h => outside ⟨left,h⟩⟩)
        · exact Finset.mem_union_left _ (mem_counted.mpr ⟨inside,left⟩)
      dsimp only [proportion]
      rw [← add_div,← Nat.cast_add]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
        ((Finset.card_le_card included).trans (Finset.card_union_le _ _))) (by positivity))
abbrev DensityTopology := problem_3_1_108_a

section
local instance : TopologicalSpace ℕ := DensityTopology

theorem problem_3_1_108_b (k : ℕ) : AccPt k (𝓟 {k}ᶜ) ↔ k = 0 := by
  rw [accPt_iff_nhds]
  constructor
  · intro accumulates
    by_contra nonzero
    have opened : IsOpen ({k} : Set ℕ) := fun h => (nonzero (Eq.symm h)).elim
    obtain ⟨_,⟨same,_⟩,different⟩ := accumulates _ (opened.mem_nhds rfl)
    exact different same
  · rintro rfl N near
    obtain ⟨U,inside,opened,member⟩ := mem_nhds_iff.1 near
    by_contra missing
    have empty (n : ℕ) : counted U n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro k h
      obtain ⟨bounds,present⟩ := Finset.mem_filter.1 h
      have distinct := (Finset.mem_Ioc.1 bounds).1.ne'
      exact missing ⟨k,⟨inside present,distinct⟩,distinct⟩
    have zeroProportion : proportion U = fun _ => 0 := by
      funext n; simp [proportion, empty]
    have impossible : (0 : ℝ) = 1 := tendsto_nhds_unique
      (show Tendsto (proportion U) atTop (𝓝 0) by rw [zeroProportion]; exact tendsto_const_nhds)
      (opened member)
    exact zero_ne_one impossible
abbrev UniqueDensityAccumulationPoint := problem_3_1_108_b

theorem sparseRatio {v : ℕ → ℕ} (growth : ∀ k, k*k < v k) :
    Tendsto (proportion (range v)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε positive
  obtain ⟨start,large⟩ := exists_nat_gt ((1/ε)^2 + 2/ε)
  filter_upwards [eventually_ge_atTop start] with n late
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (proportionNonnegative _ _)]
  have big : (1/ε)^2 + 2/ε < (n : ℝ) := large.trans_le (by exact_mod_cast late)
  have npos : 0 < (n : ℝ) := lt_trans (by positivity) big
  unfold proportion
  rw [div_lt_iff₀ npos]
  by_contra! many
  let c := (counted (range v) n).card
  have cpos : 0 < c := by exact_mod_cast (mul_pos positive npos).trans_le many
  have included : counted (range v) n ⊆ (Finset.range (c-1)).image v := by
    intro a member
    obtain ⟨bounds,⟨k,rfl⟩⟩ := Finset.mem_filter.1 member
    have square : (k : ℝ)*k < n := by exact_mod_cast (growth k).trans_le (Finset.mem_Ioc.1 bounds).2
    have estimate : ((k : ℝ)+1) / ε < n := by
      rw [add_div]
      nlinarith [sq_nonneg ((k : ℝ) - 1/ε),show (k : ℝ)/ε = k*(1/ε) by ring,
        show 2/ε = 2*(1/ε) by ring]
    have before : k + 1 < c := by
      rw [div_lt_iff₀ positive,mul_comm (n : ℝ)] at estimate
      exact_mod_cast estimate.trans_le many
    exact Finset.mem_image.2 ⟨k,Finset.mem_range.2 (by omega),rfl⟩
  have less : c ≤ c-1 := (Finset.card_le_card included).trans
    (Finset.card_image_le.trans (Finset.card_range _).le)
  omega

theorem problem_3_1_201_a {u : Sequence ℕ} (positive : ∀ n, 0 < u n) :
    ¬ Tendsto u atTop (𝓝 0) := by
  intro limit
  have escapes (k : ℕ) : ∀ᶠ n in atTop, k*k < u n := by
    let U := (Ioc 0 (k*k))ᶜ
    have opened : IsOpen U := fun _ => densityOfFiniteComplement (by simp [U])
    filter_upwards [limit.eventually (eventually_mem_set.mpr (opened.mem_nhds (by simp [U])))] with n h
    exact lt_of_not_ge fun small => h ⟨positive n,small⟩
  obtain ⟨φ,increasing,growth⟩ := extraction_forall_of_eventually escapes
  have opened : IsOpen (range (u ∘ φ))ᶜ := by
    intro _
    rw [densityComplement,compl_compl]
    exact sparseRatio growth
  have avoids : 0 ∈ (range (u ∘ φ))ᶜ := by
    rintro ⟨k,equal⟩
    exact (positive _).ne' equal
  obtain ⟨k,outside⟩ := ((limit.comp increasing.tendsto_atTop).eventually
    (eventually_mem_set.mpr (opened.mem_nhds avoids))).exists
  exact outside (mem_range_self k)
abbrev NoPositiveDensityNullSequence := @problem_3_1_201_a

theorem problem_3_1_201_b : ¬ FirstCountableAt (0 : ℕ) := by
  intro countable
  have adherent : (0 : ℕ) ∈ closure {0}ᶜ := by
    apply mem_closure_iff_nhds.2
    intro N near
    obtain ⟨y,h,_⟩ := accPt_iff_nhds.1 ((problem_3_1_108_b 0).2 rfl) N near
    exact ⟨y,h⟩
  obtain ⟨u,inside,limit⟩ := (theorem_3_1_1 countable).1 adherent
  exact problem_3_1_201_a (fun n => Nat.pos_of_ne_zero (inside n)) limit
abbrev DensityNotFirstCountable := problem_3_1_201_b
end

theorem problem_3_1_205_a {X : Type*} [MeasurableSpace X] (μ : Measure X) (z : X) :
    ∃ t : TopologicalSpace X, ∀ U, IsOpen[t] U ↔ (z ∈ U → μ Uᶜ = 0) := by
  refine ⟨pointed z (fun U => μ Uᶜ = 0) (by simp) ?_ ?_,fun _ => Iff.rfl⟩
  · intro U V small inside
    exact measure_mono_null (compl_subset_compl.2 inside) small
  · intro U V left right
    rw [compl_inter]
    exact measure_union_null left right
abbrev ConullNeighborhoodTopology := @problem_3_1_205_a

theorem problem_3_1_205_b {X : Type*} [MeasurableSpace X] [TopologicalSpace X] (μ : Measure X)
    (z : X) (opens : ∀ U, IsOpen U ↔ (z ∈ U → μ Uᶜ = 0)) (x : X) :
    AccPt x (𝓟 {x}ᶜ) ↔ x = z ∧ μ {z}ᶜ ≠ 0 := by
  rw [accPt_iff_nhds]
  constructor
  · intro accumulates
    have notOpen : ¬ IsOpen ({x} : Set X) := by
      intro opened
      obtain ⟨_,⟨equal,_⟩,different⟩ := accumulates _ (opened.mem_nhds rfl)
      exact different equal
    have equal : x = z := Classical.byContradiction fun h =>
      notOpen ((opens _).2 fun member => (h (Eq.symm member)).elim)
    subst x
    exact ⟨rfl,fun null => notOpen ((opens _).2 fun _ => null)⟩
  · rintro ⟨rfl,positive⟩ N near
    obtain ⟨U,inside,opened,member⟩ := mem_nhds_iff.1 near
    by_contra missing
    apply positive
    exact measure_mono_null (fun y different present => missing ⟨y,⟨inside present,different⟩,different⟩)
      ((opens U).1 opened member)
abbrev ConullAccumulationCriterion := @problem_3_1_205_b

end Wilansky.TopologyForAnalysis.Chapter03
