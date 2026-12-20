import Hunter.AnIntroductionToRealAnalysis.Chapter05.Preservation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter05

open Filter Topology Set Chapter01 Chapter02

def p069_l33 (F : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) := ∑ k ∈ Finset.range n, F k x

abbrev Prefix := p069_l33

abbrev pointSum (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (A : Set ℝ) := PointwiseOn (Prefix F) f A
abbrev uniformSum (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (A : Set ℝ) :=
  TendstoUniformlyOn (Prefix F) f atTop A

theorem definition_5_19 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (A : Set ℝ) :
    (pointSum F f A ↔ PointwiseOn (fun i => Prefix F (i + 1)) f A) ∧
    (uniformSum F f A ↔ TendstoUniformlyOn (fun i => Prefix F (i + 1)) f atTop A) := by
  constructor
  · exact forall_congr' fun x => forall_congr' fun _ => (tendsto_add_atTop_iff_nat 1).symm
  · unfold uniformSum
    rw [uniform_errors, uniform_errors]
    constructor
    · intro h ε he
      exact (tendsto_add_atTop_nat 1).eventually (h ε he)
    · intro h ε he
      obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε he)
      apply eventually_atTop.mpr
      refine ⟨N + 1, fun n hn => ?_⟩
      cases n with
      | zero => omega
      | succ i => exact hN i (by omega)

abbrev OrderedSeriesLimits := definition_5_19

def geometric (k : ℕ) (x : ℝ) := x ^ k
def resolvent (x : ℝ) := 1 / (1 - x)

theorem p069_l54_counterexample :
    Prefix geometric 1 1 ≠ (1 - (1 : ℝ) ^ 1) / (1 - 1) := by
  norm_num [Prefix, p069_l33, geometric]

abbrev GeometricFormulaAtPole := p069_l54_counterexample

theorem p069_l54_corrected (n : ℕ) (x : ℝ) :
    Prefix geometric (n + 1) x =
      if x = 1 then (n : ℝ) + 1 else (1 - x ^ (n + 1)) / (1 - x) := by
  by_cases hx : x = 1
  · simp [Prefix, p069_l33, geometric, hx]
  · rw [if_neg hx]
    unfold Prefix p069_l33 geometric
    rw [geom_sum_eq hx, ← neg_div_neg_eq, neg_sub, neg_sub]

abbrev GeometricAllArguments := p069_l54_corrected

theorem p069_l62 (x : ℝ) :
    (∃ y, Tendsto (fun n => Prefix geometric n x) atTop (𝓝 y)) ↔ |x| < 1 := by
  constructor
  · rintro ⟨y, h⟩
    have ht := (h.comp (tendsto_add_atTop_nat 1)).sub h
    apply tendsto_pow_atTop_nhds_zero_iff.mp
    simpa only [Function.comp_apply, Prefix, p069_l33, Finset.sum_range_succ, add_sub_cancel_left,
      geometric, sub_self] using ht
  · intro hx
    exact ⟨_, (hasSum_geometric_of_abs_lt_one hx).tendsto_sum_nat⟩

abbrev ExactGeometricDomain := p069_l62

theorem p070_l03 :
    (∀ n, BoundedOnDomain (Prefix geometric n) (Ioo (-1) 1)) ∧
    ¬ BoundedOnDomain resolvent (Ioo (-1) 1) := by
  constructor
  · intro n
    refine ⟨n, Nat.cast_nonneg n, fun x hx => ?_⟩
    unfold Prefix p069_l33 geometric
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_lt.mpr hx).le
      _ = _ := by simp
  · rintro ⟨K, hK, h⟩
    apply example_5_2.2.2
    refine ⟨K, hK, fun x hx => ?_⟩
    have h' := h (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa [resolvent] using h'

abbrev GeometricBoundsContrast := p070_l03

theorem p070_l06 {ρ x : ℝ} (hr : ρ < 1) (hx : |x| ≤ ρ) (n : ℕ) :
    |Prefix geometric (n + 1) x - resolvent x| = |x| ^ (n + 1) / (1 - x) ∧
    |x| ^ (n + 1) / (1 - x) ≤ ρ ^ (n + 1) / (1 - ρ) := by
  have h := (le_abs_self x).trans hx
  have hp := sub_pos.mpr (h.trans_lt hr)
  rw [p069_l54_corrected, if_neg (h.trans_lt hr).ne, resolvent, ← sub_div,
    sub_right_comm, sub_self, zero_sub, abs_div, abs_neg, abs_pow, abs_of_pos hp]
  exact ⟨rfl, div_le_div₀ (pow_nonneg ((abs_nonneg _).trans hx) _)
    (pow_le_pow_left₀ (abs_nonneg _) hx _) (sub_pos.mpr hr) (sub_le_sub_left h _)⟩

abbrev GeometricUniformRemainder := @p070_l06

theorem p070_l21 {ρ : ℝ} (hr : ρ ∈ Ico 0 1) :
    Tendsto (fun i : ℕ => ρ ^ (i + 1) / (1 - ρ)) atTop (𝓝 0) ∧
    uniformSum geometric resolvent (Icc (-ρ) ρ) := by
  have ht : Tendsto (fun i : ℕ => ρ ^ (i + 1) / (1 - ρ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2).comp
      (tendsto_add_atTop_nat 1)).div_const (1 - ρ)
  refine ⟨ht, (definition_5_19 _ _ _).2.mpr (uniform_errors.mpr ?_)⟩
  intro ε he
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn x hx
  obtain ⟨e, h⟩ := p070_l06 hr.2 (abs_le.mpr hx) n
  exact e.le.trans_lt (h.trans_lt hn)

abbrev UniformGeometricOnClosedRadii := @p070_l21

theorem example_5_20 :
    pointSum geometric resolvent (Ioo (-1) 1) ∧
    (∀ x : ℝ, 1 ≤ |x| → ¬ ∃ y, Tendsto (fun n => Prefix geometric n x) atTop (𝓝 y)) ∧
    (¬ ∃ f, uniformSum geometric f (Ioo (-1) 1)) ∧
    ∀ ρ ∈ Ico (0 : ℝ) 1, uniformSum geometric resolvent (Icc (-ρ) ρ) := by
  have hp : pointSum geometric resolvent (Ioo (-1) 1) := by
    intro x hx
    rw [resolvent, one_div]
    exact (hasSum_geometric_of_abs_lt_one (abs_lt.mpr hx)).tendsto_sum_nat
  exact ⟨hp, fun x hx h => hx.not_gt ((p069_l62 x).mp h),
    p065_l34 p070_l03.1 hp p070_l03.2, fun _ hr => (p070_l21 hr).2⟩

abbrev GeometricConvergenceProfile := example_5_20

theorem p070_l82 (F : ℕ → ℝ → ℝ) (x : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    Prefix F n x - Prefix F m x = ∑ k ∈ Finset.Ico m n, F k x :=
  (Finset.sum_Ico_eq_sub (fun k => F k x) hmn).symm

abbrev ConsecutiveBlock := @p070_l82

theorem theorem_5_21 (F : ℕ → ℝ → ℝ) (A : Set ℝ) :
    (∃ f, uniformSum F f A) ↔ ∀ ε > (0 : ℝ), ∃ N : ℕ, 0 < N ∧
      ∀ m n, N < m → m < n → ∀ x ∈ A, |∑ k ∈ Finset.Ico m n, F k x| < ε := by
  unfold uniformSum
  rw [theorem_5_13, Metric.uniformCauchySeqOn_iff]
  simp only [Real.dist_eq]
  constructor
  · intro h ε he
    obtain ⟨N, hN⟩ := h ε he
    refine ⟨N + 1, Nat.succ_pos _, fun m n hm hn x hx => ?_⟩
    rw [← p070_l82 F x hn.le]
    exact hN n (by omega) m (by omega) x hx
  · intro h ε he
    obtain ⟨N, _, hN⟩ := h ε he
    refine ⟨N + 1, fun m hm n hn x hx => ?_⟩
    rcases lt_trichotomy m n with h | rfl | h
    · rw [abs_sub_comm, p070_l82 F x h.le]
      exact hN m n hm h x hx
    · simpa using he
    · rw [p070_l82 F x h.le]
      exact hN n m hn h x hx

abbrev OrderedUniformTailCriterion := theorem_5_21

def scalarPrefixes (M : ℕ → ℝ) (n : ℕ) := ∑ k ∈ Finset.range n, M k

variable {F : ℕ → ℝ → ℝ} {M : ℕ → ℝ} {A : Set ℝ}

theorem p071_l30 (hb : ∀ k, ∀ x ∈ A, |F k x| ≤ M k) {m n : ℕ} (hmn : m ≤ n)
    {x : ℝ} (hx : x ∈ A) :
    |∑ k ∈ Finset.Ico m n, F k x| ≤ ∑ k ∈ Finset.Ico m n, |F k x| ∧
    ∑ k ∈ Finset.Ico m n, |F k x| ≤ scalarPrefixes M n - scalarPrefixes M m := by
  refine ⟨Finset.abs_sum_le_sum_abs _ _, ?_⟩
  unfold scalarPrefixes
  rw [← Finset.sum_Ico_eq_sub M hmn]
  exact Finset.sum_le_sum fun k _ => hb k x hx

abbrev MajorizeFiniteBlocks := @p071_l30

theorem p071_l21 (hb : ∀ k, ∀ x ∈ A, |F k x| ≤ M k) (hc : CauchySeq (scalarPrefixes M)) :
    UniformCauchySeqOn (Prefix F) atTop A := by
  rw [← theorem_5_13]
  apply (theorem_5_21 F A).mpr
  intro ε he
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ε he
  refine ⟨N + 1, Nat.succ_pos _, fun m n hm hn x hx => ?_⟩
  have h := hN n (by omega) m (by omega)
  rw [Real.dist_eq] at h
  obtain ⟨h₁, h₂⟩ := p071_l30 hb hn.le hx
  exact (h₁.trans h₂).trans_lt ((le_abs_self _).trans_lt h)

abbrev CauchyMajorantTransfer := @p071_l21

theorem theorem_5_22 (_hM : ∀ n, 0 ≤ M n) (hb : ∀ n, ∀ x ∈ A, |F n x| ≤ M n)
    (hs : ∃ s, Tendsto (scalarPrefixes M) atTop (𝓝 s)) :
    ∃ f, uniformSum F f A := by
  obtain ⟨s, h⟩ := hs
  exact (theorem_5_13 _ _).mpr (p071_l21 hb h.cauchySeq)

abbrev WeierstrassMajorantTest := @theorem_5_22

theorem example_5_23_counterexample :
    Tendsto (scalarPrefixes (fun n => (0 : ℝ) ^ n)) atTop (𝓝 1) ∧
    ¬ ∃ s < (1 : ℝ), Tendsto (scalarPrefixes (fun n => (0 : ℝ) ^ n)) atTop (𝓝 s) := by
  have h : Tendsto (scalarPrefixes (fun n => (0 : ℝ) ^ n)) atTop (𝓝 1) := by
    unfold scalarPrefixes
    simpa using (hasSum_geometric_of_lt_one le_rfl zero_lt_one).tendsto_sum_nat
  exact ⟨h, fun ⟨_, hs, ht⟩ => hs.ne (tendsto_nhds_unique ht h)⟩

abbrev ZeroRadiusMajorant := example_5_23_counterexample

theorem example_5_23_corrected {ρ : ℝ} (hr : ρ ∈ Ico 0 1) :
    (∀ n, ∀ x ∈ Icc (-ρ) ρ, |geometric n x| ≤ ρ ^ n) ∧
    Tendsto (scalarPrefixes (fun n => ρ ^ n)) atTop (𝓝 (1 / (1 - ρ))) ∧
    1 ≤ 1 / (1 - ρ) ∧ ∃ f, uniformSum geometric f (Icc (-ρ) ρ) := by
  have hb : ∀ n, ∀ x ∈ Icc (-ρ) ρ, |geometric n x| ≤ ρ ^ n := by
    intro n x hx
    rw [geometric, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) _
  have h := (hasSum_geometric_of_lt_one hr.1 hr.2).tendsto_sum_nat
  exact ⟨hb, by rw [one_div]; exact h, (le_div_iff₀ (sub_pos.mpr hr.2)).mpr (by linarith [hr.1]),
    theorem_5_22 (fun n => pow_nonneg hr.1 n) hb ⟨_, h⟩⟩

abbrev GeometricMajorantTest := @example_5_23_corrected

end Hunter.AnIntroductionToRealAnalysis.Chapter05
