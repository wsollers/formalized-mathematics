import Trench.IntroductionToRealAnalysis.Chapter08.Comparison
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Sequences

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Filter Set Metric Topology
open scoped Classical
variable {I : Type*} {A : I → Type*} [∀ i, MetricSpace (A i)]

abbrev Family (A : I → Type*) := ∀ i, A i
def sumDist [Fintype I] (x y : Family A) := ∑ i, dist (x i) (y i)

theorem exercise_8_1_16_a [Fintype I] [∀ i, Nonempty (A i)] :
    MetricLaws (sumDist (A := A)) := by
  refine ⟨inferInstance,fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg,?_,?_,?_⟩
  · intro x y
    simp [sumDist,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => dist_nonneg (x := x i) (y := y i)),
      funext_iff]
  · intro x y
    exact Finset.sum_congr rfl fun _ _ => dist_comm _ _
  intro x y z
  unfold sumDist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => dist_triangle _ _ _
abbrev SumProductMetric := @exercise_8_1_16_a

lemma sumZero [Fintype I] {J : Type*} {l : Filter J} (x y : J → Family A) :
    Tendsto (fun n => sumDist (x n) (y n)) l (𝓝 0) ↔
      ∀ i, Tendsto (fun n => dist (x n i) (y n i)) l (𝓝 0) := by
  constructor
  · intro h i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => dist_nonneg) (fun n => Finset.single_le_sum
        (f := fun j => dist (x n j) (y n j)) (fun _ _ => dist_nonneg) (Finset.mem_univ i))
  intro h
  simpa [sumDist] using tendsto_finsetSum Finset.univ (fun i _ => h i)

theorem exercise_8_1_16_b [Fintype I] (u : ℕ → Family A) (x : Family A) :
    Goes sumDist u x ↔ ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (x i)) := by
  exact (sumZero u (fun _ => x)).trans (forall_congr' fun _ => tendsto_iff_dist_tendsto_zero.symm)
abbrev SumDistanceCoordinateLimits := @exercise_8_1_16_b
theorem exercise_8_1_16_c [Fintype I] (u : ℕ → Family A) :
    CauchyFor sumDist u ↔ ∀ i, CauchySeq (fun n => u n i) := by
  simp only [cauchySeq_iff_tendsto_dist_atTop_0]
  exact sumZero (fun n : ℕ × ℕ => u n.1) (fun n => u n.2)
abbrev SumDistanceCoordinateCauchy := @exercise_8_1_16_c

lemma productComplete [∀ i, Nonempty (A i)] {D : Family A → Family A → ℝ}
    (L : ∀ u x, Goes D u x ↔ ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (x i)))
    (C : ∀ u, CauchyFor D u ↔ ∀ i, CauchySeq (fun n => u n i)) :
    CompleteFor D ↔ ∀ i, CompleteSpace (A i) := by
  constructor
  · intro h i
    apply Metric.complete_of_cauchySeq_tendsto
    intro u hu
    let b : Family A := fun _ => Classical.arbitrary _
    let v (n : ℕ) := Function.update b i (u n)
    have c : CauchyFor D v := by
      apply (C _).mpr
      intro j
      by_cases e : j = i
      · subst j; simpa [v] using hu
      simp only [v,Function.update_of_ne e]
      exact cauchySeq_const _
    obtain ⟨x,hx⟩ := h v c
    exact ⟨x i,by simpa [v] using (L _ _).mp hx i⟩
  intro h u hu
  choose x hx using fun i => (definition_8_1_18.mp (h i)) _ ((C _).mp hu i)
  exact ⟨x,(L _ _).mpr hx⟩

theorem exercise_8_1_16_d [Fintype I] [∀ i, Nonempty (A i)] :
    CompleteFor (sumDist (A := A)) ↔ ∀ i, CompleteSpace (A i) :=
  productComplete exercise_8_1_16_b exercise_8_1_16_c
abbrev FiniteProductCompleteness := @exercise_8_1_16_d

variable {w : I → ℝ}
def term (w : I → ℝ) (x y : Family A) (i : I) := w i * squash (dist (x i) (y i))
def weighted (w : I → ℝ) (x y : Family A) := ∑' i, term w x y i
lemma termBounds (hw : ∀ i, 0 < w i) (x y : Family A) (i : I) :
    0 ≤ term w x y i ∧ term w x y i ≤ w i := by
  have k := squash_bounds (dist_nonneg : 0 ≤ dist (x i) (y i))
  exact ⟨mul_nonneg (hw i).le k.1,mul_le_of_le_one_right (hw i).le k.2⟩

lemma terms (hw : ∀ i, 0 < w i) (s : Summable w) (x y : Family A) :
    Summable (term w x y) :=
  .of_nonneg_of_le (fun i => (termBounds hw x y i).1) (fun i => (termBounds hw x y i).2) s

lemma term_le (hw : ∀ i, 0 < w i) (s : Summable w) (x y : Family A) (i : I) :
    term w x y i ≤ weighted w x y := (terms hw s x y).le_tsum i (fun j _ => (termBounds hw x y j).1)

theorem exercise_8_1_17_a [∀ i, Nonempty (A i)] (hw : ∀ i, 0 < w i) (s : Summable w) :
    MetricLaws (weighted (A := A) w) := by
  refine ⟨inferInstance,fun x y => tsum_nonneg fun i => (termBounds hw x y i).1,?_,?_,?_⟩
  · intro x y
    constructor
    · intro e
      funext i
      have h := le_antisymm ((term_le hw s x y i).trans_eq e) (termBounds hw x y i).1
      exact (exercise_8_1_3_a.2.2.1 _ _).1 ((mul_eq_zero.mp h).resolve_left (hw i).ne')
    rintro rfl
    simp [weighted,term,squash]
  · intro x y
    exact tsum_congr fun i => by unfold term; rw [dist_comm]
  intro x y z
  unfold weighted
  rw [← (terms hw s x y).tsum_add (terms hw s y z)]
  refine (terms hw s x z).tsum_le_tsum (fun i => ?_) ((terms hw s x y).add (terms hw s y z))
  unfold term
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (exercise_8_1_3_a.2.2.2.2 _ _ _) (hw i).le
abbrev SummableWeightedProductMetric := @exercise_8_1_17_a

lemma weightedZero (hw : ∀ i, 0 < w i) (s : Summable w) {J : Type*} {l : Filter J}
    (x y : J → Family A) :
    Tendsto (fun n => weighted w (x n) (y n)) l (𝓝 0) ↔
      ∀ i, Tendsto (fun n => dist (x n i) (y n i)) l (𝓝 0) := by
  constructor
  · intro h i
    apply Metric.tendsto_nhds.mpr
    intro ε e
    have k : 0 < w i * squash ε := mul_pos (hw i) (div_pos e (by positivity))
    filter_upwards [h.eventually (gt_mem_nhds k)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    apply (squash_mono dist_nonneg e.le).mp
    exact lt_of_mul_lt_mul_left ((term_le hw s (x n) (y n) i).trans_lt hn) (hw i).le
  intro h
  have k (i : I) : Tendsto (fun n => term w (x n) (y n) i) l (𝓝 0) := by
    have q := (h i).div ((tendsto_const_nhds (x := (1:ℝ))).add (h i)) (by norm_num)
    simpa [term,squash] using q.const_mul (w i)
  have a := tendsto_tsum_of_dominated_convergence (f := fun n => term w (x n) (y n))
    (g := fun _ => (0:ℝ)) s k (Eventually.of_forall fun n i => by
      rw [Real.norm_eq_abs,abs_of_nonneg (termBounds hw _ _ i).1]
      exact (termBounds hw _ _ i).2)
  simpa [weighted] using a

theorem exercise_8_1_17_b (hw : ∀ i, 0 < w i) (s : Summable w) (u : ℕ → Family A) (x : Family A) :
    Goes (weighted w) u x ↔ ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (x i)) := by
  exact (weightedZero hw s u (fun _ => x)).trans (forall_congr' fun _ => tendsto_iff_dist_tendsto_zero.symm)
abbrev WeightedCoordinateLimits := @exercise_8_1_17_b
theorem exercise_8_1_17_c (hw : ∀ i, 0 < w i) (s : Summable w) (u : ℕ → Family A) :
    CauchyFor (weighted w) u ↔ ∀ i, CauchySeq (fun n => u n i) := by
  simp only [cauchySeq_iff_tendsto_dist_atTop_0]
  exact weightedZero hw s (fun n : ℕ × ℕ => u n.1) (fun n => u n.2)
abbrev WeightedCoordinateCauchy := @exercise_8_1_17_c
theorem exercise_8_1_17_d [∀ i, Nonempty (A i)] (hw : ∀ i, 0 < w i) (s : Summable w) :
    CompleteFor (weighted (A := A) w) ↔ ∀ i, CompleteSpace (A i) :=
  productComplete (exercise_8_1_17_b hw s) (exercise_8_1_17_c hw s)
abbrev WeightedProductCompleteness := @exercise_8_1_17_d

def CompactFor {Y : Type*} (D : Y → Y → ℝ) (K : Set Y) :=
  ∀ u : ℕ → Y, (∀ n, u n ∈ K) → ∃ x ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Goes D (u ∘ φ) x

lemma compactProduct [Countable I] {D : Family A → Family A → ℝ}
    (L : ∀ u x, Goes D u x ↔ ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (x i)))
    (K : ∀ i, Set (A i)) (ne : ∀ i, (K i).Nonempty) :
    CompactFor D (univ.pi K) ↔ ∀ i, IsCompact (K i) := by
  have h : CompactFor D (univ.pi K) ↔ IsCompact (univ.pi K) := by
    rw [isCompact_iff_isSeqCompact]
    simp only [CompactFor,IsSeqCompact,L,tendsto_pi_nhds,Function.comp_apply]
  rw [h]
  refine ⟨fun c i => ?_, isCompact_univ_pi⟩
  choose b hb using ne
  have e : (fun x : Family A => x i) '' univ.pi K = K i := by
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩; exact hx i (mem_univ _)
    intro ha
    refine ⟨Function.update b i a,fun j _ => ?_,Function.update_self _ _ _⟩
    by_cases p : j = i
    · subst j; simpa using ha
    simpa [Function.update_of_ne p] using hb j
  rw [← e]
  exact c.image (continuous_apply i)

theorem exercise_8_2_10 [Fintype I] (K : ∀ i, Set (A i)) (ne : ∀ i, (K i).Nonempty) :
    CompactFor sumDist (univ.pi K) ↔ ∀ i, IsCompact (K i) :=
  compactProduct exercise_8_1_16_b K ne
abbrev CompactFiniteProductCriterion := @exercise_8_2_10
theorem exercise_8_2_11 [Countable I] (hw : ∀ i, 0 < w i) (s : Summable w)
    (K : ∀ i, Set (A i)) (ne : ∀ i, (K i).Nonempty) (c : CompactFor (weighted w) (univ.pi K)) :
    ∀ i, IsCompact (K i) := (compactProduct (exercise_8_1_17_b hw s) K ne).mp c
abbrev CompactWeightedFactors := @exercise_8_2_11
end Trench.IntroductionToRealAnalysis.Chapter08
