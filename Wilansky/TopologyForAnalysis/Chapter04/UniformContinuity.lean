import Wilansky.TopologyForAnalysis.Chapter04.FunctionalSeparation
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology
variable {M N : Type*} [PseudoMetricSpace M] [PseudoMetricSpace N] {f : M → N}

theorem p079_l48 : UniformContinuous f ↔ ∀ ε > 0, ∃ δ > 0,
    ∀ ⦃x y⦄, dist x y < δ → dist (f x) (f y) < ε := Metric.uniformContinuous_iff
abbrev UniformContinuityThreshold := @p079_l48
theorem problem_4_2_111_a (uniform : UniformContinuous f) : Continuous f := uniform.continuous
abbrev UniformImpliesContinuous := @problem_4_2_111_a
theorem problem_4_2_111_b : Continuous (fun x : ℝ => x^2) ∧
    ¬ UniformContinuous (fun x : ℝ => x^2) := by
  refine ⟨continuous_id.pow 2,fun uniform => ?_⟩
  obtain ⟨δ,positive,estimate⟩ := Metric.uniformContinuous_iff.1 uniform 1 one_pos
  let x := 1/δ
  have near : dist (x+δ/2) x < δ := by
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity)]
    linarith
  have small := estimate near
  rw [Real.dist_eq] at small
  have equal : x * δ = 1 := by unfold x; field_simp
  nlinarith [(abs_lt.1 small).2,sq_nonneg δ]
abbrev SquaringNotUniform := problem_4_2_111_b

-- A positive lower bound is vacuous for an empty side. This is the
-- extended-distance convention, not the totalized real infimum of ∅.
def gapZero (A B : Set M) := ∀ ε : ℝ, 0 < ε → ∃ a ∈ A, ∃ b ∈ B, dist a b < ε
theorem problem_4_2_112_a (uniform : UniformContinuous f) {A B : Set M}
    (close : gapZero A B) : gapZero (f '' A) (f '' B) := by
  intro ε positive
  obtain ⟨δ,small,control⟩ := Metric.uniformContinuous_iff.1 uniform ε positive
  obtain ⟨a,first,b,second,near⟩ := close δ small
  exact ⟨f a,mem_image_of_mem _ first,f b,mem_image_of_mem _ second,control near⟩
abbrev UniformMapsPreserveZeroGap := @problem_4_2_112_a

theorem separatedSubpairs (x y : ℕ → N) {ε : ℝ} (positive : 0 < ε)
    (apart : ∀ n, ε ≤ dist (x n) (y n)) :
    ∃ indices : Set ℕ, (∀ k, ∃ n ∈ indices, k ≤ n) ∧
      ∀ m ∈ indices, ∀ n ∈ indices, ε/4 ≤ dist (x m) (y n) := by
  classical
  by_cases clusters : ∃ z : N, ∃ᶠ n in atTop, dist (x n) z < ε/4
  · obtain ⟨z,often⟩ := clusters
    refine ⟨{n | dist (x n) z < ε/4},fun k => (often.and_eventually (eventually_ge_atTop k)).exists,?_⟩
    intro m first n second
    change dist (x m) z < ε/4 at first
    change dist (x n) z < ε/4 at second
    linarith [apart n,dist_triangle (x n) z (x m),dist_comm z (x m),
      dist_triangle (x n) (x m) (y n)]
  by_cases clustersY : ∃ z : N, ∃ᶠ n in atTop, dist (y n) z < ε/4
  · obtain ⟨z,often⟩ := clustersY
    refine ⟨{n | dist (y n) z < ε/4},fun k => (often.and_eventually (eventually_ge_atTop k)).exists,?_⟩
    intro m first n second
    change dist (y m) z < ε/4 at first
    change dist (y n) z < ε/4 at second
    linarith [apart m,dist_triangle (y n) z (y m),dist_comm z (y m),
      dist_triangle (x m) (y n) (y m)]
  have escape (z : N) : ∀ᶠ n in atTop, ε/4 ≤ dist (x n) z :=
    (not_frequently.1 (fun often => clusters ⟨z,often⟩)).mono fun _ => le_of_not_gt
  have escapeY (z : N) : ∀ᶠ n in atTop, ε/4 ≤ dist (y n) z :=
    (not_frequently.1 (fun often => clustersY ⟨z,often⟩)).mono fun _ => le_of_not_gt
  let later := fun m n => m < n ∧ ε/4 ≤ dist (x m) (y n) ∧ ε/4 ≤ dist (x n) (y m)
  have choices (s : Finset ℕ) (_ : ∀ m ∈ s, True) : ∃ n, True ∧ ∀ m ∈ s, later m n := by
    have eventual : ∀ᶠ n in atTop, ∀ m ∈ s, later m n := by
      apply (eventually_all_finset s).2
      intro m _
      filter_upwards [eventually_gt_atTop m,escapeY (x m),escape (y m)] with n after far other
      exact ⟨after,by rwa [dist_comm],other⟩
    obtain ⟨n,works⟩ := eventual.exists
    exact ⟨n,trivial,works⟩
  obtain ⟨subsequence,_,ordered⟩ := exists_seq_of_forall_finset_exists (fun _ => True) later choices
  have strict : StrictMono subsequence := fun m n less => (ordered m n less).1
  refine ⟨range subsequence,fun k => ⟨_,mem_range_self k,strict.id_le k⟩,?_⟩
  rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩
  rcases lt_trichotomy m n with less | rfl | greater
  · exact (ordered m n less).2.1
  · linarith [apart (subsequence m)]
  · exact (ordered n m greater).2.2

theorem problem_4_2_112_b (preserves : ∀ A B : Set M, gapZero A B → gapZero (f '' A) (f '' B)) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  by_contra! fails
  obtain ⟨ε,positive,bad⟩ := fails
  choose x y close apart using fun n : ℕ => bad (1 / (n + 1 : ℝ)) (by positivity)
  obtain ⟨indices,unbounded,far⟩ := separatedSubpairs (f ∘ x) (f ∘ y) positive apart
  have zero : gapZero (x '' indices) (y '' indices) := by
    intro δ small
    obtain ⟨k,threshold⟩ := exists_nat_one_div_lt small
    obtain ⟨n,member,late⟩ := unbounded k
    have large : (k : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right late 1
    exact ⟨x n,mem_image_of_mem _ member,y n,mem_image_of_mem _ member,
      (close n).trans_le ((one_div_le_one_div_of_le (by positivity) large).trans threshold.le)⟩
  obtain ⟨_,⟨_,⟨m,first,rfl⟩,rfl⟩,_,⟨_,⟨n,second,rfl⟩,rfl⟩,near⟩ :=
    preserves _ _ zero (ε/4) (by positivity)
  exact (far m first n second).not_gt near
abbrev ZeroGapPreservationImpliesUniform := @problem_4_2_112_b

def p079_l64 (M : Type*) [PseudoMetricSpace M] :=
  ∀ A B : Set M, IsClosed A → IsClosed B → Disjoint A B → ¬ gapZero A B
abbrev USemimetric := p079_l64
theorem problem_4_2_115 (separated : USemimetric M) (continuous : Continuous f) :
    UniformContinuous f := by
  apply problem_4_2_112_b
  intro A B close
  have meets : ¬ Disjoint (closure A) (closure B) := by
    intro apart
    apply separated _ _ isClosed_closure isClosed_closure apart
    intro ε positive
    obtain ⟨a,first,b,second,near⟩ := close ε positive
    exact ⟨a,subset_closure first,b,subset_closure second,near⟩
  obtain ⟨x,left,right⟩ := not_disjoint_iff.1 meets
  intro ε positive
  obtain ⟨a,first,near⟩ := Metric.mem_closure_iff.1
    (mem_closure_image continuous.continuousAt left) (ε/2) (by positivity)
  obtain ⟨b,second,other⟩ := Metric.mem_closure_iff.1
    (mem_closure_image continuous.continuousAt right) (ε/2) (by positivity)
  exact ⟨a,first,b,second,by linarith [dist_triangle a (f x) b,dist_comm a (f x)]⟩
abbrev USemimetricMakesContinuousMapsUniform := @problem_4_2_115
theorem problem_4_3_203 : (∀ g : C(M,ℝ), UniformContinuous g) ↔ USemimetric M := by
  refine ⟨fun uniform A B left right apart close => ?_,fun separated g =>
    problem_4_2_115 separated g.continuous⟩
  obtain ⟨g,zero,one,_⟩ := theorem_4_2_11 left right apart
  obtain ⟨_,⟨a,first,rfl⟩,_,⟨b,second,rfl⟩,near⟩ :=
    problem_4_2_112_a (uniform g) close 1 one_pos
  rw [zero first,one second,Real.dist_eq] at near
  norm_num at near
abbrev RealUniformityCharacterizesUSemimetrics := @problem_4_3_203

end Wilansky.TopologyForAnalysis.Chapter04
