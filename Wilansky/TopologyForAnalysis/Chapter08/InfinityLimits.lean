import Wilansky.TopologyForAnalysis.Chapter08.Hemicompact
import Wilansky.TopologyForAnalysis.Chapter08.CompactTests
import Wilansky.TopologyForAnalysis.Chapter08.SphereExamples

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter OnePoint Chapter02 Chapter03 Chapter05
variable {X : Type*} [TopologicalSpace X]

def problem_8_1_109_finite (f : X → ℝ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsClosed K ∧ IsCompact K ∧ {x | ε < |f x - a|} ⊆ K
abbrev FiniteLimitOffCompactSets := @problem_8_1_109_finite

def problem_8_1_109_infinite (f : X → ℝ) :=
  ∀ m : ℝ, ∃ K : Set X, IsClosed K ∧ IsCompact K ∧ {x | |f x| < m} ⊆ K
abbrev EscapeInAbsoluteValue := @problem_8_1_109_infinite

theorem problem_8_1_109_a (f : X → ℝ) (a : ℝ) :
    ContinuousAt (fun p : OnePoint X => p.elim a f) ∞ ↔ FiniteLimitOffCompactSets f a := by
  rw [continuousAt_infty]
  constructor
  · intro cont ε positive
    obtain ⟨K,closed,small,inside⟩ := cont _ (Metric.ball_mem_nhds a positive)
    refine ⟨K,closed,small,fun x far => ?_⟩
    by_contra missing
    exact (not_lt_of_ge (le_of_lt (show ε < |f x - a| from far)))
      (by simpa [Metric.mem_ball,Real.dist_eq] using
        (show f x ∈ Metric.ball a ε from inside missing))
  · intro limit N near
    obtain ⟨ε,positive,inside⟩ := Metric.mem_nhds_iff.mp near
    obtain ⟨K,closed,small,contains⟩ := limit (ε/2) (half_pos positive)
    refine ⟨K,closed,small,fun x outside => inside ?_⟩
    change dist (f x) a < ε
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (not_lt.mp (fun far => outside (contains far))) (half_lt_self positive)
abbrev ExtendByFiniteLimit := @problem_8_1_109_a

theorem problem_8_1_109_b (f : X → ℝ) :
    ContinuousAt (fun p : OnePoint X => p.elim (∞ : OnePoint ℝ) (fun x => ↑(f x))) ∞ ↔
      EscapeInAbsoluteValue f := by
  rw [continuousAt_infty]
  constructor
  · intro cont m
    have opened := isOpen_compl_image_coe.mpr
      ⟨Metric.isClosed_closedBall,isCompact_closedBall (0 : ℝ) m⟩
    obtain ⟨K,closed,compact,avoids⟩ := cont _ (opened.mem_nhds infty_notMem_image_coe)
    refine ⟨K,closed,compact,fun x small => ?_⟩
    by_contra missing
    apply avoids missing
    refine ⟨f x,?_,rfl⟩
    simpa [Metric.mem_closedBall,Real.dist_eq] using le_of_lt (show |f x| < m from small)
  · intro escapes N near
    obtain ⟨L,⟨_,compact⟩,inside⟩ := hasBasis_nhds_infty.mem_iff.mp near
    obtain ⟨r,bound⟩ := compact.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨K,closed,small,contains⟩ := escapes (r+1)
    refine ⟨K,closed,small,fun x missing => inside (.inl ⟨f x,?_,rfl⟩)⟩
    intro hit
    have estimate : |f x| ≤ r := by simpa [Metric.mem_closedBall,Real.dist_eq] using bound hit
    exact missing (contains (lt_of_le_of_lt estimate (lt_add_one _)))
abbrev ExtendByInfinity := @problem_8_1_109_b

theorem problem_8_1_131 [Infinite X] [DiscreteTopology X] :
    (cofinite : Filter (OnePoint X)) ≤ 𝓝 ∞ := by
  intro N near
  obtain ⟨K,⟨_,compact⟩,inside⟩ := hasBasis_nhds_infty.mem_iff.mp near
  rw [← compl_image_coe] at inside
  exact (compact.finite_of_discrete.image ((↑) : X → OnePoint X)).subset
    (compl_subset_comm.mp inside)
abbrev CofiniteConvergenceToAddedPoint := @problem_8_1_131

private theorem finitePointSequence [FirstCountableTopology X] {S : Set (OnePoint X)}
    (x : X) (adherent : (x : OnePoint X) ∈ closure S) : (x : OnePoint X) ∈ seqClosure S := by
  have close : x ∈ closure (((↑) : X → OnePoint X) ⁻¹' S) := by
    apply mem_closure_iff.mpr
    intro U opened member
    obtain ⟨_,⟨y,hit,rfl⟩,belongs⟩ := mem_closure_iff.mp adherent _
      (isOpen_image_coe.mpr opened) (mem_image_of_mem _ member)
    exact ⟨y,hit,belongs⟩
  obtain ⟨u,visits,converges⟩ := mem_closure_iff_seq_limit.mp close
  exact ⟨fun n => ↑(u n),visits,continuous_coe.continuousAt.tendsto.comp converges⟩

private theorem escapesCompact {u : ℕ → X} [FirstCountableTopology X]
    (escape : ¬ ∃ x : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x)) :
    Tendsto (fun n => (u n : OnePoint X)) atTop (𝓝 ∞) := by
  apply tendsto_coe_infty.comp
  apply hasBasis_coclosedCompact.tendsto_right_iff.mpr
  intro K good
  by_contra failure
  obtain ⟨x,_,φ,mono,limit⟩ := good.2.isSeqCompact.subseq_of_frequently_in
    (show ∃ᶠ n in atTop, u n ∈ K from failure)
  exact escape ⟨x,φ,mono,limit⟩

theorem problem_8_1_209 {M : Type*} [MetricSpace M] : FrechetUrysohnSpace (OnePoint M) := by
  constructor
  intro S point adherent
  induction point using OnePoint.rec with
  | coe x => exact finitePointSequence x adherent
  | infty =>
    by_cases member : ∞ ∈ S
    · exact ⟨fun _ => ∞,fun _ => member,tendsto_const_nhds⟩
    let trace := ((↑) : M → OnePoint M) ⁻¹' S
    have notSmall : ¬ IsCompact (closure trace) := by
      intro compact
      have closed := isClosed_image_coe.mpr ⟨isClosed_closure,compact⟩
      apply infty_notMem_image_coe (closed.closure_subset (closure_mono _ adherent))
      intro y inside
      obtain ⟨x,rfl⟩ := ne_infty_iff_exists.mp (show y ≠ ∞ from fun eq => member (eq ▸ inside))
      exact mem_image_of_mem _ (subset_closure inside)
    rw [isCompact_iff_isSeqCompact] at notSmall
    unfold IsSeqCompact at notSmall
    push Not at notSmall
    obtain ⟨u,inClosure,noLimit⟩ := notSmall
    choose v visits close using fun n => Metric.mem_closure_iff.mp (inClosure n)
      (reciprocal n) (reciprocalPositive n)
    refine ⟨fun n => ↑(v n),visits,escapesCompact ?_⟩
    rintro ⟨x,φ,mono,limit⟩
    have follows : Tendsto (u ∘ φ) atTop (𝓝 x) := by
      apply Metric.tendsto_nhds.mpr
      intro ε positive
      filter_upwards [Metric.tendsto_nhds.mp limit _ (half_pos positive),
        (reciprocalLimit.comp mono.tendsto_atTop).eventually
          (gt_mem_nhds (half_pos positive))] with n first second
      change dist (v (φ n)) x < ε/2 at first
      change reciprocal (φ n) < ε/2 at second
      exact (dist_triangle _ (v (φ n)) _).trans_lt (by
        dsimp [Function.comp]; linarith [close (φ n)])
    exact noLimit x (isClosed_closure.mem_of_tendsto follows
      (Eventually.of_forall fun n => inClosure (φ n))) φ mono follows
abbrev MetricExtensionsHaveSequentialClosure := @problem_8_1_209

theorem problem_8_1_206 :
    FrechetUrysohnSpace (OnePoint RationalCopy) ∧
    ¬ SequentialSpace (OnePoint RationalCopy × OnePoint RationalCopy) ∧
    ¬ FrechetUrysohnSpace (OnePoint RationalCopy × OnePoint RationalCopy) := by
  have failure : ¬ SequentialSpace (OnePoint RationalCopy × OnePoint RationalCopy) :=
    fun _ => problem_8_1_206_hint.2 problem_8_1_206_hint.1.isClosed
  exact ⟨problem_8_1_209,failure,fun _ => failure inferInstance⟩
abbrev SequentialClosureLostInSquare := problem_8_1_206

theorem problem_8_1_132 [Uncountable X] [DiscreteTopology X] :
    FrechetUrysohnSpace (OnePoint X) ∧ ¬ FirstCountableAt (∞ : OnePoint X) := by
  refine ⟨?_,fun first => example_8_1_4_discrete
    (problem_8_1_112_a (problem_8_1_113_a.mpr first))⟩
  constructor
  intro S point adherent
  induction point using OnePoint.rec with
  | coe x => exact finitePointSequence x adherent
  | infty =>
    by_cases member : ∞ ∈ S
    · exact ⟨fun _ => ∞,fun _ => member,tendsto_const_nhds⟩
    have large : S.Infinite := fun finite => member (finite.isClosed.closure_subset adherent)
    let sequence := large.natEmbedding
    refine ⟨fun n => (sequence n).val,fun n => (sequence n).property,?_⟩
    apply Tendsto.mono_right _ problem_8_1_131
    exact (Subtype.val_injective.comp sequence.injective).tendsto_cofinite.mono_left
      (by rw [Nat.cofinite_eq_atTop])
abbrev DiscreteExtensionSequentialButNotFirstCountable := @problem_8_1_132

end Wilansky.TopologyForAnalysis.Chapter08
