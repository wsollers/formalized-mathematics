import Wilansky.TopologyForAnalysis.Appendix.WeakEvaluations
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WeakDual

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Chapter12
open scoped BoundedContinuousFunction RealInnerProductSpace

private theorem hilbertReflexive (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : NormReflexive H := by
  intro F
  let R := InnerProductSpace.toDual ℝ H
  let pull : StrongDual ℝ H :=
    { toFun := fun x => F (R x)
      map_add' := fun x y => by rw [map_add,map_add]
      map_smul' := fun c x => by simp [R]
      cont := F.continuous.comp R.continuous }
  refine ⟨R.symm pull,ContinuousLinearMap.ext fun g => ?_⟩
  obtain ⟨y,rfl⟩ := R.surjective g
  change ⟪y,R.symm pull⟫_ℝ = pull y
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

private theorem weakCompactCover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (reflexive : NormReflexive E) : SigmaCompactSpace (WeakSpace ℝ E) := by
  haveI := problem_12_4_102_a (E := StrongDual ℝ E)
  have onto : Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ E) := by
    intro F
    obtain ⟨x,represents⟩ := reflexive F.toStrongDual
    exact ⟨toWeakSpace ℝ E x,WeakDual.toStrongDual.injective represents⟩
  have closed : IsClosedEmbedding (NormedSpace.inclusionInDoubleDualWeak ℝ E) :=
    ⟨NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ E,by rw [onto.range_eq]; exact isClosed_univ⟩
  exact closed.sigmaCompactSpace

abbrev LargeHilbert := lp (fun _ : ℝ => ℝ) 2

private theorem largeHilbertNotSeparable : ¬ SeparableSpace LargeHilbert := by
  classical
  intro separable
  let e := fun i : ℝ => lp.single (E := fun _ : ℝ => ℝ) 2 i 1
  have apart : Pairwise (fun i j => Disjoint (Metric.ball (e i) (1/2)) (Metric.ball (e j) (1/2))) := by
    intro i j ne
    apply disjoint_left.mpr
    intro x left right
    have close : dist (e i) (e j) < 1 := calc
      _ ≤ dist (e i) x + dist x (e j) := dist_triangle _ _ _
      _ < 1/2 + 1/2 := add_lt_add (by rw [dist_comm]; exact Metric.mem_ball.mp left)
        (Metric.mem_ball.mp right)
      _ = 1 := by norm_num
    rw [dist_eq_norm] at close
    have impossible := (lp.norm_apply_le_norm (by norm_num) (e i - e j) i).trans_lt close
    simp [e,Pi.single_eq_of_ne ne] at impossible
  have few : Countable ℝ := Pairwise.countable_of_isOpen_disjoint
    (s := fun i => Metric.ball (e i) (1/2)) apart (fun _ => Metric.isOpen_ball)
    (fun i => ⟨e i,Metric.mem_ball_self (by norm_num)⟩)
  exact not_countable_univ (countable_univ : (univ : Set ℝ).Countable)

-- Note 22 uses the weak topology, not the norm topology of the Hilbert space.
theorem p379_l73 :
    NormReflexive LargeHilbert ∧ CompleteSpace LargeHilbert ∧ ¬ SeparableSpace LargeHilbert ∧
    let W := WeakSpace ℝ LargeHilbert
    LindelofSpace W ∧ SigmaCompactSpace W ∧ T4Space W ∧ IsTopologicalAddGroup W ∧
      ContinuousSMul ℝ W ∧ ¬ SeparableSpace W := by
  have reflexive := hilbertReflexive LargeHilbert
  haveI := weakCompactCover reflexive
  exact ⟨reflexive,inferInstance,largeHilbertNotSeparable,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,p387_l22 largeHilbertNotSeparable⟩
abbrev WeakReflexiveBanachCounterexampleToSeparability := p379_l73

-- A weak-star separator is evaluation at one vector. If it is bounded
-- above on a linear span, each generator vanishes at that vector.
private theorem totalFamilyDense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ → WeakDual ℝ E) (total : ∀ x : E, (∀ n, d n x = 0) → x = 0) :
    SeparableSpace (WeakDual ℝ E) := by
  let S := Submodule.span ℝ (range d)
  haveI : LocallyConvexSpace ℝ (WeakDual ℝ E) :=
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ E)))
  have dense : Dense (S : Set (WeakDual ℝ E)) := by
    intro f
    by_contra outside
    obtain ⟨g,c,bound,strict⟩ :=
      geometric_hahn_banach_closed_point S.convex.closure isClosed_closure outside
    obtain ⟨x,represents⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) g
    have formula (h : WeakDual ℝ E) : g h = h x :=
      congrArg (fun k : StrongDual ℝ (WeakDual ℝ E) => k h) represents.symm
    have zero : x = 0 := by
      apply total
      intro n
      rw [← formula]
      by_contra nonzero
      have hit : d n ∈ S := Submodule.subset_span (mem_range_self n)
      have impossible := bound _ (subset_closure (S.smul_mem (c / g (d n)) hit))
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ nonzero] at impossible
      exact lt_irrefl _ impossible
    have positive := bound 0 (subset_closure S.zero_mem)
    rw [map_zero] at positive
    rw [formula,zero,map_zero] at strict
    exact positive.not_ge strict.le
  exact dense.isSeparable_iff.mp (countable_range d).isSeparable.span

theorem p379_l90 : CompleteSpace (ℕ →ᵇ ℝ) ∧ SeparableSpace (WeakDual ℝ (ℕ →ᵇ ℝ)) ∧
    ¬ SeparableSpace (ℕ →ᵇ ℝ) := by
  refine ⟨inferInstance,?_,fun _ => not_compactSpace_iff.mpr
    (inferInstanceAs (NoncompactSpace ℕ)) (p354_l87 (X := ℕ))⟩
  apply totalFamilyDense (fun n => BoundedContinuousFunction.evalCLM ℝ n)
  intro f vanishes
  ext n
  exact vanishes n
abbrev SeparableWeakStarDualOfNonseparableBanachSpace := p379_l90

end Wilansky.TopologyForAnalysis.Appendix
