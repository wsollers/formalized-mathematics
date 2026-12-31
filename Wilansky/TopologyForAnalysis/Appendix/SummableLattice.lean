import Wilansky.TopologyForAnalysis.Appendix.TableConsequences
import Wilansky.TopologyForAnalysis.Chapter03.ArithmeticExamples
import Wilansky.TopologyForAnalysis.Chapter10.Summable
import Mathlib.Analysis.Normed.Group.Subgroup
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Separation.Lemmas

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter02 Chapter10

namespace SummableLattice

abbrev E := SummableSpace ℕ

def lattice : AddSubgroup E where
  carrier := {x | ∀ i, x i / reciprocal i ∈ range (Int.cast : ℤ → ℝ)}
  zero_mem' := fun i => ⟨0,by change ((0 : ℤ) : ℝ) = 0 / reciprocal i; simp⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨k,hk⟩ := hx i
    obtain ⟨l,hl⟩ := hy i
    refine ⟨k+l,?_⟩
    change ((k+l : ℤ) : ℝ) = (x i + y i) / reciprocal i
    rw [Int.cast_add,hk,hl,add_div]
  neg_mem' := by
    intro x hx i
    obtain ⟨k,hk⟩ := hx i
    refine ⟨-k,?_⟩
    change ((-k : ℤ) : ℝ) = -(x i) / reciprocal i
    rw [Int.cast_neg,hk,neg_div]

abbrev G := ↥lattice

private lemma closed : IsClosed (lattice : Set E) := by
  change IsClosed {x : E | ∀ i, x i / reciprocal i ∈ range (Int.cast : ℤ → ℝ)}
  simp only [setOf_forall]
  refine isClosed_iInter fun i => ?_
  have cont : Continuous (fun x : E => x i) :=
    (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 1 i).continuous
  exact Real.isClosed_range_intCast.preimage (cont.div_const (reciprocal i))

private lemma entry (x : G) (i : ℕ) : ∃ k : ℤ, (k : ℝ) * reciprocal i = x.val i := by
  obtain ⟨k,eq⟩ := x.property i
  exact ⟨k,(eq_div_iff (reciprocalPositive i).ne').mp eq⟩

private lemma disconnected : TotallyDisconnectedSpace G := by
  constructor
  intro S _ connected x hx y hy
  apply Subtype.ext
  apply lp.ext
  funext i
  let f (z : G) := z.val i
  have cont : Continuous f := (lp.lipschitzWith_one_eval
    (E := fun _ : ℕ => ℝ) 1 i).continuous.comp continuous_subtype_val
  have small : f '' S ⊆ range (fun k : ℤ => (k : ℝ) * reciprocal i) := by
    rintro _ ⟨z,_,rfl⟩
    exact entry z i
  exact (countable_range (fun k : ℤ => (k : ℝ) * reciprocal i)).isTotallyDisconnected _
    small (connected.image f cont.continuousOn) (mem_image_of_mem f hx) (mem_image_of_mem f hy)

def spike (i : ℕ) (k : ℤ) : G :=
  ⟨lp.single 1 i ((k : ℝ) * reciprocal i),by
    intro j
    by_cases same : j = i
    · subst j
      refine ⟨k,?_⟩
      rw [lp.single_apply_self,mul_div_cancel_right₀ _ (reciprocalPositive i).ne']
    · exact ⟨0,by rw [lp.single_apply_ne _ _ _ same,zero_div,Int.cast_zero]⟩⟩

private lemma separable : SeparableSpace G := by
  let trunc (s : Finset ℕ) (k : s → ℤ) := ∑ i : s, spike i.val (k i)
  refine ⟨⟨⋃ s, range (trunc s),countable_iUnion fun s => countable_range (trunc s),?_⟩⟩
  intro x
  choose k represents using entry x
  let term (i : ℕ) := spike i (k i)
  have limit : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, term i) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    have same (i : ℕ) : lattice.subtype (term i) = lp.single 1 i (x.val i) := by
      change (lp.single 1 i ((k i : ℝ) * reciprocal i) : E) = _
      rw [represents]
    change Tendsto (fun s : Finset ℕ => lattice.subtype (∑ i ∈ s, term i)) atTop (𝓝 x.val)
    simp only [map_sum,same]
    exact lp.hasSum_single (by simp) x.val
  apply mem_closure_of_tendsto limit
  exact Eventually.of_forall fun s =>
    mem_iUnion.mpr ⟨s,fun i => k i.val,Finset.sum_attach s term⟩

private def step (i : ℕ) := spike i 1

private lemma lengthStep (i : ℕ) : ‖step i‖ = reciprocal i := by
  change ‖(lp.single 1 i (((1 : ℤ) : ℝ) * reciprocal i) : E)‖ = _
  rw [lp.norm_single zero_lt_one,Int.cast_one,one_mul,Real.norm_eq_abs,
    abs_of_pos (reciprocalPositive i)]

private def mass (x : G) := ∑' i, x.val i

private lemma gain (x : G) (i : ℕ) : mass (x + step i) = mass x + reciprocal i := by
  change (∑' j, x.val j + (step i).val j) = (∑' j, x.val j) + reciprocal i
  rw [((lp.memℓp x.val).summable_of_one).tsum_add ((lp.memℓp (step i).val).summable_of_one)]
  congr 1
  rw [tsum_eq_single i]
  · simp [step,spike,lp.single_apply_self]
  · exact fun j ne => lp.single_apply_ne _ _ _ ne

-- Always take the largest positive coordinate step that stays inside U.
-- Its length is exactly the increase of the sum of the coordinates.
private lemma escapes (U : Set G) (both : IsClopen U) (start : (0 : G) ∈ U)
    (bounded : U ⊆ Metric.ball 0 1) : False := by
  classical
  haveI : CompleteSpace G := closed.isComplete.completeSpace_coe
  have vanishes : Tendsto step atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_zero_right,lengthStep]
    exact Chapter03.reciprocalLimit
  have possible (x : U) : ∃ i, x.val + step i ∈ U := by
    have tends : Tendsto (fun i => x.val + step i) atTop (𝓝 x.val) := by
      simpa using (tendsto_const_nhds (x := x.val)).add vanishes
    exact (tends.eventually (both.2.mem_nhds x.property)).exists
  let index (x : U) := Nat.find (possible x)
  let move (x : U) : U := ⟨x.val + step (index x),Nat.find_spec (possible x)⟩
  let walk (n : ℕ) := move^[n] ⟨0,start⟩
  let x (n : ℕ) := (walk n).val
  let d (n : ℕ) := reciprocal (index (walk n))
  have next (n : ℕ) : x (n+1) = x n + step (index (walk n)) := by
    unfold x walk
    rw [Function.iterate_succ_apply']
    rfl
  have total (n : ℕ) : ∑ i ∈ Finset.range n, d i = mass (x n) := by
    induction n with
    | zero =>
      change ∑ i ∈ Finset.range 0, d i = ∑' _ : ℕ, (0 : ℝ)
      simp
    | succ n ih => rw [Finset.sum_range_succ,ih,next,gain] <;> rfl
  have finite : Summable d := by
    refine summable_of_sum_range_le (c := 1) (fun n => (reciprocalPositive (index (walk n))).le) ?_
    intro n
    rw [total]
    have small : ‖x n‖ < 1 := by simpa using Metric.mem_ball.mp (bounded (walk n).property)
    have estimate : ‖mass (x n)‖ ≤ ‖x n‖ := lp.norm_tsum_le (x n).val
    rw [Real.norm_eq_abs] at estimate
    exact (le_abs_self _).trans (estimate.trans small.le)
  have cauchy : CauchySeq x := by
    refine cauchySeq_of_dist_le_of_summable d ?_ finite
    intro n
    change dist (x n) (x (n+1)) ≤ d n
    rw [next,dist_comm,dist_eq_norm,add_sub_cancel_left,lengthStep]
    exact le_rfl
  obtain ⟨z,limit⟩ := cauchySeq_tendsto_of_complete cauchy
  have inside : z ∈ U := both.1.mem_of_tendsto limit (Eventually.of_forall fun n => (walk n).property)
  obtain ⟨i,hit⟩ := possible ⟨z,inside⟩
  have stays : ∀ᶠ n in atTop, x n + step i ∈ U :=
    (limit.add_const (step i)).eventually (both.2.mem_nhds hit)
  obtain ⟨n,small,ok⟩ := ((finite.tendsto_atTop_zero.eventually
    (gt_mem_nhds (reciprocalPositive i))).and stays).exists
  exact small.not_ge (reciprocalDecreases.antitone (Nat.find_min' (possible (walk n)) ok))

end SummableLattice

open SummableLattice in
theorem p385_l78 : IsTopologicalAddGroup G ∧ TotallyDisconnectedSpace G ∧
    MetrizableSpace G ∧ SeparableSpace G ∧ ¬ ZeroDimensional G := by
  refine ⟨inferInstance,disconnected,inferInstance,separable,?_⟩
  intro basis
  obtain ⟨U,both,hit,inside⟩ := clopenLocalTest.mp basis 0 _ (Metric.mem_ball_self zero_lt_one)
    Metric.isOpen_ball
  exact escapes U both hit inside
abbrev SeparableMetrizableTotallyDisconnectedGroupWithoutClopenBasis := p385_l78

open SummableLattice in
theorem p384_l62 : Nontrivial G ∧ T35Space G ∧ TotallyDisconnectedSpace G ∧
    ¬ TotallyDisconnectedSpace (Chapter08.Beta G) := by
  obtain ⟨_,totally,_,_,noBasis⟩ := p385_l78
  refine ⟨⟨⟨step 0,0,?_⟩⟩,inferInstance,totally,fun h => ?_⟩
  · intro eq
    have length := lengthStep 0
    rw [eq,norm_zero] at length
    exact (reciprocalPositive 0).ne length
  · haveI := h
    exact noBasis (p385_l38 (X := G)).2
abbrev TotallyDisconnectedGroupWhoseBetaIsNotTotallyDisconnected := p384_l62

end Wilansky.TopologyForAnalysis.Appendix
