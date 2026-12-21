import Vasudeva.MetricSpaces.Chapter04.Components
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter04
open Set Real Filter Topology

def wave : Set (ℝ × ℝ) := {p | p.1 ∈ Ioc 0 1 ∧ p.2 = sin (1 / p.1)}
def vertical : Set (ℝ × ℝ) := {p | p.1 = 0 ∧ p.2 ∈ Icc (-1) 1}

theorem example_4_1_15_graph :
    wave = (fun x : ℝ => (x, sin (1/x))) '' Ioc 0 1 ∧ IsConnected wave := by
  have graph : wave = (fun x : ℝ => (x, sin (1/x))) '' Ioc 0 1 := by
    ext p
    constructor
    · exact fun member => ⟨p.1, member.1, Prod.ext rfl member.2.symm⟩
    · rintro ⟨x, domain, rfl⟩
      exact ⟨domain, rfl⟩
  refine ⟨graph, ?_⟩
  rw [graph]
  apply (isConnected_Ioc (by norm_num : (0 : ℝ) < 1)).image
  exact continuousOn_id.prodMk (continuous_sin.comp_continuousOn
    (continuousOn_const.div continuousOn_id fun _ point => point.1.ne'))
abbrev ConnectedSineGraph := example_4_1_15_graph

private lemma waveHits {height ε : ℝ} (allowed : height ∈ Icc (-1 : ℝ) 1)
    (positive : 0 < ε) : ∃ x ∈ Ioo (0 : ℝ) ε, sin (1 / x) = height := by
  have periodPos : 0 < 2 * π := by positivity
  obtain ⟨n, large⟩ := exists_nat_gt ((1/ε - arcsin height) / (2 * π))
  let phase := arcsin height + (n : ℝ) * (2 * π)
  have bound : 1 / ε < phase := by
    unfold phase
    linarith [(div_lt_iff₀ periodPos).mp large]
  have positivePhase := (one_div_pos.mpr positive).trans bound
  refine ⟨1 / phase, ⟨one_div_pos.mpr positivePhase, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ positivePhase, mul_comm]
    exact (div_lt_iff₀ positive).mp bound
  · rw [one_div_one_div]
    exact (sin_add_nat_mul_two_pi (arcsin height) n).trans (sin_arcsin' allowed)

theorem example_4_1_15_closure : closure wave = wave ∪ vertical := by
  apply Subset.antisymm
  · intro p near
    have bounds : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
      refine closure_minimal (s := wave) ?_ (isClosed_Icc.prod isClosed_Icc) near
      intro q member
      refine ⟨⟨member.1.1.le, member.1.2⟩, ?_⟩
      rw [member.2]
      exact ⟨neg_one_le_sin _, sin_le_one _⟩
    rcases bounds.1.1.eq_or_lt with atZero | positive
    · exact .inr ⟨atZero.symm, bounds.2⟩
    let error := fun q : ℝ × ℝ => q.2 - sin (1/q.1)
    have continuous : ContinuousAt error p :=
      continuous_snd.continuousAt.sub (continuous_sin.continuousAt.comp
        (continuousAt_const.div continuous_fst.continuousAt positive.ne'))
    have vanishes : error '' wave ⊆ ({0} : Set ℝ) := by
      rintro _ ⟨q, point, rfl⟩
      exact sub_eq_zero.mpr point.2
    have zero : error p = 0 :=
      closure_minimal vanishes isClosed_singleton (mem_closure_image continuous near)
    exact .inl ⟨⟨positive, bounds.1.2⟩, sub_eq_zero.mp zero⟩
  apply union_subset subset_closure
  rintro ⟨x, y⟩ ⟨atZero, allowed⟩
  change x = 0 at atZero
  subst x
  apply Metric.mem_closure_iff.mpr
  intro ε positive
  obtain ⟨u, ⟨above, below⟩, hit⟩ := waveHits allowed (lt_min positive zero_lt_one)
  obtain ⟨small, bounded⟩ := lt_min_iff.mp below
  refine ⟨(u,y), ⟨⟨above, bounded.le⟩, hit.symm⟩, ?_⟩
  simpa [dist_prod_same_right, Real.dist_eq, abs_of_pos above] using small
abbrev SineGraphLimitSegment := example_4_1_15_closure

theorem example_4_1_15_omit {removed : Set (ℝ × ℝ)} (onAxis : removed ⊆ vertical) :
    IsConnected (closure wave) ∧ IsConnected (closure wave \ removed) := by
  refine ⟨example_4_1_15_graph.2.closure, theorem_4_1_13 example_4_1_15_graph.2 ?_ sdiff_subset⟩
  exact fun _ member => ⟨subset_closure member, fun omitted =>
    member.1.1.ne' (onAxis omitted).1⟩
abbrev DeleteAnyVerticalSubset := @example_4_1_15_omit

-- In a locally connected parameter space, times on the vertical segment
-- form an open set: nearby heights miss at least one extreme.
private lemma verticalTimesOpen {T : Type*} [TopologicalSpace T] [LocallyConnectedSpace T]
    {curve : T → ℝ × ℝ} (continuous : Continuous curve)
    (inside : ∀ t, curve t ∈ vertical ∪ wave) :
    IsOpen {t | (curve t).1 = 0} := by
  apply isOpen_iff_mem_nhds.mpr
  intro t atZero
  obtain ⟨height, allowed, missed⟩ : ∃ y ∈ Icc (-1 : ℝ) 1, (curve t).2 ≠ y := by
    by_cases top : (curve t).2 = 1
    · exact ⟨-1, by norm_num, by rw [top]; norm_num⟩
    exact ⟨1, by norm_num, top⟩
  have avoids : {u | (curve u).2 ≠ height} ∈ 𝓝 t :=
    (isOpen_ne_fun continuous.snd continuous_const).mem_nhds missed
  obtain ⟨U, fits, opened, contains, together⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp ‹LocallyConnectedSpace T› t _ avoids
  apply mem_of_superset (opened.mem_nhds contains)
  intro u member
  rcases inside u with axis | graph
  · exact axis.1
  obtain ⟨x, bounds, hit⟩ := waveHits allowed graph.1.1
  have projection := together.image _ continuous.fst.continuousOn
  have left : 0 ∈ (fun v => (curve v).1) '' U := ⟨t, contains, atZero⟩
  obtain ⟨v, nearby, coordinate⟩ := projection.Icc_subset left (mem_image_of_mem _ member)
    (show x ∈ Icc 0 (curve u).1 from ⟨bounds.1.le, bounds.2.le⟩)
  change (curve v).1 = x at coordinate
  rcases inside v with axis | onGraph
  · exact (bounds.1.ne' (coordinate.symm.trans axis.1)).elim
  exact (fits nearby (onGraph.2.trans (by rw [coordinate, hit]))).elim

theorem example_4_3_2_i :
    IsConnected (vertical ∪ wave) ∧ ¬IsPathConnected (vertical ∪ wave) ∧
      ∀ a ∈ vertical, ∀ b ∈ wave, ¬JoinedIn (vertical ∪ wave) a b := by
  have blocked : ∀ a ∈ vertical, ∀ b ∈ wave, ¬JoinedIn (vertical ∪ wave) a b := by
    rintro a left b right ⟨curve, inside⟩
    letI : LocallyPathConnectedSpace (Icc (0 : ℝ) 1) :=
      (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    have clopen : IsClopen {t | (curve t).1 = 0} :=
      ⟨isClosed_eq curve.continuous.fst continuous_const, verticalTimesOpen curve.continuous inside⟩
    have all := clopen.eq_univ ⟨0, by change (curve 0).1 = 0; rw [curve.source]; exact left.1⟩
    have last : (curve 1).1 = 0 :=
      show 1 ∈ {t | (curve t).1 = 0} by rw [all]; trivial
    rw [curve.target] at last
    exact right.1.1.ne' last
  refine ⟨by rw [union_comm, ← example_4_1_15_closure]; exact example_4_1_15_graph.2.closure,
    fun paths => ?_, blocked⟩
  have left : (0,0) ∈ vertical := ⟨rfl, by norm_num⟩
  obtain ⟨b, right⟩ := example_4_1_15_graph.2.nonempty
  exact blocked _ left _ right (paths.joinedIn _ (.inl left) _ (.inr right))
abbrev NoPathOffLimitSegment := example_4_3_2_i

theorem remark_4_3_8 :
    ∃ S : Set ℂ, IsConnected S ∧ ¬IsOpen S ∧ ¬IsPathConnected S := by
  let coordinates := Complex.equivRealProdCLM.toHomeomorph
  let S := coordinates.symm '' (vertical ∪ wave)
  have connected : IsConnected S := example_4_3_2_i.1.image _ coordinates.symm.continuous.continuousOn
  have blocked : ¬IsPathConnected S :=
    fun paths => example_4_3_2_i.2.1 (coordinates.symm.isPathConnected_image.mp paths)
  exact ⟨S, connected, fun opened => blocked (opened.isConnected_iff_isPathConnected.mp connected),
    blocked⟩
abbrev ComplexOpennessEssential := remark_4_3_8

end Vasudeva.MetricSpaces.Chapter04
