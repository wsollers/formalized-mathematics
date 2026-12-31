import Wilansky.TopologyForAnalysis.Appendix.MetricCovers
import Wilansky.TopologyForAnalysis.Chapter03.ArithmeticExamples
import Wilansky.TopologyForAnalysis.Chapter04.FiniteSpaces
import Wilansky.TopologyForAnalysis.Chapter07.TotalBoundedness

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Metric Chapter02 Chapter10
variable {M Y : Type*} [MetricSpace M] [TopologicalSpace Y] {f : M → Y}

namespace LiftedCovers

structure Layer (f : M → Y) where
  patch : Y → Set Y
  sheet : Y → Set M
  opened : ∀ i, IsOpen (patch i)
  upstairs : ∀ i, IsOpen (sheet i)
  full : ⋃ i, patch i = univ
  lifts : ∀ i, patch i ⊆ f '' sheet i

def Layer.track (L : Layer f) (y : Y) : Set M := {x | ∃ i, y ∈ L.patch i ∧ x ∈ L.sheet i}

def Small (L : Layer f) (n : ℕ) :=
  LocallyFinite L.patch ∧ ∀ i, ∃ x, L.sheet i ⊆ ball x (reciprocal n)

-- Refine downstairs, but remember a small open sheet inside the old sheet.
-- The new patch need not be the image of its entire sheet.
private lemma refineLayer [ParacompactSpace Y] (opened : IsOpenMap f) (n : ℕ) (L : Layer f) :
    ∃ R : Layer f, Small R n ∧ ∀ y, R.track y ⊆ L.track y := by
  choose parent hit using iUnion_eq_univ_iff.mp L.full
  choose center inside agrees using fun y => L.lifts (parent y) (hit y)
  let sheet (y : Y) := L.sheet (parent y) ∩ ball (center y) (reciprocal n)
  let patch (y : Y) := L.patch (parent y) ∩ f '' sheet y
  have upstairs (y) : IsOpen (sheet y) := (L.upstairs _).inter isOpen_ball
  have regular (y) : IsOpen (patch y) := (L.opened _).inter (opened _ (upstairs y))
  have full : ⋃ y, patch y = univ := iUnion_eq_univ_iff.mpr fun y =>
    ⟨y,hit y,center y,⟨inside y,mem_ball_self (reciprocalPositive n)⟩,agrees y⟩
  obtain ⟨V,openV,cover,sparse,sub⟩ := precise_refinement patch regular full
  refine ⟨⟨V,sheet,openV,upstairs,cover,fun i _ h => (sub i h).2⟩,
    ⟨sparse,fun i => ⟨center i,inter_subset_right⟩⟩,?_⟩
  rintro y x ⟨i,hy,hx⟩
  exact ⟨parent i,(sub i hy).1,hx.1⟩

private lemma layers [ParacompactSpace Y] (opened : IsOpenMap f) (onto : Function.Surjective f) :
    ∃ L : ℕ → Layer f, (∀ n, Small (L n) n) ∧ ∀ y, Antitone (fun n => (L n).track y) := by
  let start : Layer f :=
    ⟨fun _ => univ,fun _ => univ,fun _ => isOpen_univ,fun _ => isOpen_univ,
      iUnion_eq_univ_iff.mpr fun y => ⟨y,trivial⟩,fun _ y _ => by
        obtain ⟨x,rfl⟩ := onto y
        exact ⟨x,trivial,rfl⟩⟩
  choose shrink small nested using refineLayer opened
  let tower : ℕ → Layer f := Nat.rec (motive := fun _ => Layer f) start shrink
  exact ⟨fun n => tower (n+1),fun n => small n (tower n),
    fun y => antitone_nat_of_succ_le fun n => nested (n+1) (tower (n+1)) y⟩

-- At a fixed level only finitely many sheets lie over y. Their balls cover
-- the entire tail of any sequence of lifts of y through later levels.
private lemma finiteNets {L : ℕ → Layer f} (small : ∀ n, Small (L n) n) (y : Y)
    (nested : Antitone (fun n => (L n).track y)) {x : ℕ → M}
    (member : ∀ n, x n ∈ (L n).track y) : TotallyBounded (range x) := by
  apply Chapter07.p147_l46.mpr
  intro ε pos
  obtain ⟨N,lt⟩ := smallReciprocal pos
  choose center sub using (small N).2
  refine ⟨_,(((small N).1.point_finite y).image center).union ((finite_Iio N).image x),?_⟩
  rintro _ ⟨n,rfl⟩
  rcases lt_or_ge n N with early | late
  · exact mem_iUnion₂.mpr ⟨x n,Or.inr ⟨n,early,rfl⟩,mem_ball_self pos⟩
  obtain ⟨i,hit,inside⟩ := nested late (member n)
  exact mem_iUnion₂.mpr ⟨center i,Or.inl ⟨i,hit,rfl⟩,ball_subset_ball lt.le (sub i inside)⟩

end LiftedCovers

open LiftedCovers in
theorem p369_l49 [CompleteSpace M] [T1Space Y] [ParacompactSpace Y]
    (basis : ZeroDimensional Y) (continuous : Continuous f) (opened : IsOpenMap f)
    (onto : Function.Surjective f) : MetrizableSpace Y := by
  obtain ⟨L,small,nested⟩ := layers opened onto
  have para : RegularParacompact Y := ⟨Chapter04.problem_4_1_103_a basis,inferInstance⟩
  refine p369_l45 para (fun n => range (L n).patch) ?_ ?_ ?_
  · rintro n _ ⟨i,rfl⟩
    exact (L n).opened i
  · intro n
    change ⋃₀ range (L n).patch = univ
    rw [sUnion_range]
    exact (L n).full
  intro y U near
  by_contra missing
  have bad (n : ℕ) : ∃ i, y ∈ (L n).patch i ∧ ¬ (L n).patch i ⊆ U := by
    by_contra! allSmall
    apply missing
    refine ⟨n,?_⟩
    rintro _ ⟨i,rfl⟩
    exact allSmall i
  choose i hit escapes using bad
  choose x inside over using fun n => (L n).lifts (i n) (hit n)
  have bounded : TotallyBounded (range x) :=
    finiteNets small y (nested y) (fun n => ⟨i n,hit n,inside n⟩)
  have compact := bounded.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨z,_,s,rises,limit⟩ := compact.tendsto_subseq (x := x)
    (fun n => subset_closure (mem_range_self n))
  have fiber : IsClosed (f ⁻¹' {y}) := isClosed_singleton.preimage continuous
  have equal : f z = y := fiber.mem_of_tendsto limit (Eventually.of_forall fun n => over (s n))
  obtain ⟨ε,pos,window⟩ := Metric.mem_nhds_iff.mp
    (continuous.continuousAt.preimage_mem_nhds (show U ∈ 𝓝 (f z) by rwa [equal]))
  have shrinks := Chapter03.reciprocalLimit.comp rises.tendsto_atTop
  obtain ⟨k,close,tiny⟩ := ((limit.eventually (ball_mem_nhds z (by positivity : 0 < ε/3))).and
    (shrinks.eventually (gt_mem_nhds (by positivity : 0 < ε/3)))).exists
  let n := s k
  change dist (x n) z < ε/3 at close
  change reciprocal n < ε/3 at tiny
  obtain ⟨c,sub⟩ := (small n).2 (i n)
  apply escapes n
  intro b hb
  obtain ⟨a,ha,rfl⟩ := (L n).lifts _ hb
  suffices a ∈ ball z ε from window this
  rw [Metric.mem_ball]
  have first := Metric.mem_ball.mp (sub ha)
  have second := Metric.mem_ball.mp (sub (inside n))
  linarith [dist_triangle a c (x n),dist_triangle a (x n) z,dist_comm c (x n)]
abbrev ParacompactClopenOpenImageOfCompleteMetricMetrizable := @p369_l49

end Wilansky.TopologyForAnalysis.Appendix
