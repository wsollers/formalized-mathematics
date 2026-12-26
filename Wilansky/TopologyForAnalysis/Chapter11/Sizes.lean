import Wilansky.TopologyForAnalysis.Chapter11.Precompact
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace
open scoped Uniformity SetRel
variable {X : Type*}

abbrev p220_l06 (X : Type*) [u : UniformSpace X] := u.toTopologicalSpace
abbrev UnderlyingUniformTopology := @p220_l06 -- 220:5-6 =UniformSpace.toTopologicalSpace

theorem p220_l11 [Group X] [t : TopologicalSpace X] [IsTopologicalGroup X] :
    ∃ u : UniformSpace X, u.toTopologicalSpace = t :=
  ⟨IsTopologicalGroup.rightUniformSpace X,rfl⟩
abbrev GroupsAdmitCompatibleUniformities := @p220_l11 -- 220:10-11 IsTopologicalGroup.rightUniformSpace

theorem p220_l20 [PseudoMetricSpace X] {F : Filter X} [F.NeBot] :
    Cauchy F ↔ ∀ r : ℝ, 0 < r → ∃ x, Metric.ball x r ∈ F := by
  rw [Metric.cauchy_iff]
  constructor
  · intro small r positive
    obtain ⟨A,member,close⟩ := small.2 r positive
    obtain ⟨x,inside⟩ := Filter.nonempty_of_mem member
    exact ⟨x,mem_of_superset member fun y hit => close y hit x inside⟩
  · refine fun cells => ⟨inferInstance,fun r positive => ?_⟩
    obtain ⟨x,member⟩ := cells (r/2) (half_pos positive)
    refine ⟨_,member,fun y first z second => ?_⟩
    exact (dist_triangle_right y z x).trans_lt
      ((add_lt_add (Metric.mem_ball.mp first) (Metric.mem_ball.mp second)).trans_eq
        (add_halves r))
abbrev CauchyByArbitrarilySmallCells := @p220_l20 -- 220:16-23 Metric.cauchy_iff

theorem p230_l34 : UniformCover (range fun a : ℝ => Ioo a (a+1)) := by
  refine ⟨DistanceStrip (1/2),example_11_1_1.mem_of_mem (by norm_num : (0:ℝ) < 1/2),
    fun x => ⟨_,mem_range_self (x-1/2),?_⟩⟩
  intro y close
  have pair := abs_lt.mp (show |x-y| < 1/2 by
    rw [← Real.dist_eq]; exact close)
  constructor <;> linarith
abbrev UnitLengthIntervalsGiveUniformCover := p230_l34 -- 230:32-35

def p230_l35 := {A : Set ℝ | ∃ x : ℝ, 1 < x ∧ A = Ioc (x-1/x) x}
abbrev ShrinkingIntervals := p230_l35 -- 230:35

theorem p230_l36 : ⋃₀ ShrinkingIntervals = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨_,⟨y,large,rfl⟩,above,_⟩
    have pos := zero_lt_one.trans large
    have less : 1/y < y := (div_lt_iff₀ pos).mpr (by nlinarith)
    exact (sub_pos.mpr less).trans above
  · intro positive
    change 0 < x at positive
    by_cases large : 1 < x
    · exact ⟨_,⟨x,large,rfl⟩,sub_lt_self _ (by positivity),le_rfl⟩
    let y := 1 + x/4
    have high : 1 < y := by unfold y; linarith
    have bound : y - x < 1/y := by
      rw [lt_div_iff₀ (zero_lt_one.trans high)]
      unfold y
      nlinarith [sq_nonneg x]
    exact ⟨_,⟨y,high,rfl⟩,by linarith,by linarith⟩
abbrev ShrinkingIntervalsCoverPositiveRay := p230_l36 -- 230:35-36

theorem p230_l37 {ε x : ℝ} (positive : 0 < ε) (far : 1/ε < x)
    {A : Set ℝ} (member : A ∈ ShrinkingIntervals) (hit : x ∈ A) : Metric.diam A < ε := by
  obtain ⟨y,large,rfl⟩ := member
  have short : 1/y < ε := (one_div_lt (zero_lt_one.trans large) positive).mpr (far.trans_le hit.2)
  rw [Real.diam_Ioc (sub_le_self y (by have := zero_lt_one.trans large; positivity))]
  linarith
abbrev ShrinkingIntervalsSmallFarOut := @p230_l37 -- 230:36-38 Real.diam_Ioc

theorem p230_l38 :
    ¬ UniformCover ((fun A : Set ℝ => (Subtype.val : Ioi (0:ℝ) → ℝ) ⁻¹' A) ''
      ShrinkingIntervals) := by
  rintro ⟨U,member,cover⟩
  obtain ⟨r,positive,inside⟩ := Metric.uniformity_basis_dist.mem_iff.mp member
  let x : Ioi (0:ℝ) := ⟨1/(r/2)+1,by change 0 < 1/(r/2)+1; positivity⟩
  let y : Ioi (0:ℝ) := ⟨x.val+r/2,add_pos x.property (half_pos positive)⟩
  have gap : dist x.val y.val = r/2 := by
    rw [Real.dist_eq,show x.val-y.val = -(r/2) by dsimp [y]; ring,
      abs_neg,abs_of_pos (half_pos positive)]
  obtain ⟨_,⟨A,known,rfl⟩,covers⟩ := cover x
  have left : x.val ∈ A := covers (refl_mem_uniformity member)
  have right : y.val ∈ A := covers (inside (show dist x y < r from
    gap.trans_lt (half_lt_self positive)))
  have small := p230_l37 (half_pos positive) (show 1/(r/2) < x.val from
    lt_add_one _) known left
  obtain ⟨a,_,rfl⟩ := known
  exact small.not_ge (gap.symm.trans_le (Metric.dist_le_diam_of_mem
    (Metric.isBounded_Ioc _ _) left right))
abbrev ShrinkingCoverNotUniform := p230_l38 -- 230:35-38 Metric.dist_le_diam_of_mem

theorem p233_l14 [PseudoMetricSpace X] (A : Set X) {r : ℝ} (nonnegative : 0 ≤ r) :
    SmallOfOrder {p | dist p.1 p.2 ≤ r} A ↔ Metric.ediam A ≤ ENNReal.ofReal r := by
  constructor
  · intro small
    exact Metric.ediam_le_of_forall_dist_le fun x left y right =>
      small (show (x,y) ∈ A ×ˢ A from ⟨left,right⟩)
  · rintro bound ⟨x,y⟩ ⟨left,right⟩
    exact (edist_le_ofReal nonnegative).mp ((Metric.edist_le_ediam_of_mem left right).trans bound)
abbrev ClosedStripSmallnessByDiameter := @p233_l14 -- 233:13-15 Metric.ediam_le_of_forall_dist_le

private def parityStrip (r : ℝ) (parity : ℤ) : SetRel ℝ ℝ :=
  {p | dist p.1 p.2 < r ∨ ∃ k : ℤ, p.1 - p.2 = k ∧ k % 2 = parity}

theorem problem_11_3_108_hint :
    let B := {U | ∃ r : ℝ, 0 < r ∧ ∃ j ∈ ({0,1} : Set ℤ), U = parityStrip r j}
    let S := range ((↑) : ℕ → ℝ)
    UniformSubbase B ∧ (∀ U ∈ B, ∃ F ⊆ S, F.Finite ∧ S ⊆ Expansion U F) ∧
      ¬ TotallyBounded S := by
  intro B S
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro _ ⟨r,positive,parity,_,rfl⟩
    exact mem_of_superset (Metric.uniformity_basis_dist.mem_of_mem positive) fun _ near => Or.inl near
  · intro U member
    obtain ⟨r,positive,inside⟩ := Metric.uniformity_basis_dist.mem_iff.mp member
    refine ⟨{parityStrip r 0,parityStrip r 1},?_,(finite_singleton _).insert _,?_⟩
    · rintro _ (rfl | rfl)
      · exact ⟨r,positive,0,by simp,rfl⟩
      · exact ⟨r,positive,1,by simp,rfl⟩
    intro p hit
    apply inside
    by_contra far
    obtain ⟨m,first,even⟩ := (show p ∈ parityStrip r 0 from
      mem_sInter.mp hit _ (by simp)).resolve_left far
    obtain ⟨n,last,odd⟩ := (show p ∈ parityStrip r 1 from
      mem_sInter.mp hit _ (by simp)).resolve_left far
    have same : m = n := by exact_mod_cast first.symm.trans last
    omega
  · rintro _ ⟨r,positive,j,allowed,rfl⟩
    refine ⟨{0,1},?_,(finite_singleton _).insert _,?_⟩
    · rintro _ (rfl | rfl)
      · exact ⟨0,by simp⟩
      · exact ⟨1,by simp⟩
    rintro _ ⟨n,rfl⟩
    have parity : (-(n : ℤ)) % 2 = j ∨ (1-(n : ℤ)) % 2 = j := by
      simp only [mem_insert_iff,mem_singleton_iff] at allowed
      omega
    rcases parity with even | odd
    · exact expanded.mpr ⟨0,by simp,Or.inr ⟨-(n:ℤ),by simp,even⟩⟩
    · exact expanded.mpr ⟨1,by simp,Or.inr ⟨1-(n:ℤ),by simp,odd⟩⟩
  · intro bounded
    obtain ⟨M,upper⟩ := bounded.isBounded.bddAbove
    obtain ⟨n,large⟩ := exists_nat_gt M
    exact large.not_ge (upper (mem_range_self n))
abbrev ParityStripsCoverNaturalsSeparately := problem_11_3_108_hint -- 238:61-64
end Wilansky.TopologyForAnalysis.Chapter11
