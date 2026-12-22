import Wilansky.TopologyForAnalysis.Chapter02.ClopenBases
import Wilansky.TopologyForAnalysis.Chapter02.NaturalSpaces
import Wilansky.TopologyForAnalysis.Chapter03.Sequences

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Filter Metric Topology TopologicalSpace Chapter02
variable {X : Type*} [TopologicalSpace X]

structure problem_10_1_201_code (X : Type*) [TopologicalSpace X] where
  center : X
  entries : ℕ → Set X
  shrinking : Antitone entries
  neighborhoods : ∀ n, center ∈ entries n ∧ IsOpen (entries n)
  refines : ∀ V ∈ 𝓝 center, ∃ n, entries n ⊆ V
abbrev BaseCode := problem_10_1_201_code

def codeAt [FirstCountableTopology X] (x : X) : BaseCode X :=
  let data := (nhds_basis_opens x).exists_antitone_subbasis
  ⟨x, data.choose, data.choose_spec.2.antitone, data.choose_spec.1,
    fun _ near => data.choose_spec.2.mem_iff.mp near⟩

open Classical in
def problem_10_1_201_dist (a b : BaseCode X) :=
  if witness : ∃ n, a.entries n ≠ b.entries n then reciprocal (Nat.find witness) else 0
abbrev PrefixDistance := @problem_10_1_201_dist

private theorem prefixAgreement {a b : BaseCode X} (n : ℕ) :
    PrefixDistance a b < reciprocal n ↔ ∀ i ≤ n, a.entries i = b.entries i := by
  classical
  unfold PrefixDistance problem_10_1_201_dist
  split
  next differs =>
    rw [reciprocalDecreases.lt_iff_gt]
    exact ⟨fun later i early => Classical.byContradiction fun different =>
      later.not_ge ((Nat.find_min' differs different).trans early),
      fun agrees => lt_of_not_ge fun early => Nat.find_spec differs (agrees _ early)⟩
  next agrees =>
    push Not at agrees
    exact iff_of_true (reciprocalPositive _) (fun i _ => agrees i)

private theorem distanceCases (a b : BaseCode X) :
    PrefixDistance a b = 0 ∨ ∃ n, PrefixDistance a b = reciprocal n := by
  classical
  unfold PrefixDistance problem_10_1_201_dist
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

private theorem nonnegative (a b : BaseCode X) : 0 ≤ PrefixDistance a b := by
  rcases distanceCases a b with zero | ⟨n,same⟩
  · exact zero.ge
  · exact same.symm ▸ (reciprocalPositive n).le

private theorem prefixBound (a b : BaseCode X) {r : ℝ} (positive : 0 ≤ r)
    (bound : ∀ n, r < reciprocal n → PrefixDistance a b < reciprocal n) :
    PrefixDistance a b ≤ r := by
  rcases distanceCases a b with zero | ⟨n,same⟩
  · rwa [zero]
  · exact le_of_not_gt fun small => lt_irrefl _ ((bound n (small.trans_eq same)).trans_eq same.symm)

theorem problem_10_1_201_unique [T0Space X] {a b : BaseCode X}
    (equal : ∀ i, a.entries i = b.entries i) : a = b := by
  have forward {p q : BaseCode X} (same : ∀ i, p.entries i = q.entries i) :
      𝓝 p.center ≤ 𝓝 q.center := by
    intro V near
    obtain ⟨i, within⟩ := q.refines V near
    rw [← same i] at within
    exact mem_of_superset ((p.neighborhoods i).2.mem_nhds (p.neighborhoods i).1) within
  have center : a.center = b.center := nhds_injective
    (le_antisymm (forward equal) (forward fun i => (equal i).symm))
  have entries := funext equal
  cases a; cases b; cases center; cases entries; rfl
abbrev ShrinkingCodeDeterminesCenter := @problem_10_1_201_unique

instance [T0Space X] : MetricSpace (BaseCode X) where
  dist := PrefixDistance
  dist_self a := by simp [PrefixDistance,problem_10_1_201_dist]
  dist_comm a b := by
    apply le_antisymm <;> apply prefixBound _ _ (nonnegative _ _) <;>
      intro n small <;> exact (prefixAgreement n).mpr fun i early =>
        ((prefixAgreement n).mp small i early).symm
  dist_triangle a b c := by
    apply prefixBound a c (add_nonneg (nonnegative _ _) (nonnegative _ _))
    intro n small
    have left := (prefixAgreement (a := a) (b := b) n).mp
      (lt_of_le_of_lt (le_add_of_nonneg_right (nonnegative b c)) small)
    have right := (prefixAgreement (a := b) (b := c) n).mp
      (lt_of_le_of_lt (le_add_of_nonneg_left (nonnegative a b)) small)
    exact (prefixAgreement n).mpr fun i early => (left i early).trans (right i early)
  eq_of_dist_eq_zero := by
    intro a b zero
    exact problem_10_1_201_unique fun i =>
      (prefixAgreement (a := a) (b := b) i).mp (zero.trans_lt (reciprocalPositive i)) i le_rfl

variable [T0Space X] [FirstCountableTopology X]

private def splice (a : BaseCode X) (n : ℕ) (y : X) (hit : y ∈ a.entries n) : BaseCode X where
  center := y
  entries i := if i ≤ n then a.entries i else a.entries n ∩ (codeAt y).entries i
  shrinking := by
    intro i j earlier
    dsimp only
    split_ifs with smallJ smallI smallI
    · exact a.shrinking earlier
    · omega
    · exact inter_subset_left.trans (a.shrinking smallI)
    · exact inter_subset_inter Subset.rfl ((codeAt y).shrinking earlier)
  neighborhoods := by
    intro i
    split
    next early => exact ⟨a.shrinking early hit, (a.neighborhoods i).2⟩
    next => exact ⟨⟨hit, ((codeAt y).neighborhoods i).1⟩,
      (a.neighborhoods n).2.inter ((codeAt y).neighborhoods i).2⟩
  refines := by
    intro V near
    obtain ⟨i, within⟩ := (codeAt y).refines V near
    refine ⟨n+i+1, ?_⟩
    rw [if_neg (by omega)]
    exact inter_subset_right.trans (((codeAt y).shrinking (by omega : i ≤ n+i+1)).trans within)

theorem problem_10_1_201_image (a : BaseCode X) (n : ℕ) :
    problem_10_1_201_code.center '' ball a (reciprocal n) = a.entries n := by
  ext y
  constructor
  · rintro ⟨b, close, rfl⟩
    rw [← (prefixAgreement n).mp (mem_ball.mp close) n le_rfl]
    exact (b.neighborhoods n).1
  · intro hit
    refine ⟨splice a n y hit, mem_ball.mpr ((prefixAgreement n).mpr ?_), rfl⟩
    intro i early
    simp [splice,early]
abbrev CodeBallProjectsToBasicOpen := @problem_10_1_201_image

theorem problem_10_1_201 :
    ∃ f : BaseCode X → X, Continuous f ∧ IsOpenMap f ∧ Function.Surjective f := by
  refine ⟨problem_10_1_201_code.center, continuous_iff_continuousAt.mpr ?_,
    isOpenMap_iff_nhds_le.mpr ?_, fun x => ⟨codeAt x,rfl⟩⟩
  · intro a U near
    obtain ⟨n, inside⟩ := a.refines U near
    rw [← problem_10_1_201_image a n] at inside
    exact mem_map.mpr (mem_of_superset (ball_mem_nhds a (reciprocalPositive n))
      (image_subset_iff.mp inside))
  · intro a U near
    obtain ⟨r, positive, small⟩ := Metric.mem_nhds_iff.mp (mem_map.mp near)
    obtain ⟨n, below⟩ := smallReciprocal positive
    apply mem_of_superset ((a.neighborhoods n).2.mem_nhds (a.neighborhoods n).1)
    rw [← problem_10_1_201_image a n]
    exact image_subset_iff.mpr ((ball_subset_ball below.le).trans small)
abbrev FirstCountableKolmogorovOpenMetricImage := @problem_10_1_201

theorem problem_10_1_202 : ZeroDimensional (BaseCode X) := by
  apply clopenLocalTest.mpr
  intro a U hit opened
  obtain ⟨r,positive,inside⟩ := Metric.isOpen_iff.mp opened a hit
  obtain ⟨n,below⟩ := smallReciprocal positive
  refine ⟨ball a (reciprocal n), ⟨isOpen_compl_iff.mp ?_, isOpen_ball⟩,
    mem_ball_self (reciprocalPositive n), (ball_subset_ball below.le).trans inside⟩
  apply Metric.isOpen_iff.mpr
  intro b outside
  refine ⟨_, reciprocalPositive n, fun c close both => outside (mem_ball.mpr
    ((prefixAgreement n).mpr fun i early => ?_))⟩
  exact ((prefixAgreement n).mp (mem_ball.mp close) i early).symm.trans
    ((prefixAgreement n).mp (mem_ball.mp both) i early)
abbrev BaseCodeSpaceZeroDimensional := @problem_10_1_202

end Wilansky.TopologyForAnalysis.Chapter10
