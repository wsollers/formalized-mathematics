import Zoerich.MathematicalAnalysis1.Chapter07.Neighborhoods
import Mathlib.Topology.MetricSpace.Bounded

namespace Zoerich.MathematicalAnalysis1.Chapter07
noncomputable section
open Set Filter Topology Metric Bornology
variable {m : ℕ} {K E : Set (Point m)}

-- 433:29-30 definition FiniteCoverTest | Compactness tested by ambient open covers.
theorem definition_7_1_8 : IsCompact K ↔ ∀ {ι : Type} (U : ι → Set (Point m)),
    (∀ i, IsOpen (U i)) → K ⊆ ⋃ i, U i → ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i :=
  isCompact_iff_finite_subcover

-- 433:31-32 example CompactRealSegment | Compactness of a closed real segment.
theorem example_7_1_12 (a b : ℝ) : IsCompact (Icc a b) := isCompact_Icc

-- 433:33-434:5 definition Block | A block includes all its coordinate endpoints.
def p433_l33 (a b : Fin m → ℝ) := {x : Point m | ∀ i, x i ∈ Icc (a i) (b i)}

-- 433:33-434:29 example CompactBlock | Transfer the compact product of segments to Euclidean space.
theorem example_7_1_13 (a b : Fin m → ℝ) : IsCompact (p433_l33 a b) := by
  have C : IsCompact {x : Fin m → ℝ | ∀ i, x i ∈ Icc (a i) (b i)} :=
    isCompact_pi_infinite (s := fun i => Icc (a i) (b i)) fun i => example_7_1_12 _ _
  have h : WithLp.toLp 2 '' {x : Fin m → ℝ | ∀ i, x i ∈ Icc (a i) (b i)} =
      p433_l33 a b := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    · exact fun hx => ⟨WithLp.ofLp x,hx,rfl⟩
  rw [← h]
  exact C.image (PiLp.continuous_toLp _ _)

def halfBlock (a b : Fin m → ℝ) (s : Fin m → Bool) :=
  p433_l33 (fun i => if s i then (a i + b i)/2 else a i)
    (fun i => if s i then b i else (a i + b i)/2)

-- 434:7-12 construction BlockBisection | The 2^m choices of coordinate halves cover the original block.
theorem p434_l07 (a b : Fin m → ℝ) : Fintype.card (Fin m → Bool) = 2^m ∧
    p433_l33 a b ⊆ ⋃ s, halfBlock a b s := by
  refine ⟨by simp [Fintype.card_fun], fun x hx => mem_iUnion.mpr
    ⟨fun i => decide ((a i + b i)/2 < x i), fun i => ?_⟩⟩
  by_cases h : (a i + b i)/2 < x i
  · simpa [h] using (show x i ∈ Icc ((a i + b i)/2) (b i) from ⟨h.le,(hx i).2⟩)
  · simpa [h] using (show x i ∈ Icc (a i) ((a i + b i)/2) from ⟨(hx i).1,le_of_not_gt h⟩)

-- 434:9-12 construction UncoveredHalf | If no finite selection suffices on the parent, one of the halves also has this property.
theorem p434_l09 {ι : Type*} (U : ι → Set (Point m)) (a b : Fin m → ℝ)
    (h : ¬∃ t : Finset ι, p433_l33 a b ⊆ ⋃ i ∈ t, U i) :
    ∃ s, ¬∃ t : Finset ι, halfBlock a b s ⊆ ⋃ i ∈ t, U i := by
  classical
  by_contra! k
  choose t ht using k
  apply h
  refine ⟨Finset.univ.biUnion t,fun x hx => ?_⟩
  obtain ⟨s,hs⟩ := mem_iUnion.mp ((p434_l07 a b).2 hx)
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (ht s hs)
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ s,hi⟩,hu⟩

-- 434:16-20 claim HalvingWidths | Either midpoint choice halves the width, and repeated halving drives every coordinate width to zero.
theorem p434_l19 (w : ℕ → ℝ) (h : ∀ n, w (n+1) = w n / 2) :
    (∀ a b : ℝ, (a+b)/2 - a = (b-a)/2 ∧ b - (a+b)/2 = (b-a)/2) ∧
    Tendsto w atTop (𝓝 0) := by
  refine ⟨fun a b => by constructor <;> ring,?_⟩
  have e : w = fun n => w 0 * (1/2 : ℝ)^n := by
    funext n
    induction n with
    | zero => simp
    | succ n ih => rw [h,ih,pow_succ]; ring
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  rw [e]
  simpa using t.const_mul (w 0)

-- 434:12-29 claim ShrinkingBlocks | Nested inhabited blocks with coordinate widths tending to zero share a point and eventually fit inside any neighborhood of it.
theorem p434_l12 (a b : ℕ → Fin m → ℝ)
    (h : ∀ n, p433_l33 (a (n+1)) (b (n+1)) ⊆ p433_l33 (a n) (b n))
    (ne : ∀ n, (p433_l33 (a n) (b n)).Nonempty)
    (w : ∀ i, Tendsto (fun n => b n i - a n i) atTop (𝓝 0)) :
    ∃ x, (∀ n, x ∈ p433_l33 (a n) (b n)) ∧
      ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, p433_l33 (a n) (b n) ⊆ U := by
  let I := fun n => p433_l33 (a n) (b n)
  have mono : Antitone I := antitone_nat_of_succ_le h
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    I h ne (example_7_1_13 _ _) fun _ => (example_7_1_13 _ _).isClosed
  have X := mem_iInter.mp hx
  refine ⟨x,X, fun U hu => ?_⟩
  by_contra k
  have bad : ∀ n, ∃ y ∈ I n, y ∉ U := by
    intro n
    by_contra! h'
    exact k ((eventually_ge_atTop n).mono fun j hj x hx => h' x (mono hj hx))
  choose y hy out using bad
  have T : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine (p430_l60 y (fun _ => x)).mpr fun i =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (w i)
        (fun _ => dist_nonneg) (fun n => ?_)
    rw [Real.dist_eq,abs_le]
    obtain ⟨l,u⟩ := hy n i
    obtain ⟨l',u'⟩ := X n i
    constructor <;> linarith
  obtain ⟨n,hn⟩ := (T.eventually hu).exists
  exact out n hn

-- 434:30-41 proposition CompactClosed | Every compact set is closed.
theorem proposition_7_1_3_a (h : IsCompact K) : IsClosed K := h.isClosed

-- 434:32-49 proposition ClosedSubsetCompact | Ambient closed subsets of compact sets are compact.
theorem proposition_7_1_3_b (h : IsCompact K) (c : IsClosed E) (s : E ⊆ K) :
    IsCompact E := h.of_isClosed_subset c s

-- 434:50-54 definition ExtendedDiameter | Take the supremum of all distances in the extended nonnegative reals.
theorem definition_7_1_9 (E : Set (Point m)) :
    ediam E = sSup (Set.image2 (fun x y => ENNReal.ofReal (dist x y)) E E) := by
  simp only [ediam_eq_sSup, ← edist_dist]

-- 435:4-4 definition FiniteDiameter | Boundedness is finiteness of extended diameter.
theorem definition_7_1_10 : IsBounded E ↔ ediam E ≠ ⊤ := isBounded_iff_ediam_ne_top

-- 435:5-10 proposition CompactBounded | A compact set is bounded and fits inside a positive integer ball about any center.
theorem proposition_7_1_4 (h : IsCompact K) :
    IsBounded K ∧ ∀ a, ∃ n : ℕ, K ⊆ ball a (n+1 : ℝ) := by
  refine ⟨h.isBounded,fun a => ?_⟩
  obtain ⟨r,s⟩ := h.isBounded.subset_ball a
  obtain ⟨n,k⟩ := exists_nat_gt r
  exact ⟨n,s.trans (ball_subset_ball (by linarith))⟩

-- 435:14-15 claim BoundingBlock | A common symmetric interval in all coordinates encloses a bounded set.
theorem p435_l14 (h : IsBounded K) : ∃ a b, K ⊆ p433_l33 a b := by
  obtain ⟨r,s⟩ := h.subset_ball 0
  refine ⟨fun _ => -r, fun _ => r, fun x hx i => abs_le.mp ?_⟩
  simpa [Real.dist_eq] using (PiLp.dist_apply_le x (0 : Point m) i).trans (mem_ball.mp (s hx)).le

-- 435:11-18 proposition EuclideanHeineBorel | Compactness is equivalent to closedness and boundedness.
theorem proposition_7_1_5 : IsCompact K ↔ IsClosed K ∧ IsBounded K := by
  refine ⟨fun h => ⟨proposition_7_1_3_a h,(proposition_7_1_4 h).1⟩,fun ⟨c,b⟩ => ?_⟩
  obtain ⟨u,v,h⟩ := p435_l14 b
  exact proposition_7_1_3_b (example_7_1_13 u v) c h

abbrev FiniteCoverTest := @definition_7_1_8
abbrev CompactRealSegment := @example_7_1_12
abbrev Block := @p433_l33
abbrev CompactBlock := @example_7_1_13
abbrev BlockBisection := @p434_l07
abbrev ShrinkingBlocks := @p434_l12
abbrev CompactClosed := @proposition_7_1_3_a
abbrev ClosedSubsetCompact := @proposition_7_1_3_b
abbrev ExtendedDiameter := @definition_7_1_9
abbrev FiniteDiameter := @definition_7_1_10
abbrev CompactBounded := @proposition_7_1_4
abbrev BoundingBlock := @p435_l14
abbrev EuclideanHeineBorel := @proposition_7_1_5

abbrev UncoveredHalf := @p434_l09
abbrev HalvingWidths := @p434_l19

end
end Zoerich.MathematicalAnalysis1.Chapter07
