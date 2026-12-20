import Lebl.BasicAnalysis1.Chapter07.CompactExamples
import Lebl.BasicAnalysis1.Chapter03.Uniform
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Filter Metric
open scoped Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y} {p : X}

theorem definition_7_5_1 : ContinuousAt f p ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x, dist x p < δ → dist (f x) (f p) < ε :=
  Metric.continuousAt_iff
abbrev PointwiseMetricContinuity := @definition_7_5_1 -- 288:8-12 Image distance at one center is controlled by a source radius.

abbrev p288_l13 := @continuous_iff_continuousAt
abbrev GlobalContinuity := @p288_l13 -- 288:13-13 Continuity means continuity at every point.

theorem p288_l14 {f : ℝ → ℝ} {x : ℝ} : ContinuousAt f x ↔
    ∀ ε > 0, ∃ δ > 0, ∀ y, |y-x| < δ → |f y-f x| < ε := by
  simp only [definition_7_5_1,Real.dist_eq]
abbrev RealLineSpecialization := @p288_l14 -- 288:14-16 Ordinary absolute-value continuity is the real instance.

theorem proposition_7_5_2 : ContinuousAt f p ↔
    ∀ u : ℕ → X, SeqLim u p → SeqLim (f ∘ u) (f p) := tendsto_nhds_iff_seq_tendsto
abbrev ContinuityPreservesLimits := @proposition_7_5_2 -- 288:17-48 Preserving all sequence limits at the point characterizes continuity.

theorem example_7_5_3 (d : ℕ) (a : ℕ → ℕ → ℝ) :
    Continuous fun x : E 2 => ∑ j ∈ Finset.range (d+1), ∑ k ∈ Finset.range (d-j+1),
      a j k * x 0 ^ j * x 1 ^ k := by fun_prop
abbrev PlanePolynomialContinuity := example_7_5_3 -- 288:49-85 A triangular array of monomials defines a continuous function in the Euclidean plane.

theorem p288_l86 {n : ℕ} (s : Finset (Fin n → ℕ)) (a : (Fin n → ℕ) → ℝ) :
    Continuous fun x : E n => ∑ j ∈ s, a j * ∏ i, x i ^ j i := by fun_prop
abbrev PolynomialContinuity := @p288_l86 -- 288:86-86 Finite sums indexed by multi-indices are continuous in any finite dimension.

theorem example_7_5_4 {g : X → ℂ} : ContinuousAt g p ↔
    ContinuousAt (fun x => (g x).re) p ∧ ContinuousAt (fun x => (g x).im) p := by
  simp only [proposition_7_5_2,example_7_3_10,Function.comp_def,forall_and]
abbrev ComplexContinuityByParts := @example_7_5_4 -- 289:9-25 Real and imaginary parts jointly characterize complex continuity.

abbrev Gap := Ioo (0:ℝ) 1
theorem p289_l28 : Continuous (Subtype.val : Gap → ℝ) ∧ IsClosed (univ : Set Gap) ∧
    ¬IsClosed (Subtype.val '' (univ : Set Gap) : Set ℝ) := by
  refine ⟨continuous_subtype_val,isClosed_univ,?_⟩
  rw [image_univ,Subtype.range_val]
  intro h
  exact (lt_irrefl (0:ℝ)) (example_7_2_20.2 _ h (Subset.rfl)).1.1
abbrev ClosedImageFailure := p289_l28 -- 289:28-30 Inclusion of the open unit interval need not preserve closedness.

theorem lemma_7_5_5 {K : Set X} (h : Continuous f) (c : IsCompact K) :
    IsCompact (f '' K) := c.image h
abbrev CompactImage := @lemma_7_5_5 -- 289:31-47 Continuous maps preserve compactness.

def p289_l48 (g : X → ℝ) (x : X) := ∀ y, g x ≤ g y
abbrev GlobalMinimum := @p289_l48 -- 289:48-50 A point at which all other values are at least as large.
def p289_l51 (g : X → ℝ) (x : X) := ∀ y, g y ≤ g x
abbrev GlobalMaximum := @p289_l51 -- 289:51-53 A point at which all other values are at most as large.

theorem theorem_7_5_6 [Nonempty X] [CompactSpace X] {g : X → ℝ} (h : Continuous g) :
    definition_7_1_12 (range g) ∧ IsClosed (range g) ∧
    ∃ a b, GlobalMinimum g a ∧ GlobalMaximum g b ∧
      g a = sInf (range g) ∧ g b = sSup (range g) := by
  have c := isCompact_range h
  obtain ⟨_,⟨⟨a,rfl⟩,u⟩⟩ := c.exists_isLeast (range_nonempty g)
  obtain ⟨_,⟨⟨b,rfl⟩,v⟩⟩ := c.exists_isGreatest (range_nonempty g)
  exact ⟨boundBridge.mpr c.isBounded,c.isClosed,a,b,fun y => u (mem_range_self y),
    fun y => v (mem_range_self y),
    (IsLeast.csInf_eq ⟨mem_range_self _,u⟩).symm,
    (IsGreatest.csSup_eq ⟨mem_range_self _,v⟩).symm⟩
abbrev CompactMetricExtremeValues := @theorem_7_5_6 -- 290:3-9 On a nonempty compact space both endpoints of the real image are attained.

theorem p290_l06 [Nonempty X] [CompactSpace X] {g : X → ℝ} (h : Continuous g) :
    (∃ u : ℕ → ℝ, (∀ n, u n ∈ range g) ∧ SeqLim u (sInf (range g))) ∧
    (∃ v : ℕ → ℝ, (∀ n, v n ∈ range g) ∧ SeqLim v (sSup (range g))) := by
  obtain ⟨_,_,a,b,_,_,l,u⟩ := theorem_7_5_6 h
  rw [← l,← u]
  exact ⟨⟨fun _ => g a,fun _ => mem_range_self _,tendsto_const_nhds⟩,
    fun _ => g b,fun _ => mem_range_self _,tendsto_const_nhds⟩
abbrev ExtremalImageSequences := @p290_l06 -- 290:6-8 Both extrema are limits of sequences from the image.

theorem lemma_7_5_7 : ContinuousAt f p ↔
    ∀ U, p264_l43 (f p) U → ∃ W, p264_l43 p W ∧ W ⊆ f ⁻¹' U := by
  constructor
  · intro h U k
    obtain ⟨W,a,b,c⟩ := _root_.mem_nhds_iff.mp (h.preimage_mem_nhds (k.1.mem_nhds k.2))
    exact ⟨W,⟨b,c⟩,a⟩
  · intro h
    refine definition_7_5_1.mpr fun r t => ?_
    obtain ⟨W,k,i⟩ := h (ball (f p) r) ⟨isOpen_ball,mem_ball_self t⟩
    obtain ⟨s,q,j⟩ := Metric.isOpen_iff.mp k.1 p k.2
    exact ⟨s,q,fun _ m => i (j m)⟩
abbrev LocalOpenPreimages := @lemma_7_5_7 -- 290:12-49 An open target neighborhood pulls back to a set containing an open source neighborhood.

theorem theorem_7_5_8 : Continuous f ↔ ∀ U, IsOpen U → IsOpen (f ⁻¹' U) := by
  rw [continuous_iff_continuousAt]
  constructor
  · intro h U o
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨W,k,i⟩ := lemma_7_5_7.mp (h x) U ⟨o,hx⟩
    exact mem_of_superset (k.1.mem_nhds k.2) i
  · exact fun h x => lemma_7_5_7.mpr fun U k => ⟨_,⟨h U k.1,k.2⟩,Subset.rfl⟩
abbrev ContinuityByOpenPreimages := @theorem_7_5_8 -- 291:3-6 The local neighborhood test at every point is the open-preimage property.

theorem example_7_5_9 (h : Continuous f) {s : Set Y} (i : IsClosed s) :
    IsClosed (f ⁻¹' s) ∧ f ⁻¹' s = univ \ (f ⁻¹' sᶜ) := ⟨i.preimage h,by simp⟩
abbrev ClosedPreimages := @example_7_5_9 -- 291:7-9 Complements give the closed-preimage implication.

theorem p291_l10 {g : X → ℝ} (h : Continuous g) :
    IsClosed {x | g x = 0} ∧ IsClosed {x | 0 ≤ g x} ∧ IsOpen {x | 0 < g x} :=
  ⟨isClosed_eq h continuous_const,isClosed_le continuous_const h,isOpen_lt continuous_const h⟩
abbrev SignsAndZeros := @p291_l10 -- 291:9-28 Closed zero and nonnegative sets and open positivity sets, including for polynomials.

theorem p291_l16 {n : ℕ} (s : Finset (Fin n → ℕ)) (a : (Fin n → ℕ) → ℝ) :
    IsClosed {x : E n | (∑ j ∈ s, a j * ∏ i, x i ^ j i) = 0} :=
  (p291_l10 (p288_l86 s a)).1
abbrev PolynomialZeroLocus := @p291_l16 -- 291:15-16 A real multivariate polynomial cuts out a closed set.

theorem definition_7_5_10 : UniformContinuous f ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x y, dist x y < δ → dist (f x) (f y) < ε :=
  Metric.uniformContinuous_iff
abbrev UniformMetricContinuity := @definition_7_5_10 -- 291:33-37 One radius per tolerance serves all pairs.

theorem p291_l38 : (UniformContinuous f → Continuous f) ∧
    Continuous (fun x : ℝ => x^2) ∧ ¬UniformContinuous (fun x : ℝ => x^2) :=
  ⟨UniformContinuous.continuous,by fun_prop,Chapter03.example_3_4_2.2.2⟩
abbrev UniformityIsStronger := @p291_l38 -- 291:38-39 Continuity need not be uniform even for a polynomial.

theorem theorem_7_5_11 [CompactSpace X] (h : Continuous f) : UniformContinuous f := by
  refine definition_7_5_10.mpr fun ε p => ?_
  choose r a b using fun x => definition_7_5_1.mp (h.continuousAt (x := x)) _ (half_pos p)
  have c : Covered univ (fun x => ball x (r x)) :=
    ⟨fun _ => isOpen_ball,fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (a _)⟩⟩
  obtain ⟨δ,q,k⟩ := lemma_7_4_10 isCompact_univ.isSeqCompact c
  refine ⟨δ,q,fun x y i => ?_⟩
  obtain ⟨z,l⟩ := k y (mem_univ y)
  have u := b z x (l i)
  have v := b z y (l (mem_ball_self q))
  linarith [dist_triangle_right (f x) (f y) (f z)]
abbrev CompactUniformity := @theorem_7_5_11 -- 291:40-57 A Lebesgue radius for half-tolerance balls gives uniform continuity.

def p292_l74 (f : X → Y) (k : ℝ) := ∀ x y, dist (f x) (f y) ≤ k * dist x y
abbrev Slope := @p292_l74
abbrev RealLipschitzBound := @p292_l74 -- 292:72-78 A specified real number bounds all pairwise output distances by that multiple of input distance.
theorem example_7_5_13 (h : ∃ k, Slope f k) : UniformContinuous f := by
  obtain ⟨k,h⟩ := h
  have t : 0 < max k 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine definition_7_5_10.mpr fun ε p => ⟨_,div_pos p t,fun x y i => ?_⟩
  exact lt_of_le_of_lt ((h x y).trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg))
    (by rw [mul_comm]; exact (lt_div_iff₀ t).mp i)
abbrev LipschitzImpliesUniform := @example_7_5_13 -- 292:72-79 A real Lipschitz bound can be enlarged to a positive one to choose a radius.

theorem p292_l80 : UniformContinuous (fun x : Slab => Real.sqrt x.val) ∧
    ¬∃ k, Slope (fun x : Slab => Real.sqrt x.val) k := by
  refine ⟨theorem_7_5_11 (by fun_prop),?_⟩
  rintro ⟨k,h⟩
  obtain ⟨n,t⟩ := exists_nat_gt k
  have a := recipPos n
  have b := (p280_l12.1 n).2
  have m := h ⟨recip n ^ 2,by exact ⟨by positivity,by nlinarith⟩⟩ ⟨0,by simp⟩
  simp only [Subtype.dist_eq,Real.dist_eq,Real.sqrt_sq a.le,Real.sqrt_zero,sub_zero,
    abs_of_pos a,abs_of_nonneg (sq_nonneg (recip n))] at m
  have w : k*recip n < 1 := by
    rw [recip,← mul_div_assoc,div_lt_iff₀ (by positivity)]; linarith
  nlinarith [mul_lt_mul_of_pos_right w a]
abbrev RootOnUnitSegment := p292_l80 -- 292:80-81 Square root on the unit interval is uniformly continuous without a Lipschitz constant.

end Lebl.BasicAnalysis1.Chapter07
