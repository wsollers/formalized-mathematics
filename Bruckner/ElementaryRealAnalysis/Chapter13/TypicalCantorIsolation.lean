import Bruckner.ElementaryRealAnalysis.Chapter13.TypicalCantor

/-! §13.14.4, PDF 945–946. For the sets Bₙ use the extended infimum
distance, so a singleton is separated at every scale. On a nonempty
punctured set this agrees with Exercise 13.6.11. Index `n` denotes `n + 1`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter Metric
open scoped Topology

abbrev p945_l21 (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

abbrev IsolationScale := p945_l21

private theorem scalePos (n : ℕ) : 0 < IsolationScale n := by
  unfold IsolationScale p945_l21
  positivity

private theorem extendedGap {x r : ℝ} {E : Set ℝ} :
    ENNReal.ofReal r ≤ infEDist x (E \ {x}) ↔
      ∀ y ∈ E, y ≠ x → r ≤ dist x y := by
  rw [le_infEDist]
  constructor
  · intro h y hy hne
    have hy' := h y ⟨hy, hne⟩
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hy'
  · rintro h y ⟨hy, hne⟩
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (h y hy hne)

theorem p945_l20_obstruction :
    ∃ K : ClosedUnitHyperspace, RealCarrier K = {0} ∧ IsolatedIn 0 (RealCarrier K) ∧
      RealCarrier K \ {0} = ∅ ∧
      ∀ n, ¬ IsolationScale n ≤ infDist 0 (RealCarrier K \ {0}) := by
  obtain ⟨K, hK, _⟩ := p944_l20_obstruction
  refine ⟨K, hK, ?_⟩
  rw [hK, Set.sdiff_self, infDist_empty]
  exact ⟨⟨mem_singleton _, fun h => (Set.Infinite.of_accPt h) (finite_singleton _)⟩,
    rfl, fun n => (scalePos n).not_ge⟩

abbrev SingletonObstructsTheRealPuncturedDistanceFormula := p945_l20_obstruction

theorem p945_l20_corrected (K : ClosedUnitHyperspace) (x : ℝ) :
    IsolatedIn x (RealCarrier K) ↔ x ∈ RealCarrier K ∧
      ∃ n, ENNReal.ofReal (IsolationScale n) ≤ infEDist x (RealCarrier K \ {x}) := by
  constructor
  · intro hx
    obtain ⟨G, ⟨ho, hg⟩, he⟩ := (p839_l18_iff _ _).mp hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho x hg
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    refine ⟨hx.1, n, extendedGap.mpr ?_⟩
    intro y hy hne
    refine hn.le.trans (le_of_not_gt fun h => hne ?_)
    have hmem : y ∈ G ∩ RealCarrier K := ⟨hsub (mem_ball'.mpr h), hy⟩
    rwa [he, mem_singleton_iff] at hmem
  · rintro ⟨hx, n, hn⟩
    refine ⟨hx, fun h => ?_⟩
    obtain ⟨y, ⟨hy, hdist⟩, hne⟩ := (exercise_13_5_1_a x _).mp h _ (scalePos n)
    exact (mem_ball'.mp hdist).not_ge (extendedGap.mp hn y hy hne)

abbrev IsolationIffSomeReciprocalExtendedDistanceBound := p945_l20_corrected

theorem p945_l20_real (K : ClosedUnitHyperspace) (x : ℝ)
    (hne : (RealCarrier K \ {x}).Nonempty) :
    IsolatedIn x (RealCarrier K) ↔ x ∈ RealCarrier K ∧
      ∃ n, IsolationScale n ≤ infDist x (RealCarrier K \ {x}) := by
  rw [p945_l20_corrected]
  exact and_congr_right fun _ => exists_congr fun _ =>
    ENNReal.ofReal_le_iff_le_toReal (infEDist_ne_top (x := x) hne)

abbrev IsolationByRealDistanceWhenAnotherPointExists := p945_l20_real

def p945_l23 (n : ℕ) : Set ClosedUnitHyperspace :=
  {K | ∃ x ∈ RealCarrier K,
    ENNReal.ofReal (IsolationScale n) ≤ infEDist x (RealCarrier K \ {x})}

abbrev FixedIsolationFamily := p945_l23

theorem p945_l23_iff (n : ℕ) (K : ClosedUnitHyperspace) :
    K ∈ FixedIsolationFamily n ↔
      ∃ x ∈ RealCarrier K, ∀ y ∈ RealCarrier K, y ≠ x → IsolationScale n ≤ dist x y := by
  simp only [FixedIsolationFamily, p945_l23, mem_setOf_eq, extendedGap]

abbrev FixedIsolationByPairwiseDistances := p945_l23_iff

private theorem unitStep {y r : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hr : 0 < r) (hs : r ≤ 1 / 2) :
    ∃ z ∈ Icc (0 : ℝ) 1, dist y z = r := by
  by_cases h : y + r ≤ 1
  · refine ⟨y + r, ⟨by linarith [hy.1], h⟩, ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (show y - (y + r) ≤ 0 by linarith)]
    ring
  · refine ⟨y - r, ⟨by linarith, by linarith [hy.2]⟩, ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (show 0 ≤ y - (y - r) by linarith)]
    ring

/-- Closed real thickening clipped to the base interval. -/
private theorem unitThickening (F : ClosedUnitHyperspace) {r : ℝ} (hr : 0 < r) :
    ∃ S : ClosedUnitHyperspace, dist S F ≤ r ∧
      ∀ y ∈ RealCarrier F, ∀ z ∈ Icc (0 : ℝ) 1, dist y z ≤ r → z ∈ RealCarrier S := by
  let E := Icc (0 : ℝ) 1 ∩ {x | infDist x (RealCarrier F) ≤ r}
  have hc : IsClosed E :=
    isClosed_Icc.inter (isClosed_le (continuous_infDist_pt (RealCarrier F)) continuous_const)
  obtain ⟨hn, _, hs⟩ := p944_l12_properties F
  have hsub : RealCarrier F ⊆ E := fun x hx =>
    ⟨hs hx, (infDist_zero_of_mem hx).trans_le hr.le⟩
  obtain ⟨S, he⟩ := (p944_l12_iff E).mpr ⟨hn.mono hsub, hc, inter_subset_left⟩
  refine ⟨S, ?_, ?_⟩
  · rw [p944_l13, he]
    exact hausdorffDist_le_of_infDist hr.le (fun _ hx => hx.2)
      (fun _ hx => (infDist_zero_of_mem (hsub hx)).trans_le hr.le)
  · intro y hy z hz hd
    rw [he]
    exact ⟨hz, (infDist_le_dist_of_mem hy).trans ((dist_comm z y).trans_le hd)⟩

/-- Exercise 13.14.3. A point isolated at scale `1/(n+1)` would have to
serve as the nearby point for both ends of a step of length `r` in the
thickening. The two ends cannot both lie within `r/4` of that point. -/
theorem exercise_13_14_3 (n : ℕ) : IsNowhereDense (FixedIsolationFamily n) := by
  apply (definition_13_104_iff _).mpr
  intro F ε hε
  have hscale : 0 < IsolationScale n / 4 := div_pos (scalePos n) (by norm_num)
  obtain ⟨r, hr, hu⟩ := exists_between
    (lt_min (half_pos hε) (lt_min hscale (show (0 : ℝ) < 1 / 2 by norm_num)))
  obtain ⟨he, hu'⟩ := lt_min_iff.mp hu
  obtain ⟨hn, hs⟩ := lt_min_iff.mp hu'
  obtain ⟨S, hsf, hstep⟩ := unitThickening F hr
  refine ⟨S, r / 4, by positivity, ball_subset_ball' (by linarith), eq_empty_of_forall_notMem ?_⟩
  rintro T ⟨ht, hball⟩
  obtain ⟨x, hx, hgap⟩ := (p945_l23_iff n T).mp ht
  have hts := mem_ball.mp hball
  have htf : dist T F < r / 4 + r :=
    (dist_triangle T S F).trans_lt (add_lt_add_of_lt_of_le hts hsf)
  obtain ⟨y, hy, hxy⟩ := p944_l13_near hx htf
  have hyI := (p944_l12_properties F).2.2 hy
  obtain ⟨z, hz, hyz⟩ := unitStep hyI hr hs.le
  have force (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) (hyw : dist y w ≤ r) :
      dist w x < r / 4 := by
    obtain ⟨u, hmem, hd⟩ := p944_l13_near (hstep y hy w hw hyw) (mem_ball'.mp hball)
    have heq : u = x := by
      by_contra hne
      linarith [hgap u hmem hne, dist_triangle x y w, dist_triangle x w u]
    rwa [heq] at hd
  have hyx := force y hyI ((dist_self y).trans_le hr.le)
  have hzx := force z hz hyz.le
  linarith [dist_triangle y x z, dist_comm x z]

abbrev FixedIsolationFamiliesAreNowhereDense := exercise_13_14_3

/-- The literal real-distance family, which omits singletons, is smaller. -/
theorem exercise_13_14_3_real (n : ℕ) :
    IsNowhereDense {K : ClosedUnitHyperspace | ∃ x ∈ RealCarrier K,
      IsolationScale n ≤ infDist x (RealCarrier K \ {x})} := by
  apply (exercise_13_14_3 n).mono
  rintro K ⟨x, hx, h⟩
  refine (p945_l23_iff n K).mpr ⟨x, hx, ?_⟩
  intro y hy hne
  exact h.trans (infDist_le_dist_of_mem (show y ∈ RealCarrier K \ {x} from ⟨hy, hne⟩))

abbrev FixedRealDistanceIsolationFamiliesAreNowhereDense := exercise_13_14_3_real

theorem p945_l24 : IsMeagre (⋃ n, FixedIsolationFamily n) :=
  isMeagre_iUnion fun n => (exercise_13_14_3 n).isMeagre

abbrev UnionOfFixedIsolationFamiliesIsMeagre := p945_l24

theorem p945_l26 :
    {K : ClosedUnitHyperspace | ∃ x, IsolatedIn x (RealCarrier K)} = ⋃ n, FixedIsolationFamily n := by
  ext K
  rw [mem_setOf_eq, mem_iUnion]
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨hx, n, hn⟩ := (p945_l20_corrected K x).mp h
    exact ⟨n, x, hx, hn⟩
  · rintro ⟨n, x, hx, hn⟩
    exact ⟨x, (p945_l20_corrected K x).mpr ⟨hx, n, hn⟩⟩

abbrev IsolationExceptionIsExactlyTheCountableUnion := p945_l26

theorem p945_l26_meagre :
    IsMeagre {K : ClosedUnitHyperspace | ∃ x, IsolatedIn x (RealCarrier K)} := by
  rw [p945_l26]
  exact p945_l24

abbrev ClosedUnitSetsWithIsolatedPointsAreMeagre := p945_l26_meagre

theorem p945_l19 :
    {K : ClosedUnitHyperspace | ∃ x, IsolatedIn x (RealCarrier K)} ∉
      residual ClosedUnitHyperspace := by
  obtain ⟨K, _⟩ := p945_l20_obstruction
  letI : Nonempty ClosedUnitHyperspace := ⟨K⟩
  exact fun h => not_isMeagre_of_mem_residual h p945_l26_meagre

abbrev HavingIsolatedPointsIsNotTypical := p945_l19

/-- Question 2, equation (48). -/
theorem p945_l28 :
    {K : ClosedUnitHyperspace | Preperfect (RealCarrier K)} ∈ residual ClosedUnitHyperspace := by
  have hB := p945_l26_meagre
  rw [IsMeagre] at hB
  refine Filter.mem_of_superset hB ?_
  intro K h x hx
  exact Classical.byContradiction fun hn => h ⟨x, hx, hn⟩

abbrev TypicallyClosedUnitSetsHaveNoIsolatedPoints := p945_l28

theorem theorem_13_121 :
    {K : ClosedUnitHyperspace | IsCantorSet (RealCarrier K)} ∈ residual ClosedUnitHyperspace := by
  refine Filter.mem_of_superset (Filter.inter_mem p945_l16 p945_l28) ?_
  rintro K ⟨hd, hp⟩
  obtain ⟨hn, hc, _⟩ := p944_l12_properties K
  exact (definition_13_120_iff _).mpr ⟨hn, hd, hc, hp⟩

abbrev TypicallyNonemptyClosedUnitSetsAreCantorSets := theorem_13_121

/-- The historical picture in the closing paragraph fails even for the
ternary set: no interval of positive length, not even a limit of isolated points. -/
theorem p946_l06 :
    ∃ K : ClosedUnitHyperspace, RealCarrier K = cantorSet ∧
      (∀ a b : ℝ, a < b → ¬ Icc a b ⊆ RealCarrier K) ∧
      closure {x | IsolatedIn x (RealCarrier K)} = ∅ := by
  obtain ⟨hn, hd, hc, hp⟩ := (definition_13_120_iff _).mp p943_l23.2
  obtain ⟨K, hK⟩ := (p944_l12_iff _).mpr ⟨hn, hc.isClosed, p943_l23.1⟩
  refine ⟨K, hK, ?_⟩
  rw [hK]
  constructor
  · intro a b hab h
    exact (Chapter06.p376_l15 _).mp hd a b hab
      (Ioo_subset_Icc_self.trans (h.trans subset_closure))
  · have he : {x | IsolatedIn x cantorSet} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hx.2 (hp x hx.1)
    rw [he, closure_empty]

abbrev TernarySetRefutesTheIntervalsAndIsolatedPointsPicture := p946_l06

theorem p946_l08 (E : Set ℝ) (hE : IsCantorSet E) (n : ℕ) :
    derivedSet^[n] E = E :=
  Function.iterate_fixed (perfect_iff_eq_derivedSet.mp hE.2.2.1).symm n

abbrev CantorSetsPersistThroughEveryFiniteDerivedSet := p946_l08

theorem p946_l09 : Dense {K : ClosedUnitHyperspace | IsCantorSet (RealCarrier K)} :=
  dense_of_mem_residual theorem_13_121

abbrev CantorSetsAreHausdorffDenseInTheUnitHyperspace := p946_l09

end Bruckner.ElementaryRealAnalysis.Chapter13
