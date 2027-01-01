import Wilansky.TopologyForAnalysis.Appendix.PlankChain

/-! The plank chain is a minimal T3 space, is not compact, and has two points
that no continuous real function separates. In a coarser T3 topology, a lost
neighborhood produces closed neighborhoods reaching the missing corner of some
plank. Regularity carries this across the edges to every plank, hence to both
endpoints. -/

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace OnePoint Chapter04 Chapter07 Chapter08 Chapter14
local notation "W" => CountableOrdinals
local instance : LocallyCompactSpace W := p339_l50.1
local instance : NoncompactSpace W := not_compactSpace_iff.mp p339_l50.2.2
local instance : Nonempty W := ⟨ordinalZero⟩

namespace PlankChain
open Chain

def TopFar (B : Set Plank) : Prop := ∀ a : W, ∃ x > a, atHeight x ∞ ∈ B
def RightFar (B : Set Plank) : Prop := ∀ n : ℕ, ∃ m ≥ n, rim m ∈ B

theorem columnTail {V : Set Plank} (o : IsOpen V) {n : ℕ} (hit : rim n ∈ V) :
    ∃ a : W, ∀ x > a, atHeight x n ∈ V := by
  have inside := (columnContinuous n).continuousAt.preimage_mem_nhds
    (o.mem_nhds (show column n ∞ ∈ V from hit))
  obtain ⟨K, ⟨_, compact⟩, outside⟩ :=
    hasBasis_coclosedCompact.mem_iff.mp (OnePoint.tendsto_coe_infty inside)
  obtain ⟨a, upper⟩ := problem_14_5_105 compact
  exact ⟨a, fun _ above => outside fun hit => above.not_ge (upper hit)⟩

theorem columnBound {V : Set Plank} (o : IsOpen V) :
    ∃ a : W, ∀ n : ℕ, rim n ∈ V → ∀ x > a, atHeight x n ∈ V := by
  have far (n : ℕ) : ∃ a : W, rim n ∈ V → ∀ x > a, atHeight x n ∈ V := by
    by_cases hit : rim n ∈ V
    · obtain ⟨a, h⟩ := columnTail o hit
      exact ⟨a, fun _ => h⟩
    · exact ⟨ordinalZero, fun w => (hit w).elim⟩
  choose bound large using far
  obtain ⟨a, upper, _⟩ := lemma_14_5_1 bound
  exact ⟨a, fun n hit x more => large n hit x ((upper (mem_range_self n)).trans_lt more)⟩

theorem rowLimit (x : W) : Tendsto (fun n : ℕ => atHeight x n) atTop (𝓝 (atHeight x ∞)) :=
  ((heightContinuous x).tendsto ∞).comp naturalEndpoint

theorem rightOfTop {O A : Set Plank} (o : IsOpen O) (c : IsClosed A) (small : O ⊆ A)
    (far : TopFar O) : RightFar A := by
  intro N
  by_contra none
  push Not at none
  obtain ⟨a, bound⟩ := columnBound c.isOpen_compl
  obtain ⟨x, more, hit⟩ := far a
  obtain ⟨n, late, inO⟩ := ((eventually_ge_atTop N).and
    ((rowLimit x).eventually (o.mem_nhds hit))).exists
  exact bound n (none n late) x more (small inO)

theorem topOfRight {O A : Set Plank} (o : IsOpen O) (c : IsClosed A) (small : O ⊆ A)
    (far : RightFar O) : TopFar A := by
  intro b
  obtain ⟨a, bound⟩ := columnBound o
  refine ⟨nextOrdinal (max a b), (le_max_right a b).trans_lt (belowNext _), ?_⟩
  refine c.mem_of_frequently_of_tendsto (frequently_atTop.mpr fun N => ?_) (rowLimit _)
  obtain ⟨m, late, hit⟩ := far N
  exact ⟨m, late, small (bound m hit _ ((le_max_left a b).trans_lt (belowNext _)))⟩

theorem cornerNeighborhood (N : ℕ) (a : W) :
    {p : ClosedPlank | (∀ n : ℕ, p.1 = n → N ≤ n) ∧ ∀ x : W, p.2 = x → a < x} ∈ 𝓝 MissingCorner := by
  have left : {q : OnePoint ℕ | ∀ n : ℕ, q = n → N ≤ n} ∈ 𝓝 (∞ : OnePoint ℕ) := by
    have closed : IsClosed (((↑) : ℕ → OnePoint ℕ) '' Iio N) :=
      ((finite_Iio N).isCompact.image OnePoint.continuous_coe).isClosed
    filter_upwards [closed.isOpen_compl.mem_nhds OnePoint.infty_notMem_image_coe] with q out n same
    by_contra low
    exact out ⟨n, not_le.mp low, same.symm⟩
  have up : {q : OnePoint W | ∀ x : W, q = x → a < x} ∈ 𝓝 (∞ : OnePoint W) := by
    have closed : IsClosed (((↑) : W → OnePoint W) '' Iic a) :=
      ((compactInitial a).image OnePoint.continuous_coe).isClosed
    filter_upwards [closed.isOpen_compl.mem_nhds OnePoint.infty_notMem_image_coe] with q out x same
    by_contra low
    exact out ⟨x, not_lt.mp low, same.symm⟩
  exact prod_mem_nhds left up

theorem cornerEdges {B : Set Plank} (c : IsClosed B)
    (reach : ∀ N ∈ 𝓝 MissingCorner, ∃ p ∈ B, p.val ∈ N) : TopFar B ∨ RightFar B := by
  by_contra none
  unfold TopFar RightFar at none
  push Not at none
  obtain ⟨⟨a, high⟩, N, late⟩ := none
  obtain ⟨b, bound⟩ := columnBound c.isOpen_compl
  obtain ⟨⟨⟨s, t⟩, member⟩, inB, first, second⟩ := reach _ (cornerNeighborhood N (max a b))
  induction t using OnePoint.rec with
  | infty =>
    induction s using OnePoint.rec with
    | infty => exact member rfl
    | coe n => exact late n (first n rfl) inB
  | coe x =>
    have more := second x rfl
    induction s using OnePoint.rec with
    | infty => exact high x ((le_max_left a b).trans_lt more) inB
    | coe n =>
      exact bound n (late n (first n rfl)) x ((le_max_right a b).trans_lt more) inB

/-- An ultrafilter without a limit reaches the missing corner of one plank. -/
theorem escaping (H : Ultrafilter Chain) (lost : ∀ x, ¬ (H : Filter Chain) ≤ 𝓝 x) :
    ∃ k : ℤ, ∀ S ∈ H, ∀ N ∈ 𝓝 MissingCorner, ∃ p, leaf k p ∈ S ∧ p.val ∈ N := by
  have someLeaf : ∃ k : ℤ, range (leaf k) ∈ H := by
    by_contra none
    push Not at none
    have away (n : ℕ) : (⋃ k ∈ Icc (-(n:ℤ)) n, range (leaf k))ᶜ ∈ H := by
      refine Ultrafilter.compl_mem_iff_notMem.mpr fun hit => ?_
      obtain ⟨k, _, h⟩ := (Ultrafilter.finite_biUnion_mem_iff (finite_Icc _ _)).mp hit
      exact none k h
    have far (n : ℕ) {j : ℤ} {p h} (out : mid j p h ∈ (⋃ k ∈ Icc (-(n:ℤ)) n, range (leaf k))ᶜ) :
        j / 2 < -(n:ℤ) ∨ (n:ℤ) < j / 2 := by
      by_contra w
      push Not at w
      exact out (mem_biUnion (show j / 2 ∈ Icc (-(n:ℤ)) n from w) ⟨p, (covered j p h).symm⟩)
    rcases H.mem_or_compl_mem (above 0) with side | side
    · refine lost hi fun S near => ?_
      obtain ⟨U, inside, o, hit⟩ := mem_nhds_iff.mp near
      obtain ⟨n, tail⟩ := o.2.1 hit
      filter_upwards [side, away n.natAbs] with x up out
      refine inside ?_
      rcases up with rfl | ⟨j, p, h, rfl, le⟩
      · exact hit
      · exact tail j p h (by have := far _ out; omega)
    · refine lost lo fun S near => ?_
      obtain ⟨U, inside, o, hit⟩ := mem_nhds_iff.mp near
      obtain ⟨n, tail⟩ := o.2.2 hit
      filter_upwards [side, away n.natAbs] with x up out
      refine inside ?_
      cases x with
      | lo => exact hit
      | hi => exact (up (hi_above 0)).elim
      | mid j p h =>
        have := far _ out
        have : ¬ 0 ≤ j := fun w => up (mid_above.mpr w)
        exact tail j p h (by omega)
  obtain ⟨k, inLeaf⟩ := someLeaf
  refine ⟨k, fun S inS N near => ?_⟩
  let J := Ultrafilter.ofComapInfPrincipal (s := univ) (m := leaf k) (by rwa [image_univ])
  have same : J.map (leaf k) = H := Ultrafilter.ofComapInfPrincipal_eq_of_map _
  haveI : CompactSpace ClosedPlank := p342_l33.1
  obtain ⟨q, _, limit⟩ := isCompact_univ.ultrafilter_le_nhds (J.map Subtype.val) (by simp)
  have corner : q = MissingCorner := by
    by_contra other
    refine lost (leaf k ⟨q, other⟩) ?_
    rw [← same]
    have inside : (J : Filter Plank) ≤ 𝓝 ⟨q, other⟩ := by
      rw [nhds_subtype]
      exact map_le_iff_le_comap.mp limit
    exact (map_mono inside).trans (leafContinuous k).continuousAt
  subst q
  have first : leaf k ⁻¹' S ∈ J := by rw [← same] at inS; exact inS
  obtain ⟨p, a, b⟩ := J.nonempty_of_mem (inter_mem first (limit near))
  exact ⟨p, a, b⟩

/-- The coarser topology is bundled so that it is not found as the default instance. -/
private theorem minimalBundled (r : {s : TopologicalSpace Chain // instTopologicalSpaceChain ≤ s})
    (separated : @T3Space Chain r.1) : r.1 = instTopologicalSpaceChain := by
  have coarser := r.2
  refine le_antisymm (le_of_nhds_le_nhds fun x => ?_) coarser
  by_contra lost
  obtain ⟨U, near, missing⟩ := Filter.not_le.mp lost
  have weaker (y : Chain) : 𝓝 y ≤ @nhds _ r.1 y := nhds_mono coarser
  have closedIn {C : Set Chain} (c : @IsClosed _ r.1 C) : IsClosed C := c.mono coarser
  have openIn {O : Set Chain} (o : @IsOpen _ r.1 O) : IsOpen O := coarser O o
  haveI proper : (@nhds _ r.1 x ⊓ 𝓟 Uᶜ).NeBot := by
    rw [inf_principal_neBot_iff]
    intro V hV
    by_contra none
    refine missing (mem_of_superset hV fun y hy => by_contra fun out => none ⟨y, hy, out⟩)
  let H := Ultrafilter.of (@nhds _ r.1 x ⊓ 𝓟 Uᶜ)
  have below : (H : Filter Chain) ≤ @nhds _ r.1 x ⊓ 𝓟 Uᶜ := Ultrafilter.of_le _
  have unique {y z : Chain} (F : Filter Chain) [F.NeBot] (a : F ≤ @nhds _ r.1 y)
      (b : F ≤ @nhds _ r.1 z) : y = z := by
    letI := r.1
    haveI := separated
    exact tendsto_nhds_unique (f := id) a b
  obtain ⟨k, corner⟩ := escaping H fun y limit => by
    have same := unique H (limit.trans (weaker y)) (below.trans inf_le_left)
    subst y
    obtain ⟨z, a, b⟩ := H.nonempty_of_mem
      (inter_mem (limit near) (below.trans inf_le_right (mem_principal_self _)))
    exact b a
  -- A smaller closed neighborhood together with its interior.
  have shrink (A : Set Chain) (hA : A ∈ @nhds _ r.1 x) : ∃ C O : Set Chain,
      C ∈ @nhds _ r.1 x ∧ O ∈ @nhds _ r.1 x ∧ IsClosed C ∧ IsOpen O ∧ O ⊆ C ∧ C ⊆ A := by
    letI := r.1
    haveI := separated
    obtain ⟨C, hC, c, small⟩ := exists_mem_nhds_isClosed_subset hA
    exact ⟨C, interior C, hC, interior_mem_nhds.mpr hC, closedIn c, openIn isOpen_interior,
      interior_subset, small⟩
  let Top (k : ℤ) := ∀ A ∈ @nhds _ r.1 x, TopFar (leaf k ⁻¹' A)
  let Right (k : ℤ) := ∀ A ∈ @nhds _ r.1 x, RightFar (leaf k ⁻¹' A)
  have cross (k : ℤ) : Top k ↔ Right k := by
    constructor <;> intro far A hA <;> obtain ⟨C, O, hC, hO, c, o, sub, small⟩ := shrink A hA
    · intro n
      obtain ⟨m, late, hit⟩ := rightOfTop (o.preimage (leafContinuous k))
        (c.preimage (leafContinuous k)) (preimage_mono sub) (far O hO) n
      exact ⟨m, late, small hit⟩
    · intro a
      obtain ⟨m, late, hit⟩ := topOfRight (o.preimage (leafContinuous k))
        (c.preimage (leafContinuous k)) (preimage_mono sub) (far O hO) a
      exact ⟨m, late, small hit⟩
  have start : Top k := by
    intro A hA
    obtain ⟨C, O, hC, hO, c, o, sub, small⟩ := shrink A hA
    obtain ⟨C', O', hC', hO', c', o', sub', small'⟩ := shrink O hO
    have edges := cornerEdges (c'.preimage (leafContinuous k))
      (fun N near => corner C' (below.trans inf_le_left hC') N near)
    intro a
    rcases edges with far | far
    · obtain ⟨y, more, hit⟩ := far a
      exact ⟨y, more, small (sub (small' hit))⟩
    · have wide : RightFar (leaf k ⁻¹' O) := fun n =>
        let ⟨m, late, hit⟩ := far n
        ⟨m, late, small' hit⟩
      obtain ⟨y, more, hit⟩ := topOfRight (o.preimage (leafContinuous k))
        (c.preimage (leafContinuous k)) (preimage_mono sub) wide a
      exact ⟨y, more, small hit⟩
  have step (i : ℤ) : Top i ↔ Top (i + 1) := by
    rcases Int.emod_two_eq_zero_or_one i with even | odd
    · have same (a : W) : leaf i (atHeight a ∞) = leaf (i + 1) (atHeight a ∞) :=
        congrFun (topShared even) a
      simp only [Top, TopFar, mem_preimage, same]
    · have same (n : ℕ) : leaf i (rim n) = leaf (i + 1) (rim n) := congrFun (rightShared odd) n
      rw [cross, cross]
      simp only [Right, RightFar, mem_preimage, same]
  have all (i : ℤ) : Top i := by
    induction i using Int.inductionOn' (b := k) with
    | zero => exact start
    | succ i _ h => exact (step i).mp h
    | pred i _ h => exact (step (i - 1)).mpr (by simpa using h)
  have endpoint (e : Chain) (tails : ∀ S ∈ 𝓝 e, ∃ i : ℤ, range (leaf i) ⊆ S) : x = e := by
    by_contra other
    letI := r.1
    haveI := separated
    obtain ⟨A, hA, B, hB, apart⟩ := (disjoint_nhds_nhds.mpr other).exists_mem_filter_basis
      (𝓝 x).basis_sets (𝓝 e).basis_sets
    obtain ⟨i, inside⟩ := tails B (weaker e hB)
    obtain ⟨y, _, hit⟩ := all i A hA ordinalZero
    exact disjoint_left.mp apart hit (inside (mem_range_self _))
  have top := endpoint hi fun S near => by
    obtain ⟨U, inside, o, hit⟩ := mem_nhds_iff.mp near
    obtain ⟨n, tail⟩ := o.2.1 hit
    refine ⟨|n| + 1, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact inside (tail _ _ _ (by have := (indexRange (|n| + 1) p).1; have := le_abs_self n; have := abs_nonneg n; omega))
  have bottom := endpoint lo fun S near => by
    obtain ⟨U, inside, o, hit⟩ := mem_nhds_iff.mp near
    obtain ⟨n, tail⟩ := o.2.2 hit
    refine ⟨-|n| - 1, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact inside (tail _ _ _ (by have := (indexRange (-|n| - 1) p).2; have := neg_abs_le n; have := abs_nonneg n; omega))
  exact Chain.noConfusion (top.symm.trans bottom)

theorem minimal (s : TopologicalSpace Chain) (coarser : instTopologicalSpaceChain ≤ s)
    (separated : @T3Space Chain s) : s = instTopologicalSpaceChain :=
  minimalBundled ⟨s, coarser⟩ separated

theorem unseparated (f : Chain → ℝ) (continuous : Continuous f) : f hi = f lo := by
  have extend (k : ℤ) : ∃ c : ℝ, Tendsto (fun a : W => f (leaf k (atHeight a ∞)))
      (coclosedCompact W) (𝓝 c) ∧ Tendsto (fun n : ℕ => f (leaf k (rim n))) atTop (𝓝 c) := by
    obtain ⟨g, same⟩ := p342_l38 ⟨f ∘ leaf k, continuous.comp (leafContinuous k)⟩
    have agree (p : Plank) : g p.val = f (leaf k p) := congrFun same p
    refine ⟨g MissingCorner, ?_, ?_⟩
    · have := (g.continuous.tendsto MissingCorner).comp
        (tendsto_const_nhds.prodMk_nhds OnePoint.tendsto_coe_infty :
          Tendsto (fun a : W => ((∞ : OnePoint ℕ), (a : OnePoint W))) (coclosedCompact W) _)
      exact this.congr fun a => agree (atHeight a ∞)
    · exact ((g.continuous.tendsto MissingCorner).comp problem_14_6_1.2).congr fun n => agree (rim n)
  choose c topLimit rightLimit using extend
  haveI : (coclosedCompact W).NeBot := by infer_instance
  have step (i : ℤ) : c i = c (i + 1) := by
    rcases Int.emod_two_eq_zero_or_one i with even | odd
    · refine tendsto_nhds_unique (topLimit i) ((topLimit (i + 1)).congr fun a => ?_)
      exact congrArg f (congrFun (topShared even) a).symm
    · refine tendsto_nhds_unique (rightLimit i) ((rightLimit (i + 1)).congr fun n => ?_)
      exact congrArg f (congrFun (rightShared odd) n).symm
  have all (i : ℤ) : c i = c 0 := by
    induction i using Int.inductionOn' (b := 0) with
    | zero => rfl
    | succ i _ h => exact (step i).symm.trans h
    | pred i _ h => exact (step (i - 1)).trans (by simpa using h)
  have value (e : Chain) (tails : ∀ S ∈ 𝓝 e, ∃ i : ℤ, range (leaf i) ⊆ S) : f e = c 0 := by
    by_contra other
    obtain ⟨A, hA, B, hB, apart⟩ := (disjoint_nhds_nhds.mpr other).exists_mem_filter_basis
      (𝓝 (f e)).basis_sets (𝓝 (c 0)).basis_sets
    obtain ⟨i, inside⟩ := tails _ (continuous.continuousAt hA)
    obtain ⟨n, hit⟩ := ((rightLimit i).eventually (all i ▸ hB)).exists
    exact disjoint_left.mp apart (inside (mem_range_self _)) hit
  refine (value hi fun S near => ?_).trans (value lo fun S near => ?_).symm
  · obtain ⟨U, inside, o, hit⟩ := mem_nhds_iff.mp near
    obtain ⟨n, tail⟩ := o.2.1 hit
    refine ⟨|n| + 1, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact inside (tail _ _ _ (by have := (indexRange (|n| + 1) p).1; have := le_abs_self n; have := abs_nonneg n; omega))
  · obtain ⟨U, inside, o, hit⟩ := mem_nhds_iff.mp near
    obtain ⟨n, tail⟩ := o.2.2 hit
    refine ⟨-|n| - 1, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact inside (tail _ _ _ (by have := (indexRange (-|n| - 1) p).2; have := neg_abs_le n; have := abs_nonneg n; omega))

theorem notCompletelyRegular : ¬ CompletelyRegularSpace Chain := by
  intro regular
  obtain ⟨f, continuous, zero, one⟩ := regular.completely_regular hi {lo} isClosed_singleton
    (by rintro ⟨⟩)
  have same := unseparated (fun x => (f x : ℝ)) (continuous_subtype_val.comp continuous)
  have := one (mem_singleton lo)
  simp [zero, this] at same

end PlankChain

-- Supplied witness for Table 3 (printed p. 334, PDF 354:118).
theorem p354_l118 : ∃ (X : Type 1) (t : TopologicalSpace X), @T3Space X t ∧
    (∀ s : TopologicalSpace X, t ≤ s → @T3Space X s → s = t) ∧ ¬ @CompactSpace X t := by
  refine ⟨PlankChain.Chain, inferInstance, inferInstance, PlankChain.minimal, fun compact => ?_⟩
  haveI : CompactSpace PlankChain.Chain := compact
  exact PlankChain.notCompletelyRegular inferInstance
abbrev MinimalTThreeNotCompact := p354_l118

-- Supplied witness for Table 37 (printed p. 362, PDF 382:71).
theorem p382_l71 : ∃ (X : Type 1) (t : TopologicalSpace X), @T3Space X t ∧
    (∀ s : TopologicalSpace X, t ≤ s → @T3Space X s → s = t) ∧ ¬ @T35Space X t :=
  ⟨PlankChain.Chain, inferInstance, inferInstance, PlankChain.minimal,
    fun _ => PlankChain.notCompletelyRegular inferInstance⟩
abbrev MinimalTThreeNotTychonoff := p382_l71

end Wilansky.TopologyForAnalysis.Appendix
