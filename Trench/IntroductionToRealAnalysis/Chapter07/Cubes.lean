import Trench.IntroductionToRealAnalysis.Chapter07.Jordan
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Set Metric MeasureTheory Lebl.BasicAnalysis2.Chapter10
open scoped Classical ENNReal
variable {ι : Type} [Fintype ι] {s u : Set (X ι)} {r ρ : ℝ}

def tile (r : ℝ) (i : ι → ℤ) :=
  Icc (fun j => (i j : ℝ)*r) (fun j => ((i j : ℝ)+1)*r)

theorem p498_l03_corrected {i : ι → ℤ} (p : 0 < ρ) (h : r < ρ)
    (m : (s ∩ tile r i).Nonempty) : tile r i ⊆ thickening ρ s := by
  obtain ⟨x,hx,a,b⟩ := m
  intro y hy
  apply mem_thickening_iff.mpr
  refine ⟨x,hx,(dist_pi_lt_iff p).mpr fun j => ?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [a j,b j,hy.1 j,hy.2 j]

theorem p498_l03_counterexample :
    let K := ({0} : Set (X (Fin 1)))
    let C := tile (1/2) (fun _ : Fin 1 => 0)
    Small K ∧ (K ∩ C).Nonempty ∧ C ⊆ thickening 1 K ∧ ¬ C ⊆ K := by
  intro K C
  have m : (K ∩ C).Nonempty := ⟨0,rfl,by norm_num [C,tile,Pi.le_def]⟩
  refine ⟨example_7_1_3 (finite_singleton _),m,p498_l03_corrected one_pos (by norm_num) m,?_⟩
  intro h
  have e : (fun _ : Fin 1 => (1/2:ℝ)) = (0 : X (Fin 1)) :=
    h (by norm_num [C,tile,Pi.le_def])
  have z := congrFun e 0
  norm_num at z

lemma tileContact (p : 0 < r) {i k : ι → ℤ} (ne : i ≠ k) :
    AEDisjoint volume (tile r i) (tile r k) := by
  obtain ⟨j,h⟩ := Function.ne_iff.mp ne
  have aux (a b : ι → ℤ) (q : a j < b j) : volume (tile r a ∩ tile r b) = 0 := by
    apply measure_mono_null _ (Measure.pi_hyperplane (fun _ : ι => volume) j ((b j : ℝ)*r))
    intro x hx
    have l : (a j : ℝ)+1 ≤ (b j : ℝ) := by exact_mod_cast Int.add_one_le_of_lt q
    exact ((hx.1.2 j).trans (mul_le_mul_of_nonneg_right l p.le)).antisymm (hx.2.1 j)
  rcases lt_or_gt_of_ne h with v|v
  · exact aux i k v
  exact (show AEDisjoint volume (tile r k) (tile r i) from aux k i v).symm

lemma tilesInside (c : IsCompact (closure s)) (o : IsOpen u) (m : closure s ⊆ u) (h : 0 < ρ) :
    ∃ (r : ℝ) (F : Finset (ι → ℤ)), 0 < r ∧ r < ρ ∧ s ⊆ ⋃ i ∈ F, tile r i ∧
      ∀ i ∈ F, (s ∩ tile r i).Nonempty ∧ tile r i ⊆ u := by
  obtain ⟨δ,d,b⟩ := c.exists_thickening_subset_open o m
  obtain ⟨r,p,l⟩ := exists_between (lt_min d h)
  let ix := fun x : X ι => fun j => ⌊x j/r⌋
  choose a ha using fun j : ι => (c.image (continuous_apply j)).bddBelow
  choose z hz using fun j : ι => (c.image (continuous_apply j)).bddAbove
  let J := fun j => Icc (ix a j) (ix z j)
  haveI : ∀ j, Fintype ↥(J j) := fun j => (Set.finite_Icc _ _).fintype
  have fin : (ix '' s).Finite := by
    apply (Set.finite_range (fun v : ∀ j, ↥(J j) => fun j => (v j).val)).subset
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨fun j => ⟨ix x j,Int.floor_mono (div_le_div_of_nonneg_right
      (ha j ⟨x,subset_closure hx,rfl⟩) p.le),Int.floor_mono (div_le_div_of_nonneg_right
      (hz j ⟨x,subset_closure hx,rfl⟩) p.le)⟩,rfl⟩
  have mem (x : X ι) : x ∈ tile r (ix x) :=
    ⟨fun j => (le_div_iff₀ p).mp (Int.floor_le _),
      fun j => ((div_lt_iff₀ p).mp (Int.lt_floor_add_one _)).le⟩
  refine ⟨r,fin.toFinset,p,(lt_min_iff.mp l).2,fun x hx => mem_iUnion₂.mpr
    ⟨ix x,fin.mem_toFinset.mpr ⟨x,hx,rfl⟩,mem x⟩,?_⟩
  intro i hi
  obtain ⟨x,hx,rfl⟩ := fin.mem_toFinset.mp hi
  exact ⟨⟨x,hx,mem x⟩,(p498_l03_corrected d (lt_min_iff.mp l).1
    (show (closure s ∩ tile r (ix x)).Nonempty from ⟨x,subset_closure hx,mem x⟩)).trans b⟩

theorem lemma_7_3_3 (z : Small s) (h : 0 < ρ) {ε : ℝ≥0∞} (e : 0 < ε) :
    ∃ (r : ℝ) (F : Finset (ι → ℤ)), 0 < r ∧ r < ρ ∧ s ⊆ ⋃ i ∈ F, tile r i ∧
      (∀ i ∈ F, (s ∩ tile r i).Nonempty) ∧ ∑ i ∈ F, volume (tile r i) < ε := by
  obtain ⟨U,k,o,v⟩ := (closure s).exists_isOpen_lt_of_lt ε (z.data.2.trans_lt e)
  obtain ⟨r,F,p,l,m,a⟩ := tilesInside z.data.1.isCompact_closure o k h
  refine ⟨r,F,p,l,m,fun i hi => (a i hi).1,?_⟩
  rw [← measure_biUnion_finset₀ (s := F) (f := tile r)
    (fun _ _ _ _ ne => tileContact p ne) (fun _ _ => measurableSet_Icc.nullMeasurableSet)]
  exact (measure_mono (iUnion₂_subset fun i hi => (a i hi).2)).trans_lt v

theorem lemma_7_3_12 (j : Jordan s) (h : 0 < ρ) {ε : ℝ≥0∞} (e : 0 < ε) :
    ∃ (r : ℝ) (F : Finset (ι → ℤ)), 0 < r ∧ r < ρ ∧ (∀ i ∈ F, tile r i ⊆ s) ∧
      (F : Set (ι → ℤ)).PairwiseDisjoint (fun i => interior (tile r i)) ∧
      volume s ≤ (∑ i ∈ F, volume (tile r i)) + ε := by
  have v := measure_congr (interior_ae_eq_of_null_frontier (nullBoundary j))
  have w : volume (interior s) ≠ ∞ := measure_ne_top_of_subset (interior_subset.trans subset_closure)
    (boundedJordan j).isCompact_closure.measure_lt_top.ne
  obtain ⟨K,m,c,k⟩ := isOpen_interior.measurableSet.exists_isCompact_lt_add w e.ne'
  obtain ⟨r,F,p,l,u,a⟩ := tilesInside (s := K) (by rwa [c.isClosed.closure_eq])
    isOpen_interior (by rwa [c.isClosed.closure_eq]) h
  refine ⟨r,F,p,l,fun i hi => (a i hi).2.trans interior_subset,?_,?_⟩
  · intro i _ t _ ne
    change Disjoint (interior (tile r i)) (interior (tile r t))
    rw [disjoint_iff_inter_eq_empty]
    by_contra g
    exact (isOpen_interior.inter isOpen_interior).measure_ne_zero volume
      (nonempty_iff_ne_empty.mpr g) (measure_mono_null
        (inter_subset_inter interior_subset interior_subset) (tileContact p ne))
  rw [← v]
  exact k.le.trans (add_le_add ((measure_mono u).trans (measure_biUnion_finset_le _ _)) le_rfl)

abbrev FineMeetingCubeCover := @lemma_7_3_3 -- 496:48-497:21
abbrev MeetingCubeInNeighborhood := @p498_l03_corrected -- 497:53-498:4
abbrev MeetingDoesNotImplyContainment := @p498_l03_counterexample -- 497:53-498:4
abbrev DisjointInnerCubeApproximation := @lemma_7_3_12 -- 508:37-66
end Trench.IntroductionToRealAnalysis.Chapter07
