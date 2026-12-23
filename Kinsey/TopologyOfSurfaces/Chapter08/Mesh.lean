import Kinsey.TopologyOfSurfaces.Chapter08.Subdivision
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Set Chapter07
open scoped Classical
noncomputable section
variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Frame X}

abbrev definition_8_9_a (s : Set E) := Metric.diam (convexHull ℝ s)
abbrev SimplexDiameter := @definition_8_9_a

theorem p183_l22 (s : Finset E) (h : s.Nonempty) :
    ∃ u ∈ s, ∃ v ∈ s, SimplexDiameter (s : Set E) = dist u v := by
  obtain ⟨⟨u,v⟩,huv,he⟩ := (s ×ˢ s).exists_max_image (fun p => dist p.1 p.2) (h.product h)
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
  refine ⟨u,hu,v,hv,?_⟩
  rw [SimplexDiameter,definition_8_9_a,convexHull_diam]
  exact le_antisymm (Metric.diam_le_of_forall_dist_le dist_nonneg
    (fun a ha b hb => he (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩)))
    (Metric.dist_le_diam_of_mem s.finite_toSet.isBounded hu hv)
abbrev LongestSideAttained := @p183_l22

def definition_8_9_b (K : Frame X) (p : K.V → E) :=
  sSup (insert (0 : ℝ) (range fun s : K.Tile => SimplexDiameter (p '' (s.val : Set K.V))))
abbrev Mesh := @definition_8_9_b

namespace Frame
variable (p : K.V → E)

lemma mesh_nn : 0 ≤ Mesh K p :=
  le_csSup ((finite_range _).insert _).bddAbove (mem_insert _ _)

lemma mesh_le {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ∀ i ∈ K.active x, ∀ j ∈ K.active x, dist (p i) (p j) ≤ r) :
    Mesh K p ≤ r := by
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl|⟨⟨s,x,rfl⟩,rfl⟩)
  · exact hr
  change Metric.diam (convexHull ℝ (p '' (K.active x : Set K.V))) ≤ r
  rw [convexHull_diam]
  apply Metric.diam_le_of_forall_dist_le hr
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  exact h x i hi j hj

lemma pair_le {x : X} {i j : K.V} (hi : i ∈ K.active x) (hj : j ∈ K.active x) :
    dist (p i) (p j) ≤ Mesh K p := by
  let s : K.Tile := ⟨K.active x,x,rfl⟩
  refine le_trans ?_ (le_csSup ((finite_range (fun t : K.Tile =>
    SimplexDiameter (p '' (t.val : Set K.V)))).insert 0).bddAbove
    (mem_insert_of_mem _ (mem_range_self s)))
  rw [SimplexDiameter,definition_8_9_a,convexHull_diam]
  exact Metric.dist_le_diam_of_mem ((s.val.finite_toSet.image p).isBounded)
    (mem_image_of_mem p hi) (mem_image_of_mem p hj)

def point (x : X) : E := ∑ i, K.w x i • p i
def center (s : K.Tile) : E := (s.val.card : ℝ)⁻¹ • ∑ i ∈ s.val, p i

lemma center_sum (s : K.Tile) : (s.val.card : ℝ) • center p s = ∑ i ∈ s.val, p i := by
  rw [center,smul_smul,mul_inv_cancel₀ (size_pos s).ne',one_smul]

lemma affine (x : X) : point (K := K.sd) (center p) x = point p x := by
  unfold point
  calc
    _ = ∑ s : K.Tile, ∑ i, share (K.weights x) s i • p i := by
      apply Finset.sum_congr rfl
      intro s _
      change K.weights x s • center p s = _
      simp only [share,ite_smul,zero_smul,← Finset.sum_filter]
      rw [show Finset.univ.filter (fun i => i ∈ s.val) = s.val by ext; simp,
        ← Finset.smul_sum,center,smul_smul,div_eq_mul_inv]
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul,recover]

lemma point_vertex (i : K.V) : point p (K.support.vertex i) = p i := by
  have e : K.active (K.support.vertex i) = {i} := (K.singleton i).choose_spec
  simp [point,K.delta e,ite_smul]

lemma point_close {x : X} {i : K.V} (hi : i ∈ K.active x) :
    dist (point p x) (p i) ≤ Mesh K p := by
  have eq : point p x - p i = ∑ j, K.w x j • (p j - p i) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,K.total,one_smul,point]
  rw [dist_eq_norm,eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, K.w x j * Mesh K p := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Real.norm_of_nonneg (K.nn _ _),← dist_eq_norm]
      by_cases h : 0 < K.w x j
      · exact mul_le_mul_of_nonneg_left (pair_le p ((K.mem_active _ _).mpr h) hi) h.le
      · simp [le_antisymm (le_of_not_gt h) (K.nn x j)]
    _ = _ := by rw [← Finset.sum_mul,K.total,one_mul]

def dimLE (K : Frame X) (n : ℕ) := ∀ x, (K.active x).card ≤ n+1

lemma nextDim {n : ℕ} (h : K.dimLE n) : K.sd.dimLE n := by
  intro x
  suffices (K.sd.active x).card ≤ (Finset.range (n+1)).card by simpa using this
  apply Finset.card_le_card_of_injOn (fun s : K.Tile => s.val.card - 1)
  · intro s hs
    have a := (Finset.card_le_card (oldFace (K := K) (x := x) (s := s) hs)).trans (h x)
    apply Finset.mem_range.mpr
    change s.val.card - 1 < n+1
    omega
  · intro s hs t ht he
    have a := Finset.card_pos.mpr (tile_live (K := K) s)
    have b := Finset.card_pos.mpr (tile_live (K := K) t)
    change s.val.card - 1 = t.val.card - 1 at he
    apply Subtype.ext
    rcases flag (K := K) (x := x) (s := s) (t := t) hs ht with e|e
    · exact Finset.eq_of_subset_of_card_le e (by omega)
    · exact (Finset.eq_of_subset_of_card_le e (by omega)).symm

def ratio (n : ℕ) : ℝ := n / ((n : ℝ)+1)

lemma ratio_nn (n) : 0 ≤ ratio n := by unfold ratio; positivity
lemma ratio_lt (n) : ratio n < 1 := (div_lt_one (by positivity : 0 < (n : ℝ)+1)).mpr
  (lt_add_one _)

lemma nestedBound {n : ℕ} (h : K.dimLE n) {x : X} {s t : K.Tile}
    (hs : s ∈ K.sd.active x) (ht : t ∈ K.sd.active x) (sub : s.val ⊆ t.val) :
    dist (center p t) (center p s) ≤ ratio n * Mesh K p := by
  have bound (i) (hi : i ∈ t.val) : ‖p i - center p s‖ ≤ Mesh K p := by
    rw [← dist_eq_norm,dist_comm,← point_vertex (K := K.sd) (center p) s,affine]
    let y := K.sd.support.vertex s
    have eq : K.active y = s.val := by
      have hy : K.sd.active y = {s} := (K.sd.singleton s).choose_spec
      have activeAtVertex : s ∈ K.sd.active y := by
        rw [hy]
        exact Finset.mem_singleton_self s
      refine Finset.Subset.antisymm ?_ (oldFace (K := K) (x := y) (s := s) activeAtVertex)
      intro j hj
      obtain ⟨r,hr,he,hc⟩ := reaches ((K.mem_active _ _).mp hj)
      have hr' : r ∈ K.sd.active y := (in_sd _ _).mpr ((gap_pos _ _).mpr (by rwa [he]))
      have e := Finset.mem_singleton.mp (hy ▸ hr')
      exact e ▸ (hr j).mpr le_rfl
    have hc : point p y - p i = ∑ j, K.w y j • (p j - p i) := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,K.total,one_smul,point]
    rw [dist_eq_norm,hc]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j, K.w y j * Mesh K p := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul,Real.norm_of_nonneg (K.nn _ _),← dist_eq_norm]
        by_cases hj : 0 < K.w y j
        · have hjs : j ∈ s.val := eq ▸ (K.mem_active _ _).mpr hj
          exact mul_le_mul_of_nonneg_left (pair_le p (oldFace ht (sub hjs)) (oldFace ht hi)) hj.le
        · simp [le_antisymm (le_of_not_gt hj) (K.nn _ _)]
      _ = _ := by rw [← Finset.sum_mul,K.total,one_mul]
  let f := fun i => p i - center p s
  have sum (r : K.Tile) : ∑ i ∈ r.val, f i =
      (r.val.card : ℝ) • (center p r - center p s) := by
    rw [smul_sub,center_sum]
    simp only [f,Finset.sum_sub_distrib,Finset.sum_const,Nat.cast_smul_eq_nsmul]
  have eq : ∑ i ∈ t.val \ s.val, f i = (t.val.card : ℝ) • (center p t - center p s) := by
    rw [Finset.sum_sdiff_eq_sub sub,sum t,sum s,sub_self,smul_zero,sub_zero]
  have q : ((t.val \ s.val).card : ℝ) ≤ (t.val.card : ℝ) * ratio n := by
    have a := Finset.card_pos.mpr (tile_live s)
    have b := (Finset.card_le_card (oldFace ht)).trans (h x)
    have c := Finset.card_sdiff_add_card_eq_card sub
    have e : (↑(t.val \ s.val).card : ℝ) + 1 ≤ t.val.card := by exact_mod_cast (by omega :
      (t.val \ s.val).card + 1 ≤ t.val.card)
    have d : (t.val.card : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast b
    rw [ratio,← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [dist_eq_norm,← mul_le_mul_iff_right₀ (size_pos t)]
  have en := congrArg norm eq
  rw [norm_smul,Real.norm_of_nonneg (size_pos t).le] at en
  rw [← en]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ t.val \ s.val, Mesh K p :=
      Finset.sum_le_sum fun i hi => bound i (Finset.mem_sdiff.mp hi).1
    _ = ((t.val \ s.val).card : ℝ) * Mesh K p := by simp
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right q (mesh_nn _)

end Frame

open Frame

theorem p183_l22_mesh [Nonempty X] (p : K.V → E) :
    ∃ s : K.Tile, Mesh K p = SimplexDiameter (p '' (s.val : Set K.V)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let d := fun t : K.Tile => SimplexDiameter (p '' (t.val : Set K.V))
  let t : K.Tile := ⟨K.active x,x,rfl⟩
  obtain ⟨s,_,hs⟩ := Finset.univ.exists_max_image d ⟨t,Finset.mem_univ t⟩
  refine ⟨s,le_antisymm (csSup_le (insert_nonempty _ _) ?_)
    (le_csSup ((finite_range d).insert 0).bddAbove (mem_insert_of_mem _ (mem_range_self s)))⟩
  rintro _ (rfl|⟨u,rfl⟩)
  · exact Metric.diam_nonneg
  · exact hs u (Finset.mem_univ u)
abbrev MeshAttainedOnASimplex := @p183_l22_mesh

theorem lemma_8_10 (p : K.V → E) (n : ℕ) (h : K.dimLE n) :
    Mesh K.sd (center p) ≤ ratio n * Mesh K p := by
  apply mesh_le _ (mul_nonneg (ratio_nn n) (mesh_nn p))
  intro x s hs t ht
  rcases flag (K := K) (s := s) (t := t) (x := x) hs ht with e|e
  · rw [dist_comm]; exact nestedBound p h hs ht e
  · exact nestedBound p h ht hs e
abbrev BarycentricContraction := @lemma_8_10

end
end Kinsey.TopologyOfSurfaces.Chapter08
