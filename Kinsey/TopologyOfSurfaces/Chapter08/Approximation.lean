import Kinsey.TopologyOfSurfaces.Chapter08.Mesh

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Set Chapter07 Frame Filter
open scoped Topology
noncomputable section
variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Frame X}

def Frame.iter (K : Frame X) : ℕ → Frame X
  | 0 => K
  | j+1 => (K.iter j).sd

theorem p184_l15 (p : K.V → E) {n : ℕ} (h : K.dimLE n) (k : ℕ) :
    (K.iter k).dimLE n ∧ ∃ q : (K.iter k).V → E,
      (∀ x, point q x = point p x) ∧ Mesh (K.iter k) q ≤ ratio n ^ k * Mesh K p := by
  induction k with
  | zero => exact ⟨h,p,fun _ => rfl,by simp [Frame.iter]⟩
  | succ k ih =>
    obtain ⟨a,q,b,e⟩ := ih
    refine ⟨nextDim a,center q,fun x => (affine q x).trans (b x),?_⟩
    rw [pow_succ',mul_assoc]
    exact (lemma_8_10 q n a).trans (mul_le_mul_of_nonneg_left e (ratio_nn n))
abbrev IteratedMeshEstimate := @p184_l15

theorem p184_l16 (n : ℕ) (r : ℝ) :
    Tendsto (fun k : ℕ => ratio n ^ k * r) atTop (𝓝 0) := by
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nn n) (ratio_lt n)).mul_const r
abbrev GeometricMeshLimit := p184_l16

lemma standardPoint (K : Frame X) (x : X) :
    point (K := K) (fun i => K.w (K.support.vertex i)) x = K.w x := by
  classical
  funext j
  have h (i : K.V) : K.w (K.support.vertex i) j = if j = i then 1 else 0 :=
    K.delta (K.singleton i).choose_spec j
  simp [point,Finset.sum_apply,h,mul_ite]

theorem p184_l17 [CompactSpace X] (K : Frame X) {I : Type} (c : I → Set X)
    (hc : ∀ i, IsOpen (c i)) (cover : ∀ x, ∃ i, x ∈ c i) :
    ∃ k, ∀ v, ∃ i, Star (K.iter k).support v ⊆ c i := by
  let U := fun i => (K.w '' (c i)ᶜ)ᶜ
  have hw : Continuous K.w := continuous_pi K.cont
  have ho (i) : IsOpen (U i) :=
    (((hc i).isClosed_compl.isCompact.image hw).isClosed).isOpen_compl
  have cov : range K.w ⊆ ⋃ i, U i := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := cover x
    refine mem_iUnion.mpr ⟨i,?_⟩
    rintro ⟨y,hy,e⟩
    exact hy ((K.inj e).symm ▸ hi)
  obtain ⟨δ,hδ,ball⟩ := lebesgue_number_lemma_of_metric (isCompact_range hw) ho cov
  let p := fun i => K.w (K.support.vertex i)
  let n := Fintype.card K.V
  have dim : K.dimLE n := fun x => (Finset.card_le_univ _).trans (Nat.le_succ _)
  obtain ⟨k,hk⟩ := ((p184_l16 n (Mesh K p)).eventually (gt_mem_nhds hδ)).exists
  obtain ⟨_,q,eq,bound⟩ := p184_l15 p dim k
  have loc (x) : point q x = K.w x := (eq x).trans (standardPoint K x)
  refine ⟨k,fun v => ?_⟩
  obtain ⟨i,hi⟩ := ball _ (mem_range_self ((K.iter k).support.vertex v))
  refine ⟨i,fun x hx => ?_⟩
  have h : dist (K.w x) (K.w ((K.iter k).support.vertex v)) < δ := by
    rw [← loc,← loc,point_vertex]
    exact (point_close q hx).trans_lt (bound.trans_lt hk)
  by_contra hbad
  exact hi (Metric.mem_ball.mpr h) (mem_image_of_mem _ hbad)
abbrev BarycentricStarsRefineOpenCover := @p184_l17

theorem theorem_8_11 [CompactSpace X] (K : Frame X) (L : Frame Y) {f : X → Y}
    (hf : Continuous f) :
    ∃ k, ∃ g : (K.iter k).V → L.V, Approximates (K.iter k).support L.support f g := by
  obtain ⟨k,hk⟩ := p184_l17 K (fun v => f ⁻¹' Star L.support v)
    (fun v => (L.star_open v).preimage hf) (fun x => L.support.inhabited (f x))
  choose g hg using hk
  exact ⟨k,g,p184_l22 hf (fun v => image_subset_iff.mpr (hg v))⟩
abbrev SimplicialApproximationTheorem := @theorem_8_11

end
end Kinsey.TopologyOfSurfaces.Chapter08
