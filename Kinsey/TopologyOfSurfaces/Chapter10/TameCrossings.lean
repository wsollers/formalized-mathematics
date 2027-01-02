import Kinsey.TopologyOfSurfaces.Chapter10.ArcJoins
import Kinsey.TopologyOfSurfaces.Chapter10.PlanePolygons
import Kinsey.TopologyOfSurfaces.Chapter05.AngleBonds

/-!
A set is tame at a point if some chart there shows it as a coordinate line or misses it.
In a connected open set on which it is tame, two points off the set are joined by an arc
which crosses it finitely often.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10.Tiling
open Set Function Topology Filter Metric Chapter05.Angles
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {Γ S : Set X}

def Tame (Γ : Set X) (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source ∧
    ((∀ y ∈ e.source, y ∈ Γ ↔ (e y).re = (e x).re) ∨ ∀ y ∈ e.source, y ∉ Γ)

lemma Tame.congr {Γ' O : Set X} {x : X} (h : Tame Γ x) (oO : IsOpen O) (hx : x ∈ O)
    (same : ∀ y ∈ O, y ∈ Γ' ↔ y ∈ Γ) : Tame Γ' x := by
  obtain ⟨e,hs,c⟩ := h
  refine ⟨e.restrOpen O oO,⟨hs,hx⟩,?_⟩
  exact c.imp (fun c y hy => (same y hy.2).trans (c y hy.1))
    fun c y hy k => c y hy.1 ((same y hy.2).mp k)

lemma Tame.pull {f : Y → X} (hf : IsOpenEmbedding f) {y : Y} (h : Tame Γ (f y)) :
    Tame (f ⁻¹' Γ) y := by
  have : Nonempty Y := ⟨y⟩
  obtain ⟨e,hs,c⟩ := h
  refine ⟨(hf.toOpenPartialHomeomorph f).trans e,by simpa using hs,?_⟩
  exact c.imp (fun c z hz => c (f z) (by simpa using hz)) fun c z hz => c (f z) (by simpa using hz)

lemma Tame.push {f : Y → X} (hf : IsOpenEmbedding f) {Δ : Set Y} {y : Y} (h : Tame Δ y) :
    Tame (f '' Δ) (f y) := by
  have : Nonempty Y := ⟨y⟩
  obtain ⟨e,hs,c⟩ := h
  have back (z : Y) : (hf.toOpenPartialHomeomorph f).symm (f z) = z :=
    hf.toOpenPartialHomeomorph_left_inv
  have src {x} (hx : x ∈ ((hf.toOpenPartialHomeomorph f).symm.trans e).source) :
      ∃ z ∈ e.source, f z = x := by
    obtain ⟨⟨z,-,rfl⟩,hz⟩ := hx
    have hz : (hf.toOpenPartialHomeomorph f).symm (f z) ∈ e.source := hz
    rw [back] at hz
    exact ⟨z,hz,rfl⟩
  refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans e,⟨⟨y,trivial,rfl⟩,?_⟩,?_⟩
  · change (hf.toOpenPartialHomeomorph f).symm (f y) ∈ e.source
    rwa [back]
  · refine c.imp (fun c x hx => ?_) fun c x hx => ?_
    · obtain ⟨z,hz,rfl⟩ := src hx
      rw [hf.injective.mem_set_image]
      change z ∈ Δ ↔ (e ((hf.toOpenPartialHomeomorph f).symm (f z))).re =
        (e ((hf.toOpenPartialHomeomorph f).symm (f y))).re
      rw [back,back]
      exact c z hz
    · obtain ⟨z,hz,rfl⟩ := src hx
      rw [hf.injective.mem_set_image]
      exact c z hz

/-- Points off a tame set are everywhere near. -/
lemma Tame.near {x : X} (h : Tame Γ x) {M : Set X} (hM : M ∈ 𝓝 x) : ∃ y ∈ M, y ∉ Γ := by
  obtain ⟨e,hs,c | c⟩ := h
  · have t0 : Tendsto (fun t : ℝ => e x+t) (𝓝 0) (𝓝 (e x)) := by
      have : Continuous fun t : ℝ => e x+t := by fun_prop
      simpa using this.tendsto 0
    have a : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ M := by
      have := e.symm.continuousAt (x := e x) (e.map_source hs)
      rw [ContinuousAt,e.left_inv hs] at this
      exact this hM
    have b : ∀ᶠ z in 𝓝 (e x), z ∈ e.target := e.open_target.mem_nhds (e.map_source hs)
    have k := (t0.eventually (a.and b)).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
    obtain ⟨t,⟨ha,hb⟩,ht⟩ := (k.and self_mem_nhdsWithin).exists
    refine ⟨_,ha,fun m => ht ?_⟩
    have := (c _ (e.map_target hb)).mp m
    rw [e.right_inv hb] at this
    simpa using this
  · exact ⟨x,mem_of_mem_nhds hM,c x hs⟩

/-- Equal points, or ends of an arc in `S` which meets `Γ` finitely often. -/
def Crossed (S Γ : Set X) (p q : X) : Prop := p = q ∨ ∃ A ⊆ S, Arc A p q ∧ (A ∩ Γ).Finite

lemma Crossed.trans [T2Space X] {p q r : X} (h : Crossed S Γ p q) (k : Crossed S Γ q r) :
    Crossed S Γ p r := by
  rcases h with rfl | ⟨A,sA,a,fA⟩
  · exact k
  rcases k with rfl | ⟨B,sB,b,fB⟩
  · exact Or.inr ⟨A,sA,a,fA⟩
  by_cases e : p = r
  · exact Or.inl e
  obtain ⟨C,sC,c⟩ := a.join b e
  refine Or.inr ⟨C,sC.trans (union_subset sA sB),c,(fA.union fB).subset ?_⟩
  rw [← union_inter_distrib_right]
  exact inter_subset_inter_left _ sC

lemma segment_cross {a b : ℂ} {c : ℝ} (ha : a.re ≠ c) :
    ({z | z ∈ segment ℝ a b ∧ z.re = c} : Set ℂ).Subsingleton := by
  rintro z ⟨hz,ez⟩ w ⟨hw,ew⟩
  rw [segment_eq_image_lineMap] at hz hw
  obtain ⟨s,-,rfl⟩ := hz
  obtain ⟨t,-,rfl⟩ := hw
  have v (s : ℝ) : (AffineMap.lineMap a b s : ℂ).re = s*(b.re-a.re)+a.re := by
    simp [AffineMap.lineMap_apply]
  rw [v] at ez ew
  have d : b.re-a.re ≠ 0 := fun h => ha (by rw [h] at ez; simpa using ez)
  rw [mul_right_cancel₀ d (by linarith : s*(b.re-a.re) = t*(b.re-a.re))]

lemma Tame.join {x : X} (h : Tame Γ x) (oS : IsOpen S) (hx : x ∈ S) :
    ∃ N ∈ 𝓝 x, ∀ a ∈ N, ∀ b ∈ N, a ∉ Γ → b ∉ Γ → Crossed S Γ a b := by
  obtain ⟨e,hs,c⟩ := h
  obtain ⟨r,hr,sub⟩ := isOpen_iff.mp (e.symm.isOpen_inter_preimage oS) (e x)
    ⟨e.map_source hs,by change e.symm (e x) ∈ S; rwa [e.left_inv hs]⟩
  refine ⟨e.source ∩ e ⁻¹' ball (e x) r,
    (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hs,mem_ball_self hr⟩,?_⟩
  rintro a ⟨sa,ra⟩ b ⟨sb,rb⟩ na nb
  by_cases ab : a = b
  · exact Or.inl ab
  have seg : segment ℝ (e a) (e b) ⊆ ball (e x) r := (convex_ball _ _).segment_subset ra rb
  have arc := (segment_arc fun h => ab (e.injOn sa sb h)).imageOn (f := e.symm)
    (e.symm.continuousOn.mono fun z hz => (sub (seg hz)).1)
    (e.symm.injOn.mono fun z hz => (sub (seg hz)).1)
  rw [e.left_inv sa,e.left_inv sb] at arc
  refine Or.inr ⟨_,image_subset_iff.mpr fun z hz => (sub (seg hz)).2,arc,?_⟩
  rcases c with c | c
  · have ha : (e a).re ≠ (e x).re := fun h => na ((c a sa).mpr h)
    refine ((segment_cross (b := e b) ha).finite.image e.symm).subset ?_
    rintro _ ⟨⟨z,hz,rfl⟩,m⟩
    have t := (sub (seg hz)).1
    have := (c _ (e.map_target t)).mp m
    rw [e.right_inv t] at this
    exact ⟨z,⟨hz,this⟩,rfl⟩
  · refine finite_empty.subset ?_
    rintro _ ⟨⟨z,hz,rfl⟩,m⟩
    exact c _ (e.map_target (sub (seg hz)).1) m

/-- General position: a connected open set has arcs which cross a tame set finitely often. -/
theorem crossing_arc [T2Space X] (oS : IsOpen S) (cS : IsPreconnected S)
    (tame : ∀ x ∈ S, Tame Γ x) {a b : X} (ha : a ∈ S) (hb : b ∈ S) (na : a ∉ Γ) (nb : b ∉ Γ) :
    Crossed S Γ a b := by
  have key := cS.induction₂'
    (fun x y => ∀ᶠ u in 𝓝 x, ∀ᶠ v in 𝓝 y, u ∉ Γ → v ∉ Γ → Crossed S Γ u v) (fun x hx => ?_)
    (fun x y z _ hy _ h k => ?_) ha hb
  · exact (key.self_of_nhds).self_of_nhds na nb
  · obtain ⟨N,hN,h⟩ := (tame x hx).join oS hx
    have : ∀ᶠ y in 𝓝[S] x, N ∈ 𝓝 y := (eventually_mem_nhds_iff.mpr hN).filter_mono
      nhdsWithin_le_nhds
    filter_upwards [this] with y hy
    constructor
    · filter_upwards [hN] with u hu
      filter_upwards [hy] with v hv using h u hu v hv
    · filter_upwards [hy] with u hu
      filter_upwards [hN] with v hv using h u hu v hv
  · filter_upwards [h] with u hu
    obtain ⟨v,⟨h1,h2⟩,hv⟩ := (tame y hy).near (hu.and k)
    filter_upwards [h2] with w hw nu nw using (h1 nu hv).trans (hw hv nw)

/-- Removing a flat point does not disconnect a connected open set. -/
lemma drop_point [T1Space X] {p : X} (h : Flat p) (oS : IsOpen S) (cS : IsPreconnected S) :
    IsPreconnected (S \ {p}) := by
  by_cases hp : p ∈ S
  swap
  · rwa [sdiff_singleton_eq_self hp]
  obtain ⟨N,hN,NS,cN⟩ := h.punctured (oS.mem_nhds hp)
  have key (A B : Set X) (oA : IsOpen A) (oB : IsOpen B) (cov : S \ {p} ⊆ A ∪ B)
      (hA : (S \ {p} ∩ A).Nonempty) (hB : (S \ {p} ∩ B).Nonempty) (out : N \ {p} ⊆ A) :
      (S \ {p} ∩ (A ∩ B)).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := hA
    obtain ⟨y,hy,hy'⟩ := hB
    obtain ⟨z,hz,k,k1,k2⟩ := cS (A ∪ interior N) (B \ {p}) (oA.union isOpen_interior)
      (oB.sdiff isClosed_singleton) (fun z hz => by
        by_cases e : z = p
        · exact Or.inl (Or.inr (e ▸ mem_interior_iff_mem_nhds.mpr hN))
        · exact (cov ⟨hz,e⟩).imp Or.inl fun k => ⟨k,e⟩)
      ⟨x,hx.1,Or.inl hx'⟩ ⟨y,hy.1,hy',hy.2⟩
    exact ⟨z,⟨hz,k2⟩,k.elim id fun k => out ⟨interior_subset k,k2⟩,k1⟩
  intro A B oA oB cov hA hB
  have cov' : N \ {p} ⊆ A ∪ B := (sdiff_subset_sdiff_left NS).trans cov
  by_cases a : (N \ {p} ∩ A).Nonempty
  · by_cases b : (N \ {p} ∩ B).Nonempty
    · exact (cN A B oA oB cov' a b).mono (inter_subset_inter_left _ (sdiff_subset_sdiff_left NS))
    · exact key A B oA oB cov hA hB fun x hx => (cov' hx).resolve_right fun k => b ⟨x,hx,k⟩
  · rw [inter_comm A B]
    exact key B A oB oA (by rwa [union_comm]) hB hA
      fun x hx => (cov' hx).resolve_left fun k => a ⟨x,hx,k⟩

lemma drop_finite [T1Space X] (flat : ∀ x : X, Flat x) {F : Set X} (hF : F.Finite)
    (oS : IsOpen S) (cS : IsPreconnected S) : IsPreconnected (S \ F) := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using cS
  | @insert a F _ hF ih =>
    have : S \ insert a F = (S \ F) \ {a} := by
      rw [sdiff_sdiff,union_singleton]
    rw [this]
    exact drop_point (flat a) (oS.sdiff hF.isClosed) ih

end
end Kinsey.TopologyOfSurfaces.Chapter10.Tiling
