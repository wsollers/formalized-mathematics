import Kinsey.TopologyOfSurfaces.Chapter04.CurveCells

/-!
A compact surface is covered by finitely many discs whose rims cross finitely often, chosen so
that overlapping discs have rims with at least two common points. The rims cut the surface
into finitely many cells.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04.Nets
open Set Function Topology Metric Chapter10.Tiling Chapter05.Angles
noncomputable section

variable {X : Type*} [TopologicalSpace X]

lemma flat_within {p : X} (h : Flat p) {O : Set X} (oO : IsOpen O) (hp : p ∈ O) :
    ∃ ψ : ℂ → X, IsOpenEmbedding ψ ∧ ψ 0 = p ∧ range ψ ⊆ O := by
  obtain ⟨ψ,hψ,rfl⟩ := h
  obtain ⟨r,hr,sub⟩ := isOpen_iff.mp (oO.preimage hψ.continuous) 0 hp
  let e := OpenPartialHomeomorph.univBall (0:ℂ) r
  have he : IsOpenEmbedding e := e.to_isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  refine ⟨ψ ∘ e,hψ.comp he,congrArg ψ (OpenPartialHomeomorph.univBall_apply_zero _ _),?_⟩
  rintro _ ⟨z,rfl⟩
  have : e z ∈ e.target := e.map_source (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  rw [OpenPartialHomeomorph.univBall_target _ hr] at this
  exact sub this

lemma component_open (flat : ∀ x : X, Flat x) (x : X) : IsOpen (connectedComponent x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨ψ,hψ,e⟩ := flat y
  rw [connectedComponent_eq hy]
  exact Filter.mem_of_superset (hψ.isOpen_range.mem_nhds ⟨0,e⟩)
    ((isPreconnected_range hψ.continuous).subset_connectedComponent ⟨0,e⟩)

lemma loop_connected {C : Set X} (h : Loop C) : IsPreconnected C := by
  obtain ⟨f,hf,-,rfl⟩ := h.map
  exact isPreconnected_range hf

lemma loop_nontrivial {C : Set X} (h : Loop C) : C.Nontrivial := by
  obtain ⟨f,hf,i,rfl⟩ := h.map
  refine ⟨_,⟨1,rfl⟩,_,⟨⟨Complex.I,mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩,rfl⟩,fun e => ?_⟩
  have := congrArg (fun u : Circle => (u:ℂ).re) (i e)
  simp at this

lemma loop_punctured {C : Set X} (h : Loop C) (p : X) : IsPreconnected (C \ {p}) := by
  by_cases hp : p ∈ C
  swap
  · rw [sdiff_singleton_eq_self hp]; exact loop_connected h
  obtain ⟨q,hq,ne⟩ := (loop_nontrivial h).exists_ne p
  obtain ⟨A,B,a,b,-,rfl⟩ := h.split hp hq ne.symm
  have one {A : Set X} (a : Arc A p q) : IsPreconnected (A \ {p}) := by
    obtain ⟨γ,i,rfl,rfl,rfl⟩ := a
    have : range γ \ {γ 0} = γ '' Ioc 0 1 := by
      ext x
      constructor
      · rintro ⟨⟨t,rfl⟩,n⟩
        exact ⟨t,⟨lt_of_le_of_ne t.2.1 fun e => n (congrArg γ e.symm),t.2.2⟩,rfl⟩
      · rintro ⟨t,ht,rfl⟩
        exact ⟨⟨t,rfl⟩,fun e => ht.1.ne' (i e)⟩
    rw [this]
    exact isPreconnected_Ioc.image γ γ.continuous.continuousOn
  rw [union_sdiff_distrib]
  exact (one a).union q ⟨a.right,ne⟩ ⟨b.right,ne⟩ (one b)

lemma chart_cell [T2Space X] {F : ℂ → X} (hF : IsOpenEmbedding F) {L : Set ℂ} (h : Loop L) :
    Cell (F '' L) (F '' inside L) := by
  obtain ⟨f,hf,fi,rfl⟩ := h.map
  obtain ⟨G,Gi,Gc,Gr⟩ := fill_plate hf fi
  refine ⟨⟨F ∘ G,hF.continuous.comp G.continuous⟩,hF.injective.comp Gi,?_,?_,?_,
    hF.isOpenMap _ (inside_open h)⟩
  · change (F ∘ G) '' core = _
    rw [image_comp,Gc]
  · rw [rims_range]
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨f u,⟨u,rfl⟩,congrArg F (Gr u).symm⟩
  · rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
    exact hz.1 (hF.injective e ▸ hw)

/-- Discs in `X` with rims in general position, none of them superfluous. -/
structure Discs (ι X : Type*) [TopologicalSpace X] where
  chart : ι → ℂ → X
  embedding : ∀ i, IsOpenEmbedding (chart i)
  curve : ι → Set ℂ
  loop : ∀ i, Loop (curve i)
  meet : ∀ i j, i ≠ j → (chart i '' curve i ∩ chart j '' curve j).Finite
  cover : ∀ x, ∃ i, x ∈ chart i '' inside (curve i)
  least : ∀ i j, i ≠ j → ¬ chart i '' inside (curve i) ⊆ chart j '' inside (curve j)
  wide : ∀ i j, (chart i '' inside (curve i) ∩ chart j '' inside (curve j)).Nonempty → ∀ p,
    ∃ y ∈ connectedComponent (chart i 0), y ≠ p ∧ y ∉ range (chart i) ∧ y ∉ range (chart j)

namespace Discs
variable {ι : Type*} (D : Discs ι X)

def rim (i : ι) : Set X := D.chart i '' D.curve i
def room (i : ι) : Set X := D.chart i '' inside (D.curve i)

variable [T2Space X]

lemma rim_loop (i : ι) : Loop (D.rim i) :=
  (D.loop i).image (D.embedding i).continuous (D.embedding i).injective.injOn

lemma cell (i : ι) : Cell (D.rim i) (D.room i) := chart_cell (D.embedding i) (D.loop i)

omit [T2Space X] in
lemma rim_closure (i : ι) : D.rim i ⊆ closure (D.room i) := by
  rintro _ ⟨z,hz,rfl⟩
  have : z ∈ closure (inside (D.curve i)) := by rw [inside_closure (D.loop i)]; exact Or.inr hz
  exact image_closure_subset_closure_image (D.embedding i).continuous ⟨z,this,rfl⟩

/-- Overlapping discs have rims with at least two common points. -/
theorem crossed (flat : ∀ x : X, Flat x) {i j : ι} (ne : i ≠ j)
    (h : (D.room i ∩ D.room j).Nonempty) : (D.rim i ∩ D.rim j).Nontrivial := by
  by_contra few
  rw [not_nontrivial_iff] at few
  obtain ⟨p,hp,pU⟩ : ∃ p ∈ D.rim i, D.rim i ∩ D.rim j ⊆ {p} := by
    rcases few.eq_empty_or_singleton with e | ⟨p,e⟩
    · obtain ⟨p,hp⟩ := (loop_nontrivial (D.rim_loop i)).nonempty
      exact ⟨p,hp,by rw [e]; exact empty_subset _⟩
    · exact ⟨p,(e ▸ mem_singleton p : p ∈ D.rim i ∩ D.rim j).1,e.subset⟩
  have key {i j : ι} (ne : i ≠ j) (h : (D.room i ∩ D.room j).Nonempty)
      (pU : D.rim i ∩ D.rim j ⊆ {p}) : D.rim i \ D.rim j ⊆ D.room j := by
    by_contra n
    have c : IsPreconnected (D.rim i \ D.rim j) := by
      rcases (subsingleton_singleton.anti pU).eq_empty_or_singleton with e | ⟨q,e⟩
      · rw [sdiff_eq_left.mpr (disjoint_iff_inter_eq_empty.mpr e)]
        exact loop_connected (D.rim_loop i)
      · rw [← sdiff_inter_self_eq_sdiff,inter_comm,e]
        exact loop_punctured (D.rim_loop i) q
    have apart : ∀ x ∈ D.room j, x ∉ D.rim i := fun x hx k =>
      n ((D.cell j).catches c (fun _ h => h.2) ⟨k,(D.cell j).off x hx⟩ hx)
    obtain ⟨y,yi,yj⟩ := h
    exact D.least j i ne.symm ((D.cell i).catches (D.cell j).connected apart yj yi)
  have hij := key ne h pU
  have hji := key ne.symm (inter_comm _ _ ▸ h) (inter_comm _ _ ▸ pU)
  have oO : IsOpen (D.room i ∪ D.room j) := (D.cell i).isOpen.union (D.cell j).isOpen
  have cl : closure (D.room i ∪ D.room j) ⊆ D.room i ∪ D.room j ∪ {p} := by
    rw [closure_union]
    rintro x (h | h)
    · rcases (D.cell i).closure_sub h with k | k
      · exact Or.inl (Or.inl k)
      · by_cases m : x ∈ D.rim j
        · exact Or.inr (pU ⟨k,m⟩)
        · exact Or.inl (Or.inr (hij ⟨k,m⟩))
    · rcases (D.cell j).closure_sub h with k | k
      · exact Or.inl (Or.inr k)
      · by_cases m : x ∈ D.rim i
        · exact Or.inr (pU ⟨m,k⟩)
        · exact Or.inl (Or.inl (hji ⟨k,m⟩))
  obtain ⟨y,yK,yp,y1,y2⟩ := D.wide i j h p
  obtain ⟨x,xi,xj⟩ := h
  have xK : x ∈ connectedComponent (D.chart i 0) :=
    (isPreconnected_range (D.embedding i).continuous).subset_connectedComponent ⟨0,rfl⟩
      (image_subset_range _ _ xi)
  have xp : x ≠ p := fun e => (D.cell i).off x xi (e ▸ hp)
  have yn : y ∉ D.room i ∪ D.room j := fun k => k.elim (fun k => y1 (image_subset_range _ _ k))
    fun k => y2 (image_subset_range _ _ k)
  obtain ⟨z,-,a,b⟩ := drop_point (flat p) (component_open flat (D.chart i 0))
    isPreconnected_connectedComponent (D.room i ∪ D.room j) (closure (D.room i ∪ D.room j))ᶜ oO
    isClosed_closure.isOpen_compl (fun z hz => by
      by_cases m : z ∈ closure (D.room i ∪ D.room j)
      · exact Or.inl ((cl m).resolve_right hz.2)
      · exact Or.inr m)
    ⟨x,⟨xK,xp⟩,Or.inl xi⟩ ⟨y,⟨yK,yp⟩,fun k => (cl k).elim yn yp⟩
  exact b (subset_closure a)

variable [Finite ι]

/-- The rims cut the surface into finitely many cells. -/
theorem patchwork (flat : ∀ x : X, Flat x) : Patchwork (⋃ i, D.rim i) univ := by
  classical
  have := Fintype.ofFinite ι
  have one (i : ι) : Patchwork (⋃ i, D.rim i) (D.room i) := by
    have grow (s : Finset ι) (hs : ∀ j ∈ s, j ≠ i ∧ (D.room i ∩ D.room j).Nonempty) :
        Patchwork (D.rim i ∪ ⋃ j ∈ s, D.rim j) (D.room i) := by
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨{D.room i},finite_singleton _,?_,?_⟩
        · rintro _ rfl
          simpa using D.cell i
        · rw [sUnion_singleton]; exact sdiff_subset
      | @insert j s hj ih =>
        have h := ih fun k hk => hs k (Finset.mem_insert_of_mem hk)
        have hj' := hs j (Finset.mem_insert_self j s)
        have := h.add_loop (D.rim_loop j) (by
          rw [inter_union_distrib_left,inter_iUnion₂]
          refine (D.meet j i hj'.1).union (s.finite_toSet.biUnion fun k hk => D.meet j k ?_)
          rintro rfl
          exact hj hk) ((D.crossed flat hj'.1.symm hj'.2).mono fun x hx => ⟨hx.2,Or.inl hx.1⟩)
        rw [Finset.set_biUnion_insert,union_comm (D.rim j),← union_assoc]
        exact this
    obtain ⟨𝓤,fin,cells,cov⟩ := grow
      (Finset.univ.filter fun j => j ≠ i ∧ (D.room i ∩ D.room j).Nonempty) (by simp)
    refine ⟨{U ∈ 𝓤 | (U ∩ D.room i).Nonempty},fin.subset (sep_subset _ _),?_,?_⟩
    · rintro U ⟨hU,x,xU,xi⟩
      have c := cells U hU
      have sub : U ⊆ D.room i := (D.cell i).catches c.connected
        (fun y hy k => c.off y hy (Or.inl k)) xU xi
      refine c.widen ?_ ?_
      · exact union_subset (subset_iUnion _ i) (iUnion₂_subset fun j _ => subset_iUnion _ j)
      · intro y hy k
        obtain ⟨j,yj⟩ := mem_iUnion.mp k
        refine c.off y hy ?_
        by_cases e : j = i
        · exact Or.inl (e ▸ yj)
        · refine Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,e,?_⟩,yj⟩)
          exact mem_closure_iff_nhds.mp (D.rim_closure j yj) _ ((D.cell i).isOpen.mem_nhds (sub hy))
    · rintro x ⟨hx,n⟩
      obtain ⟨U,hU,xU⟩ := cov ⟨hx,fun k => n (k.elim (fun k => mem_iUnion.mpr ⟨i,k⟩) fun k => by
        obtain ⟨j,-,xj⟩ := mem_iUnion₂.mp k
        exact mem_iUnion.mpr ⟨j,xj⟩)⟩
      exact ⟨U,⟨hU,x,xU,hx⟩,xU⟩
  have := Patchwork.iUnion one
  rwa [show ⋃ i, D.room i = univ from eq_univ_of_forall fun x => mem_iUnion.mpr (D.cover x)]
    at this

end Discs
end
end Kinsey.TopologyOfSurfaces.Chapter04.Nets
