import Kinsey.TopologyOfSurfaces.Chapter04.RimCones
import Kinsey.TopologyOfSurfaces.Chapter04.StarCharts
import Kinsey.TopologyOfSurfaces.Chapter04.MeshSpace
import Mathlib.Logic.Equiv.Fin.Basic

/-!
Numbered lists for a compact triangulated surface with boundary. The list with a cone over each
circuit of exposed edges is renumbered so that the cone points come last.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Function Topology

section Pull
variable {I J V W : Type*} [DecidableEq V] [DecidableEq W] {L : I → Finset V} {M : J → Finset W}
  (i : J ≃ I) (f : W ↪ V) (hM : ∀ j, L (i j) = (M j).map f)

include hM

omit [DecidableEq V] [DecidableEq W] in
lemma pull_mem {w : W} {j : J} : w ∈ M j ↔ f w ∈ L (i j) := by rw [hM,Finset.mem_map' f]

omit [DecidableEq V] [DecidableEq W] in
lemma pull_star (e : Finset W) : edgeStar M e = i ⁻¹' edgeStar L (e.map f) := by
  ext j
  change e ⊆ M j ↔ e.map f ⊆ L (i j)
  rw [hM,Finset.map_subset_map]

omit [DecidableEq V] [DecidableEq W] in
lemma pull_rim (e : Finset W) : BoundaryEdge M e ↔ BoundaryEdge L (e.map f) := by
  unfold BoundaryEdge p092_l35
  rw [pull_star i f hM,Finset.card_map]
  refine and_congr_right fun _ => ⟨fun ⟨j,hj⟩ => ⟨i j,?_⟩,fun ⟨k,hk⟩ => ⟨i.symm k,?_⟩⟩
  · rw [← image_singleton,← hj,i.image_preimage]
  · rw [hk]; ext j; exact (i.eq_symm_apply).symm

lemma pull_adj {j k : I} (h : adjacent L j k) : adjacent M (i.symm j) (i.symm k) := by
  unfold adjacent at h ⊢
  rw [← h,← i.apply_symm_apply j,← i.apply_symm_apply k,hM,hM,← Finset.map_inter,Finset.card_map]
  simp

lemma pull_all {w : W} {l : List I} (all : ∀ k, k ∈ l ↔ f w ∈ L k) (k : J) :
    k ∈ l.map i.symm ↔ w ∈ M k := by
  rw [pull_mem i f hM,← all,List.mem_map]
  exact ⟨fun ⟨a,ha,e⟩ => by rw [← e,i.apply_symm_apply]; exact ha,fun h => ⟨_,h,i.symm_apply_apply k⟩⟩

lemma pull_chain {l : List I} (h : l.IsChain (adjacent L)) : (l.map i.symm).IsChain (adjacent M) :=
  (List.isChain_map _).mpr (h.imp fun _ _ q => pull_adj i f hM q)

lemma pull_cyclic {w : W} (h : cyclicStar L (f w)) : cyclicStar M w := by
  obtain ⟨a,l,nodup,all,chain⟩ := h
  refine ⟨i.symm a,l.map i.symm,?_,?_,?_⟩
  · rw [← List.map_cons]; exact nodup.map i.symm.injective
  · rw [← List.map_cons]; exact pull_all i f hM all
  · have := pull_chain i f hM chain
    simpa using this

lemma pull_open {w : W} (h : openStar L (f w)) : openStar M w := by
  obtain ⟨l,p,q,a,b,nodup,all,chain,first,last,⟨ra,va,sa⟩,⟨rb,vb,sb⟩,ab⟩ := h
  have back {p : I} {a : Finset V} (s : a ⊆ L p) : ∃ c : Finset W, c ⊆ M (i.symm p) ∧ a = c.map f := by
    rw [← i.apply_symm_apply p,hM] at s
    exact Finset.subset_map_iff.mp s
  obtain ⟨c,sc,rfl⟩ := back sa
  obtain ⟨d,sd,rfl⟩ := back sb
  refine ⟨l.map i.symm,i.symm p,i.symm q,c,d,nodup.map i.symm.injective,pull_all i f hM all,
    pull_chain i f hM chain,by rw [List.head?_map,first]; rfl,by rw [List.getLast?_map,last]; rfl,
    ⟨(pull_rim i f hM c).mpr ra,(Finset.mem_map' f).mp va,sc⟩,
    ⟨(pull_rim i f hM d).mpr rb,(Finset.mem_map' f).mp vb,sd⟩,fun e => ab (e ▸ rfl)⟩

lemma pull_used {w : W} (h : (incident M w).Nonempty) : (incident L (f w)).Nonempty :=
  h.imp' i fun _ hj => (pull_mem i f hM).mp hj

omit [DecidableEq V] [DecidableEq W] in
lemma pull_pair {e : Finset W} (ne : (edgeStar M e).Nonempty)
    (h : (edgeStar L (e.map f)).Nonempty → ∃ j k, j ≠ k ∧ edgeStar L (e.map f) = {j,k}) :
    ∃ j k, j ≠ k ∧ edgeStar M e = {j,k} := by
  obtain ⟨j,hj⟩ := ne
  rw [pull_star i f hM] at hj ⊢
  obtain ⟨p,q,pq,e⟩ := h ⟨i j,hj⟩
  refine ⟨i.symm p,i.symm q,fun w => pq (i.symm.injective w),?_⟩
  rw [e]
  ext k
  simp only [mem_preimage,mem_insert_iff,mem_singleton_iff,i.eq_symm_apply]

omit [DecidableEq V] [DecidableEq W] in
lemma pull_three (three : ∀ k, (L k).card = 3) (j) : (M j).card = 3 := by
  rw [← Finset.card_map f,← hM]; exact three _

omit [DecidableEq V] [DecidableEq W] in
lemma pull_unique (unique : Injective L) : Injective M := fun j k e =>
  i.injective (unique (by rw [hM,hM,e]))

lemma pull_closed (h : ClosedSurfaceIncidence L) : ClosedSurfaceIncidence M :=
  ⟨pull_three i f hM h.1,pull_unique i f hM h.2.1,
    fun e c ne => pull_pair i f hM ne fun q => h.2.2.1 _ (by rw [Finset.card_map,c]) q,
    fun _ used => pull_cyclic i f hM (h.2.2.2 _ (pull_used i f hM used))⟩

/-- The first two conditions of Definition 4.16. -/
lemma pull_bordered
    (edges : ∀ e : Finset V, e.card = 2 → (edgeStar L e).Nonempty →
      BoundaryEdge L e ∨ ∃ i j, i ≠ j ∧ edgeStar L e = {i,j})
    (stars : ∀ v, (incident L v).Nonempty → cyclicStar L v ∨ openStar L v) :
    (∀ e : Finset W, e.card = 2 → (edgeStar M e).Nonempty →
      BoundaryEdge M e ∨ ∃ i j, i ≠ j ∧ edgeStar M e = {i,j}) ∧
    (∀ v, (incident M v).Nonempty → cyclicStar M v ∨ openStar M v) := by
  refine ⟨fun e c ne => ?_,fun w used => (stars _ (pull_used i f hM used)).imp
    (pull_cyclic i f hM) (pull_open i f hM)⟩
  by_cases r : BoundaryEdge M e
  · exact .inl r
  · refine .inr (pull_pair i f hM ne fun q => (edges _ (by rw [Finset.card_map,c]) q).resolve_left ?_)
    exact fun w => r ((pull_rim i f hM e).mpr w)

end Pull

noncomputable section

/-- A compact triangulated space is the space of a numbered list; vertices outside all triangles are
dropped. -/
theorem as_mesh {I V X : Type*} [DecidableEq V] [TopologicalSpace X] [Finite I] (T : Triangulation I V X) :
    ∃ (m n : ℕ) (L : Mesh m n) (i : Fin m ≃ I) (f : Fin n ↪ V),
      (∀ j, T.labels (i j) = (L j).map f) ∧ Nonempty (X ≃ₜ MeshSpace L) := by
  let U : Set V := ⋃ i, (T.labels i : Set V)
  have : Finite U := (finite_iUnion fun i => (T.labels i).finite_toSet).to_subtype
  let g := Finite.equivFin U
  let f : Fin (Nat.card U) ↪ V := g.symm.toEmbedding.trans (.subtype _)
  let i := (Finite.equivFin I).symm
  have onto {j : I} {v : V} (hv : v ∈ T.labels j) : ∃ k, f k = v :=
    ⟨g ⟨v,mem_iUnion.mpr ⟨j,hv⟩⟩,congrArg Subtype.val (g.symm_apply_apply _)⟩
  let L : Mesh (Nat.card I) (Nat.card U) := fun j => (T.labels (i j)).preimage f f.injective.injOn
  have mem {j k} : k ∈ L j ↔ f k ∈ T.labels (i j) := Finset.mem_preimage
  have hL (j) : T.labels (i j) = (L j).map f := by
    ext v
    rw [Finset.mem_map]
    constructor
    · intro hv
      obtain ⟨k,rfl⟩ := onto hv
      exact ⟨k,mem.mpr hv,rfl⟩
    · rintro ⟨k,hk,rfl⟩; exact mem.mp hk
  refine ⟨_,_,L,i,f,hL,?_⟩
  have total (j) (h : V → ℝ) (off : ∀ v, v ∉ T.labels (i j) → h v = 0) :
      ∑ k, h (f k) = ∑ v ∈ T.labels (i j), h v := by
    rw [hL,Finset.sum_map]
    exact (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => off _ fun q => hk (mem.mpr q)).symm
  have tile (x : X) : ∃ j, x ∈ tile T (i j) := by
    obtain ⟨k,p,hp⟩ := covered T x
    exact ⟨i.symm k,by rw [i.apply_symm_apply]; exact ⟨p,hp⟩⟩
  let F : X → MeshSpace L := fun x => ⟨fun k => coordinate T x (f k),fun k => coordinate_nonneg T x _,by
      obtain ⟨j,hj⟩ := tile x
      exact ⟨j,fun k hk => coordinate_off T hj fun q => hk (mem.mpr q)⟩,by
      obtain ⟨j,hj⟩ := tile x
      rw [total j _ fun v hv => coordinate_off T hj hv]; exact coordinate_total T hj⟩
  have cont : Continuous F := (continuous_pi fun k => coordinate_cont T (f k)).subtype_mk _
  have inj : Injective F := by
    intro x y e
    apply coordinate_inj T
    funext v
    by_cases q : ∃ k, f k = v
    · obtain ⟨k,rfl⟩ := q
      exact congrFun (congrArg Subtype.val e) k
    · obtain ⟨j,hj⟩ := tile x
      obtain ⟨l,hl⟩ := tile y
      rw [coordinate_off T hj fun h => q (onto h),coordinate_off T hl fun h => q (onto h)]
  have surj : Surjective F := by
    intro w
    obtain ⟨j,off⟩ := w.property.2.1
    let h : V → ℝ := extend f w.val 0
    have hf (k) : h (f k) = w.val k := f.injective.extend_apply _ _ _
    have h0 {v} (q : ¬ ∃ k, f k = v) : h v = 0 := extend_apply' _ _ _ q
    have o (v) (hv : v ∉ T.labels (i j)) : h v = 0 := by
      by_cases q : ∃ k, f k = v
      · obtain ⟨k,rfl⟩ := q
        rw [hf]; exact off k fun z => hv (mem.mp z)
      · exact h0 q
    obtain ⟨x,_,hx⟩ := coordinate_onto T (i j) h (fun v => by
      by_cases q : ∃ k, f k = v
      · obtain ⟨k,rfl⟩ := q
        rw [hf]; exact w.property.1 k
      · exact (h0 q).ge) o (by
        rw [← total j h o]
        simp only [hf]
        exact w.property.2.2)
    refine ⟨x,Subtype.ext (funext fun k => ?_)⟩
    change coordinate T x (f k) = _
    rw [hx,hf]
  have := (theorem_4_12 T).mpr inferInstance
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨inj,surj⟩) cont⟩

/-- The triangles and the cones over the circuits, in one numbered list. The cone points are the last
`h` vertices. -/
theorem rim_mesh {m n : ℕ} (L : Mesh m n) (three : ∀ i, (L i).card = 3) (unique : Injective L)
    (edges : ∀ e : Finset (Fin n), e.card = 2 → (edgeStar L e).Nonempty →
      BoundaryEdge L e ∨ ∃ i j, i ≠ j ∧ edgeStar L e = {i,j})
    (stars : ∀ v, (incident L v).Nonempty → cyclicStar L v ∨ openStar L v) :
    ∃ (h m' : ℕ) (L' : Mesh m' (n+h)), ClosedSurfaceIncidence L' ∧
      (∀ i, ∃ j, L' j = (L i).map (Fin.castAddEmb h)) ∧
      (∀ j, (∃ i, L' j = (L i).map (Fin.castAddEmb h)) ∨ ∃ a, Fin.natAdd n a ∈ L' j) ∧
      (∀ a, ∃ j, Fin.natAdd n a ∈ L' j) ∧
      (∀ j a, Fin.natAdd n a ∈ L' j → ∃ e, BoundaryEdge L e ∧
        ∀ x, x ∈ L' j ↔ x = Fin.natAdd n a ∨ ∃ v ∈ e, x = Fin.castAdd h v) ∧
      (∀ e, BoundaryEdge L e → ∃ a j, Fin.natAdd n a ∈ L' j ∧ ∀ v ∈ e, Fin.castAdd h v ∈ L' j) ∧
      (∀ i j a b, Fin.natAdd n a ∈ L' i → Fin.natAdd n b ∈ L' j → a ≠ b → Disjoint (L' i) (L' j)) := by
  classical
  have closed : ClosedSurfaceIncidence (coned L) := by
    convert coned_closed three unique (by convert edges) (by convert stars)
  let h := Nat.card (Circuit L)
  let g : Circuit L ≃ Fin h := Finite.equivFin _
  let f : Fin (n+h) ≃ Fin n ⊕ Circuit L := finSumFinEquiv.symm.trans (Equiv.sumCongr (.refl _) g.symm)
  let i : Fin (Nat.card (Fin m ⊕ Rim L)) ≃ Fin m ⊕ Rim L := (Finite.equivFin _).symm
  have f1 (v : Fin n) : f (Fin.castAdd h v) = .inl v := by simp [f]
  have f2 (a : Fin h) : f (Fin.natAdd n a) = .inr (g.symm a) := by simp [f]
  let L' : Mesh _ (n+h) := fun j => (coned L (i j)).map f.symm.toEmbedding
  have mem {x j} : x ∈ L' j ↔ f x ∈ coned L (i j) := by
    change x ∈ Finset.map _ _ ↔ _
    rw [Finset.mem_map_equiv,Equiv.symm_symm]
  have cases (x : Fin (n+h)) : (∃ v, x = Fin.castAdd h v) ∨ ∃ a, x = Fin.natAdd n a := by
    refine Fin.addCases (fun v => .inl ⟨v,rfl⟩) (fun a => .inr ⟨a,rfl⟩) x
  have old (k : Fin m) {j} (hj : i j = .inl k) : L' j = (L k).map (Fin.castAddEmb h) := by
    ext x
    rw [mem,hj,Finset.mem_map]
    rcases cases x with ⟨v,rfl⟩ | ⟨a,rfl⟩
    · rw [f1,old_old]
      exact ⟨fun q => ⟨v,q,rfl⟩,fun ⟨w,hw,q⟩ => by
        have : w = v := Fin.castAdd_injective n h q
        exact this ▸ hw⟩
    · rw [f2]
      refine ⟨fun q => absurd q new_old,fun ⟨w,_,q⟩ => ?_⟩
      have := congrArg Fin.val q
      simp at this
      omega
  have cone {j a} (ha : Fin.natAdd n a ∈ L' j) : ∃ e : Rim L, i j = .inr e ∧ (g.symm a).val = circuit e := by
    rw [mem,f2] at ha
    rcases q : i j with k | e
    · rw [q] at ha; exact absurd ha new_old
    · rw [q] at ha; exact ⟨e,rfl,new_new.mp ha⟩
  refine ⟨h,_,L',?_,fun k => ⟨i.symm (.inl k),old k (i.apply_symm_apply _)⟩,fun j => ?_,fun a => ?_,
    fun j a ha => ?_,fun e he => ?_,fun j k a b ha hb ab => ?_⟩
  · refine pull_closed i f.toEmbedding (fun j => ?_) closed
    ext x
    simp [L',Finset.map_map]
  · rcases q : i j with k | e
    · exact .inl ⟨k,old k q⟩
    · refine .inr ⟨g ⟨circuit e,e,rfl⟩,?_⟩
      rw [mem,f2,q,new_new,g.symm_apply_apply]
  · obtain ⟨e,he⟩ := (g.symm a).property
    refine ⟨i.symm (.inr e),?_⟩
    rw [mem,f2,i.apply_symm_apply,new_new]; exact he.symm
  · obtain ⟨e,q,c⟩ := cone ha
    refine ⟨e.val.val,e.property,fun x => ?_⟩
    rw [mem,q]
    rcases cases x with ⟨v,rfl⟩ | ⟨b,rfl⟩
    · rw [f1,old_new]
      constructor
      · exact fun hv => .inr ⟨v,hv,rfl⟩
      · rintro (w | ⟨w,hw,z⟩)
        · have := congrArg Fin.val w; simp at this; omega
        · exact (Fin.castAdd_injective n h z) ▸ hw
    · rw [f2,new_new]
      constructor
      · intro w
        exact .inl (congrArg _ (g.symm.injective (Subtype.ext (w.trans c.symm))))
      · rintro (w | ⟨w,hw,z⟩)
        · rw [Fin.natAdd_injective h n w]; exact c
        · have := congrArg Fin.val z; simp at this; omega
  · let r : Rim L := ⟨⟨e,he.1⟩,he⟩
    refine ⟨g ⟨circuit r,r,rfl⟩,i.symm (.inr r),?_,fun v hv => ?_⟩
    · rw [mem,f2,i.apply_symm_apply,new_new,g.symm_apply_apply]
    · rw [mem,f1,i.apply_symm_apply,old_new]; exact hv
  · obtain ⟨e,q,c⟩ := cone ha
    obtain ⟨d,q',c'⟩ := cone hb
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem,q] at hx
    rw [mem,q'] at hx'
    apply ab
    apply g.symm.injective
    apply Subtype.ext
    rcases cases x with ⟨v,rfl⟩ | ⟨b,rfl⟩
    · rw [f1,old_new] at hx hx'
      exact c.trans ((circuit_at hx).symm.trans ((circuit_at hx').trans c'.symm))
    · rw [f2,new_new] at hx hx'
      exact c.trans (hx.symm.trans (hx'.trans c'.symm))

end
end Kinsey.TopologyOfSurfaces.Chapter04
