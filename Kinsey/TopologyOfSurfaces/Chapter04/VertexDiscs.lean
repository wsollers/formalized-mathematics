import Kinsey.TopologyOfSurfaces.Chapter04.StarCharts

/-! The star of a vertex in a triangulated surface is a disc centered at the vertex. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Function Topology Words
noncomputable section

private abbrev D := Chapter01.Disc

variable {I V X : Type*} [DecidableEq V] [TopologicalSpace X]

/-- The cyclic list of triangles at a vertex is a fan around that vertex. -/
theorem fan_of_star {L : I → Finset V} (h : ClosedSurfaceIncidence L) {v : V}
    (used : (incident L v).Nonempty) : ∃ k u, Fan L v k u := by
  obtain ⟨i,l,nodup,all,chain⟩ := h.2.2.2 v used
  set c := i :: l with hc
  set k := c.length with hk
  have k0 : 0 < k := by simp [hk,hc]
  let j : ℕ → I := fun t => c[t%k]'(Nat.mod_lt _ k0)
  have j_eq {s t} : j s = j t ↔ s%k = t%k := by
    change c[s%k]'_ = c[t%k]'_ ↔ _
    exact nodup.getElem_inj_iff
  have at_v (t) : v ∈ L (j t) := (all _).mp (List.getElem_mem _)
  have onto {a} (ha : v ∈ L a) : ∃ t < k, j t = a := by
    obtain ⟨t,ht,e⟩ := List.mem_iff_getElem.mp ((all a).mpr ha)
    refine ⟨t,ht,Eq.trans ?_ e⟩
    change c[t%k]'_ = c[t]
    congr 1
    exact Nat.mod_eq_of_lt ht
  have next (t) : adjacent L (j t) (j (t+1)) := by
    have key (s) (hs : s < k) : adjacent L (j s) (j (s+1)) := by
      have whole : (c ++ [i]).IsChain (adjacent L) := chain
      have := (List.isChain_iff_getElem.mp whole) s (by simp [← hk]; omega)
      rw [List.getElem_append_left hs] at this
      have a : j s = c[s] := by simp only [j,Nat.mod_eq_of_lt hs]
      rw [a]
      by_cases last : s+1 < k
      · rw [List.getElem_append_left last] at this
        have b : j (s+1) = c[s+1] := by simp only [j,Nat.mod_eq_of_lt last]
        rw [b]; exact this
      · have e : s+1 = k := by omega
        rw [List.getElem_append_right (by omega)] at this
        have b : j (s+1) = i := by
          change c[(s+1)%k]'_ = i
          simp only [e,Nat.mod_self]; rfl
        rw [b]
        simpa using this
    have one : j t = j (t%k) := j_eq.mpr (by simp)
    have two : j (t+1) = j (t%k+1) := j_eq.mpr (by simp [Nat.add_mod])
    rw [one,two]
    exact key _ (Nat.mod_lt _ k0)
  have ne (t) : j t ≠ j (t+1) := fun e => by
    have := next t
    rw [← e] at this
    unfold adjacent at this
    rw [Finset.inter_self,h.1] at this
    omega
  have shared (t) : ∃ w, w ≠ v ∧ L (j t) ∩ L (j (t+1)) = {v,w} := by
    have mem : v ∈ L (j t) ∩ L (j (t+1)) := Finset.mem_inter.mpr ⟨at_v _,at_v _⟩
    obtain ⟨p,q,pq,e⟩ := Finset.card_eq_two.mp (next t)
    rw [e] at mem ⊢
    rcases Finset.mem_insert.mp mem with rfl | m
    · exact ⟨q,pq.symm,rfl⟩
    · obtain rfl := Finset.mem_singleton.mp m
      exact ⟨p,pq,Finset.pair_comm _ _⟩
  choose u away cap using shared
  have mem1 (t) : u t ∈ L (j t) := by
    have : u t ∈ L (j t) ∩ L (j (t+1)) := by rw [cap]; simp
    exact (Finset.mem_inter.mp this).1
  have mem2 (t) : u t ∈ L (j (t+1)) := by
    have : u t ∈ L (j t) ∩ L (j (t+1)) := by rw [cap]; simp
    exact (Finset.mem_inter.mp this).2
  have sheets {t a} (ha : v ∈ L a) (hu : u t ∈ L a) : a = j t ∨ a = j (t+1) := by
    obtain ⟨p,q,_,e⟩ := h.2.2.1 {v,u t} (Finset.card_pair (away t).symm) ⟨a,by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      · exact Finset.mem_singleton.mp hx ▸ hu⟩
    have mem {b} (hb : v ∈ L b) (hu : u t ∈ L b) : b = p ∨ b = q := by
      have : b ∈ edgeStar L {v,u t} := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hb
        · exact Finset.mem_singleton.mp hx ▸ hu
      simpa [e] using this
    have := mem ha hu
    have := mem (at_v t) (mem1 t)
    have := mem (at_v (t+1)) (mem2 t)
    have := ne t
    grind
  have k1 : k ≠ 1 := fun e => ne 0 (j_eq.mpr (by simp [e]))
  have k2 : k ≠ 2 := by
    intro e
    have two {a} (ha : v ∈ L a) : a = j 0 ∨ a = j 1 := by
      obtain ⟨t,ht,rfl⟩ := onto ha
      have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl | rfl <;> simp
    obtain ⟨w,hw,hn⟩ : ∃ w ∈ L (j 0), w ∉ L (j 1) := by
      by_contra! all
      exact ne 0 (h.2.1 (Finset.eq_of_subset_of_card_le all (by rw [h.1,h.1])))
    have wv : v ≠ w := fun e => hn (e ▸ at_v 1)
    obtain ⟨p,q,pq,es⟩ := h.2.2.1 {v,w} (Finset.card_pair wv) ⟨j 0,by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact at_v 0
      · exact Finset.mem_singleton.mp hx ▸ hw⟩
    have only {b} (hb : b = p ∨ b = q) : b = j 0 := by
      have : ({v,w} : Finset V) ⊆ L b := by
        have : b ∈ edgeStar L {v,w} := by rw [es]; exact hb
        exact this
      rcases two (this (by simp)) with h | rfl
      · exact h
      · exact (hn (this (by simp))).elim
    exact pq ((only (Or.inl rfl)).trans (only (Or.inr rfl)).symm)
  have k3 : 3 ≤ k := by omega
  have skip (t) : j t ≠ j (t+2) := fun e => by
    have := j_eq.mp e
    have d : k ∣ 2 := by
      have := (Nat.modEq_iff_dvd' (by omega : t ≤ t+2)).mp this
      simpa using this
    exact absurd (Nat.le_of_dvd (by omega) d) (by omega)
  have step (t) : u t ≠ u (t+1) := fun e => by
    have : u t ∈ L (j (t+2)) := e ▸ mem2 (t+1)
    rcases sheets (at_v _) this with q | q
    · exact skip t q.symm
    · exact ne (t+1) q.symm
  have labels (t) : L (j (t+1)) = {v,u t,u (t+1)} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact at_v _
      · exact mem2 t
      · exact mem1 (t+1)
    · rw [h.1,Finset.card_insert_of_notMem (by simp [(away _).symm]),Finset.card_pair (step t)]
  refine ⟨k,u,k3,?_,?_,fun t _ => away t,fun t _ => ⟨_,labels t⟩,?_⟩
  · intro s hs t ht e
    have a : u s ∈ L (j t) := e ▸ mem1 t
    have b : u s ∈ L (j (t+1)) := e ▸ mem2 t
    rcases sheets (at_v _) a with q | q
    · have := j_eq.mp q
      rw [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ht] at this
      exact this.symm
    · rcases sheets (at_v _) b with r | r
      · exfalso
        have x : (t+1)%k = (s+2)%k := by
          rw [Nat.add_mod,j_eq.mp q,← Nat.add_mod]
        exact skip s ((j_eq.mpr (x.symm.trans (j_eq.mp r))).symm)
      · exact (ne t (q.trans r.symm)).elim
  · have same0 : j k = j 0 := j_eq.mpr (by simp)
    have same1 : j (k+1) = j 1 := j_eq.mpr (by simp)
    have := cap k
    rw [same0,same1,cap 0] at this
    have m : u k ∈ ({v,u 0} : Finset V) := by rw [this]; simp
    exact (Finset.mem_insert.mp m).resolve_left (away k) |> Finset.mem_singleton.mp
  · intro a ha
    obtain ⟨t,ht,rfl⟩ := onto ha
    rcases t with _ | t
    · refine ⟨k-1,by omega,?_⟩
      rw [← labels,show k-1+1 = k by omega,show j k = j 0 from j_eq.mpr (by simp)]
    · exact ⟨t,by omega,labels t⟩

/-- A fan of `k` triangles around a last vertex, without anything else. -/
def wheel (k : ℕ) (hk : 0 < k) : Mesh k (k+1) := fun t =>
  {Fin.last k,t.castSucc,(⟨(t.val+1)%k,Nat.mod_lt _ hk⟩ : Fin k).castSucc}

lemma wheel_fan (k : ℕ) (three : 3 ≤ k) : Fan (wheel k (by omega)) (Fin.last k) k
    (fun t => (⟨t%k,Nat.mod_lt _ (by omega)⟩ : Fin k).castSucc) := by
  refine ⟨three,?_,?_,?_,?_,?_⟩
  · intro i hi j hj e
    have := congrArg Fin.val (Fin.castSucc_injective k e)
    simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using this
  · simp
  · exact fun i _ => (Fin.castSucc_lt_last _).ne
  · intro i hi
    refine ⟨⟨i,hi⟩,?_⟩
    simp [wheel,Nat.mod_eq_of_lt hi]
  · intro j _
    refine ⟨j.val,j.isLt,?_⟩
    simp [wheel,Nat.mod_eq_of_lt j.isLt]

/-- The triangles of a fan fill a disc. The distance from the center records the coordinate at the
common vertex, so the vertex is the center and the open star is the interior. -/
theorem fan_disc (T : Triangulation I V X) {v : V} {k : ℕ} {u : ℕ → V} (h : Fan T.labels v k u) :
    ∃ F : C(D,X), IsEmbedding F ∧ (∀ z, coordinate T (F z) v = 1-‖z.val‖) ∧
      range F = ⋃ i ∈ incident T.labels v, tile T i := by
  have three := h.three
  have k0 : 0 < k := by omega
  let name : Fin (k+1) → V := Fin.lastCases v (fun t => u t.val)
  have nl : name (Fin.last k) = v := Fin.lastCases_last
  have nc (t : Fin k) : name t.castSucc = u t.val := Fin.lastCases_castSucc t
  have wrap {t} (ht : t < k) : u ((t+1)%k) = u (t+1) := by
    rcases (show t+1 ≤ k by omega).lt_or_eq with lt | e
    · rw [Nat.mod_eq_of_lt lt]
    · rw [e,Nat.mod_self,h.close]
  have inj : Injective name := by
    intro a b e
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b => rw [nl,nc] at e; exact (h.away _ b.isLt e.symm).elim
    | cast a =>
      induction b using Fin.lastCases with
      | last => rw [nl,nc] at e; exact (h.away _ a.isLt e).elim
      | cast b =>
        rw [nc,nc] at e
        exact congrArg Fin.castSucc (Fin.ext (h.inj _ a.isLt _ b.isLt e))
  have image (t : Fin k) : (wheel k k0 t).image name = {v,u t.val,u (t.val+1)} := by
    simp only [wheel,Finset.image_insert,Finset.image_singleton,nl,nc,wrap t.isLt]
  have face {i} (hi : v ∈ T.labels i) : ∃ t, T.labels i = (wheel k k0 t).image name := by
    obtain ⟨t,ht,e⟩ := h.all i hi
    exact ⟨⟨t,ht⟩,e.trans (image ⟨t,ht⟩).symm⟩
  have back (t : Fin k) : ∃ i, v ∈ T.labels i ∧ T.labels i = (wheel k k0 t).image name := by
    obtain ⟨i,e⟩ := h.here t.val t.isLt
    exact ⟨i,by rw [e]; simp,e.trans (image t).symm⟩
  let S : Set X := ⋃ i ∈ incident T.labels v, tile T i
  have finite : (incident T.labels v).Finite := by
    refine ((Set.finite_range fun t : Fin k => (wheel k k0 t).image name).preimage T.unique.injOn).subset ?_
    intro i hi
    obtain ⟨t,e⟩ := face hi
    exact ⟨t,e.symm⟩
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp (finite.isCompact_biUnion fun i _ => tile_compact T i)
  have mem (x : S) : ∃ i t, x.val ∈ tile T i ∧ T.labels i = (wheel k k0 t).image name := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp x.property
    obtain ⟨t,e⟩ := face hi
    exact ⟨i,t,hx,e⟩
  let g : S → MeshSpace (wheel k k0) := fun x => ⟨fun s => coordinate T x.val (name s),
    fun s => coordinate_nonneg T _ _,by
      obtain ⟨i,t,hx,e⟩ := mem x
      refine ⟨t,fun s hs => coordinate_off T hx ?_⟩
      rw [e,Finset.mem_image]
      rintro ⟨r,hr,q⟩
      exact hs (inj q ▸ hr),by
      obtain ⟨i,t,hx,e⟩ := mem x
      rw [← coordinate_total T hx,e,Finset.sum_image fun a _ b _ q => inj q]
      refine (Finset.sum_subset (Finset.subset_univ _) fun s _ hs => coordinate_off T hx ?_).symm
      rw [e,Finset.mem_image]
      rintro ⟨r,hr,q⟩
      exact hs (inj q ▸ hr)⟩
  have gc : Continuous g := by
    refine Continuous.subtype_mk (continuous_pi fun s => ?_) _
    exact (coordinate_cont T (name s)).comp continuous_subtype_val
  have gi : Injective g := by
    intro x y e
    have same (s) : coordinate T x.val (name s) = coordinate T y.val (name s) :=
      congrFun (congrArg Subtype.val e) s
    apply Subtype.ext
    apply coordinate_inj T
    funext w
    by_cases hw : ∃ s, name s = w
    · obtain ⟨s,rfl⟩ := hw
      exact same s
    · have off (z : S) : coordinate T z.val w = 0 := by
        obtain ⟨i,t,hz,e⟩ := mem z
        refine coordinate_off T hz ?_
        rw [e,Finset.mem_image]
        rintro ⟨r,_,q⟩
        exact hw ⟨r,q⟩
      rw [off x,off y]
  have gs : Surjective g := by
    intro w
    obtain ⟨t,off⟩ := w.property.2.1
    obtain ⟨i,vi,e⟩ := back t
    have at_ (s) : extend name w.val 0 (name s) = w.val s := inj.extend_apply _ _ _
    have out {r} (hr : ¬ ∃ s, name s = r) : extend name w.val 0 r = 0 := extend_apply' _ _ _ hr
    obtain ⟨x,hx,ex⟩ := coordinate_onto T i (extend name w.val 0)
      (fun r => by
        by_cases hr : ∃ s, name s = r
        · obtain ⟨s,rfl⟩ := hr
          rw [at_]; exact w.property.1 s
        · rw [out hr])
      (fun r hn => by
        by_cases hr : ∃ s, name s = r
        · obtain ⟨s,rfl⟩ := hr
          rw [at_]
          refine off s fun hs => hn ?_
          rw [e]; exact Finset.mem_image_of_mem _ hs
        · exact out hr)
      (by
        rw [e,Finset.sum_image fun a _ b _ q => inj q]
        simp only [at_]
        exact (Finset.sum_subset (Finset.subset_univ _) fun s _ hs => off s hs).trans w.property.2.2)
    refine ⟨⟨x,mem_iUnion₂.mpr ⟨i,vi,hx⟩⟩,Subtype.ext (funext fun s => ?_)⟩
    change coordinate T x (name s) = w.val s
    rw [ex,at_]
  let e : S ≃ₜ MeshSpace (wheel k k0) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨gi,gs⟩) gc
  obtain ⟨G,Gi,mid,full⟩ := (wheel_fan k three).disc
  have Gs : Surjective G := by
    rw [← range_eq_univ,full]
    refine eq_univ_of_forall fun w => ?_
    obtain ⟨t,off⟩ := w.property.2.1
    exact ⟨t,by simp [wheel],off⟩
  have Ge : IsEmbedding G := (G.continuous.isClosedEmbedding Gi).isEmbedding
  refine ⟨⟨fun z => (e.symm (G z)).val,continuous_subtype_val.comp (e.symm.continuous.comp G.continuous)⟩,
    IsEmbedding.subtypeVal.comp (e.symm.isEmbedding.comp Ge),fun z => ?_,?_⟩
  · rw [← mid z]
    change coordinate T (e.symm (G z)).val v = _
    have : (e (e.symm (G z))).val (Fin.last k) = coordinate T (e.symm (G z)).val (name (Fin.last k)) := rfl
    rw [nl] at this
    rw [← this,e.apply_symm_apply]
  · change range (Subtype.val ∘ (e.symm ∘ G)) = S
    rw [range_comp,(e.symm.surjective.comp Gs).range_eq,image_univ,Subtype.range_coe]

/-- Figure 4.42. The triangles meeting at a vertex of a triangulated surface fill a closed disc with
the vertex at its center, and its interior is an open neighborhood of the vertex. -/
theorem figure_4_42 {X : Type} [TopologicalSpace X] (T : Triangulation I V X) (h : TriangulatedSurface T)
    {v : V} (used : (incident T.labels v).Nonempty) :
    (∃ F : C(D,X), IsEmbedding F ∧ range F = (⋃ i ∈ incident T.labels v, tile T i) ∧
      coordinate T (F ⟨0,by simp⟩) v = 1 ∧ F '' {z | ‖z.val‖ < 1} = {x | 0 < coordinate T x v} ∧
      IsOpen (F '' {z | ‖z.val‖ < 1})) ∧
    ∀ x, 0 < coordinate T x v → RoundAt 2 x := by
  obtain ⟨k,u,fan⟩ := fan_of_star h used
  obtain ⟨F,emb,mid,full⟩ := fan_disc T fan
  have core : F '' {z | ‖z.val‖ < 1} = {x | 0 < coordinate T x v} := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      change 0 < coordinate T (F z) v
      rw [mid]; exact sub_pos.mpr hz
    · intro x hx
      obtain ⟨i,hi,hx'⟩ := in_tile T hx
      have : x ∈ range F := by rw [full]; exact mem_iUnion₂.mpr ⟨i,hi,hx'⟩
      obtain ⟨z,rfl⟩ := this
      change 0 < coordinate T (F z) v at hx
      rw [mid] at hx
      exact ⟨z,sub_pos.mp hx,rfl⟩
  have opened : IsOpen (F '' {z | ‖z.val‖ < 1}) := by
    rw [core]; exact isOpen_lt continuous_const (coordinate_cont T v)
  refine ⟨⟨F,emb,full,by rw [mid]; simp,core,opened⟩,fun x hx => ?_⟩
  have hx : x ∈ F '' {z | ‖z.val‖ < 1} := by rw [core]; exact hx
  obtain ⟨z,hz,rfl⟩ := hx
  have hO : IsOpen {w : ℂ | ‖w‖ < 1} := isOpen_lt continuous_norm continuous_const
  let j : {w : ℂ | ‖w‖ < 1} → X := fun w => F ⟨w.val,mem_closedBall_zero_iff.mpr (le_of_lt w.property)⟩
  have ie : IsEmbedding j := emb.comp
    (IsEmbedding.codRestrict (e := (Subtype.val : {w : ℂ | ‖w‖ < 1} → ℂ)) IsEmbedding.subtypeVal _
      fun w => mem_closedBall_zero_iff.mpr (le_of_lt w.property))
  have ro : IsOpen (range j) := by
    convert opened using 1
    ext x
    constructor
    · rintro ⟨w,rfl⟩; exact ⟨_,w.property,rfl⟩
    · rintro ⟨w,hw,rfl⟩; exact ⟨⟨w.val,hw⟩,rfl⟩
  exact round_push ⟨ie,ro⟩ (round_plane hO ⟨z.val,hz⟩)
abbrev VertexNeighborhood := @figure_4_42

/-- The combinatorial conditions of Definition 4.11 give a surface, for infinite families as well. -/
theorem triangulated_surface {X : Type} [TopologicalSpace X] (T : Triangulation I V X)
    (h : TriangulatedSurface T) : Surface X := by
  constructor
  · have c : Continuous fun x v => coordinate T x v := continuous_pi fun v => coordinate_cont T v
    exact T2Space.of_injective_continuous (fun x y e => coordinate_inj T e) c
  · intro x
    obtain ⟨i,hx⟩ := mem_iUnion.mp (T.cover ▸ mem_univ x : x ∈ ⋃ i, range (T.chart i))
    obtain ⟨v,hv,pos⟩ : ∃ v ∈ T.labels i, 0 < coordinate T x v := by
      by_contra! none
      have := Finset.sum_nonpos none
      rw [coordinate_total T hx] at this
      linarith
    exact (figure_4_42 T h ⟨i,hv⟩).2 x pos

end
end Kinsey.TopologyOfSurfaces.Chapter04
