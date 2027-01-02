import Kinsey.TopologyOfSurfaces.Chapter04.SumModels
import Kinsey.TopologyOfSurfaces.Chapter04.MeshWords
import Kinsey.TopologyOfSurfaces.Chapter04.Incidence

/-! Development of a finite closed triangulated surface into one polygon (Theorem 4.14, Step 1). -/

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03 Set Function

variable {m n : ℕ}

/-- The boundary words of the triangles in a list. -/
def triangles (T : Fin m → Corners n) : List Word := List.ofFn fun i => reading (T i)

private lemma mesh_words (W : List Word) (hm : W.length = m) (T : Fin m → Corners n) (L : Mesh m n)
    (fan : Fin n → List (Fin m)) (up : ∀ i, Rising (T i))
    (hW : ∀ i : Fin W.length, W.get i = reading (T (i.cast hm)))
    (hL : ∀ i, L i = corners (T i)) (thin : ∀ i j, i ≠ j → (L i ∩ L j).card ≤ 2)
    (fans : ∀ v, (∀ i, i ∈ fan v ↔ v ∈ L i) ∧ linked L (fan v) = true) :
    Nonempty (MeshSpace L ≃ₜ Pasted W) := by
  subst hm
  exact mesh_word W T L fan up hW hL thin fans

/-- A triangle list whose stars are fans is the space pasted from its triangles. -/
theorem mesh_triangles (T : Fin m → Corners n) (L : Mesh m n)
    (fan : Fin n → List (Fin m)) (up : ∀ i, Rising (T i))
    (hL : ∀ i, L i = corners (T i)) (thin : ∀ i j, i ≠ j → (L i ∩ L j).card ≤ 2)
    (fans : ∀ v, (∀ i, i ∈ fan v ↔ v ∈ L i) ∧ linked L (fan v) = true) :
    Nonempty (MeshSpace L ≃ₜ Pasted (triangles T)) := by
  refine mesh_words (triangles T) List.length_ofFn T L fan up ?_ hL thin fans
  intro i
  simp only [triangles,List.get_ofFn]

lemma rising_triple {s : Finset (Fin n)} (h : s.card = 3) : ∃ p : Corners n, Rising p ∧ s = corners p := by
  let f := s.orderEmbOfFin h
  refine ⟨(f 0,f 1,f 2),⟨f.strictMono (by decide),f.strictMono (by decide)⟩,?_⟩
  ext v
  have := Set.ext_iff.mp (Finset.range_orderEmbOfFin s h) v
  rw [← Finset.mem_coe,← this]
  simp only [corners,Finset.mem_insert,Finset.mem_singleton,mem_range]
  constructor
  · rintro ⟨i,rfl⟩; fin_cases i <;> simp [f]
  · rintro (rfl | rfl | rfl) <;> exact ⟨_,rfl⟩

lemma linked_of {L : Mesh m n} : ∀ l : List (Fin m), l.IsChain (adjacent L) → linked L l = true
  | [],_ => rfl
  | [_],_ => rfl
  | a :: b :: l,h => by
    obtain ⟨h1,h2⟩ := List.isChain_cons_cons.mp h
    rw [linked,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨h1,linked_of _ h2⟩

lemma tally_flatten (a : ℕ) (W : List Word) : tally a W.flatten = (W.map (tally a)).sum := by
  induction W with
  | nil => rfl
  | cons w W ih => rw [List.flatten_cons,tally_append,ih,List.map_cons,List.sum_cons]

lemma name_parts {a b c d : Fin n} (h : name a b = name c d) : a = c ∧ b = d := by
  have n0 : 0 < n := by have := a.isLt; omega
  have h1 := congrArg (· / n) h
  have h2 := congrArg (· % n) h
  simp only [name,Nat.mul_add_mod_of_lt b.isLt,Nat.mul_add_mod_of_lt d.isLt] at h2
  rw [name,name,Nat.add_comm (_*n),Nat.add_comm (_*n)] at h1
  simp only [Nat.add_mul_div_right _ _ n0,Nat.div_eq_of_lt b.isLt,Nat.div_eq_of_lt d.isLt] at h1
  exact ⟨Fin.ext (by omega),Fin.ext h2⟩

lemma tally_reading {p : Corners n} (h : Rising p) {a b : Fin n} (ab : a < b) :
    tally (name a b) (reading p) = if a ∈ corners p ∧ b ∈ corners p then 1 else 0 := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨xy,yz⟩ := h
  dsimp only at xy yz
  have key (c d : Fin n) : name c d = name a b ↔ c = a ∧ d = b :=
    ⟨name_parts,fun ⟨h1,h2⟩ => by rw [h1,h2]⟩
  simp only [reading,tally_cons,tally_nil,corners,Finset.mem_insert,Finset.mem_singleton,key]
  simp only [Fin.ext_iff,Fin.lt_def] at *
  split_ifs <;> omega

lemma sides_paired {T : Fin m → Corners n} (up : ∀ i, Rising (T i))
    (h : ClosedSurfaceIncidence (fun i => corners (T i))) : Paired (triangles T).flatten := by
  apply paired_of
  intro k hk
  obtain ⟨w,hw,hk⟩ := List.mem_flatten.mp hk
  obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hw
  obtain ⟨a,b,ab,ha,hb,e⟩ : ∃ a b, a < b ∧ a ∈ corners (T i) ∧ b ∈ corners (T i) ∧ k.label = name a b := by
    obtain ⟨u1,u2⟩ := up i
    simp only [reading,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨_,_,u1,by simp [corners],by simp [corners],rfl⟩
    · exact ⟨_,_,u2,by simp [corners],by simp [corners],rfl⟩
    · exact ⟨_,_,u1.trans u2,by simp [corners],by simp [corners],rfl⟩
  have two := degree_two h ab.ne (i := i) ha hb
  rw [e,tally_flatten,triangles,List.map_ofFn,List.sum_ofFn]
  simp only [comp_def,tally_reading (up _) ab]
  rw [← two,edgeCount,Finset.card_filter]

/-- Figure 4.45. The triangles of a finite connected closed triangulated surface can be laid out
one after another, each new one along an edge, to form one polygon with sides glued in pairs. -/
theorem develop_mesh (hm : 0 < m) {L : Mesh m n} (h : ClosedSurfaceIncidence L)
    (hc : ConnectedSpace (MeshSpace L)) :
    ∃ v, v ≠ [] ∧ Paired v ∧ Nonempty (MeshSpace L ≃ₜ Pasted [v]) := by
  choose T up hT using fun i => rising_triple (h.1 i)
  obtain rfl : L = fun i => corners (T i) := funext hT
  have star (v : Fin n) : ∃ l : List (Fin m), (∀ i, i ∈ l ↔ v ∈ corners (T i)) ∧
      linked (fun i => corners (T i)) l = true := by
    rcases (incident (fun i => corners (T i)) v).eq_empty_or_nonempty with e | ne
    · exact ⟨[],fun i => ⟨fun h => absurd h List.not_mem_nil,
        fun h => absurd h (Set.eq_empty_iff_forall_notMem.mp e i)⟩,rfl⟩
    · obtain ⟨i,l,_,hs,hl⟩ := h.2.2.2 v ne
      refine ⟨i :: l,hs,linked_of _ ?_⟩
      rw [← List.cons_append] at hl
      exact hl.left_of_append
  choose fan fans using star
  have thin (i j : Fin m) (ij : i ≠ j) : (corners (T i) ∩ corners (T j)).card ≤ 2 := by
    by_contra! big
    have a : corners (T i) ∩ corners (T j) = corners (T i) :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h.1 i]; omega)
    have b : corners (T i) ∩ corners (T j) = corners (T j) :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h.1 j]; omega)
    exact ij (h.2.1 (a.symm.trans b))
  obtain ⟨e⟩ := mesh_triangles T _ fan up (fun _ => rfl) thin fans
  have pr := sides_paired up h
  have pc : PreconnectedSpace (Pasted (triangles T)) := by
    letI := hc
    exact e.surjective.denseRange.preconnectedSpace e.continuous
  have long : ∀ v ∈ triangles T, 2 ≤ v.length := by
    intro v hv
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hv
    simp [reading]
  have ne : triangles T ≠ [] := by
    rw [← List.length_pos_iff,triangles,List.length_ofFn]; exact hm
  obtain ⟨w,R,eW⟩ := List.exists_cons_of_ne_nil ne
  rw [eW] at e pr pc long
  obtain ⟨v,v0,vp,⟨f⟩⟩ := develop R.length w R rfl (long w (by simp))
    (fun v hv => long v (by simp [hv])) pr pc
  exact ⟨v,v0,vp,⟨e.trans f⟩⟩

/-- The triangulated case of Theorem 4.14: a connected space with a finite closed surface
triangulation is a closed surface of one of the three standard kinds. Every compact surface has
such a triangulation (`p083_l04`), which gives Theorem 4.14 in `Chapter05.SurfaceClassification`. -/
theorem triangulated_standard {X : Type} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
    (T : Triangulation (Fin m) (Fin n) X) (h : TriangulatedSurface T) :
    Surface X ∧ CompactSpace X ∧ Standard X := by
  obtain ⟨e⟩ := meshCoordinates T
  have c : ConnectedSpace (MeshSpace T.labels) := e.surjective.connectedSpace e.continuous
  have hm : 0 < m := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨i,_⟩ := iUnion_eq_univ_iff.mp T.cover x
    exact i.pos
  obtain ⟨v,v0,vp,⟨f⟩⟩ := develop_mesh hm h c
  obtain ⟨s,k,_,st⟩ := polygon_surface vp v0
  exact ⟨Surface.pull (e.trans f) s,(e.trans f).symm.compactSpace,st.congr (e.trans f)⟩
abbrev TriangulatedSurfacesAreStandard := @triangulated_standard

end Kinsey.TopologyOfSurfaces.Chapter04.Words
