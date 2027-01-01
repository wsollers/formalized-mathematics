import Kinsey.TopologyOfSurfaces.Chapter04.Compact

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set
noncomputable section

variable {I V X : Type*} [DecidableEq V] [TopologicalSpace X]

/-- Store the most recently placed face at the head. Only the seed may
be placed without attaching to an earlier face. -/
inductive Growing (L : I → Finset V) : List I → Prop
  | nil : Growing L []
  | add {i l} : Growing L l → i ∉ l →
      (l = [] ∨ ∃ j ∈ l, adjacent L j i) → Growing L (i :: l)

def OrderedByEdges (L : I → Finset V) := ∃ l, Growing L l ∧ ∀ i, i ∈ l

lemma Growing.nodup {L : I → Finset V} {l : List I} (h : Growing L l) : l.Nodup := by
  induction h with
  | nil => simp
  | add _ hi _ ih => exact List.nodup_cons.mpr ⟨hi,ih⟩

theorem p084_l07 {L : I → Finset V} (h : OrderedByEdges L) : Finite I := by
  obtain ⟨l,_,hl⟩ := h
  exact finite_univ_iff.mp (l.finite_toSet.subset fun i _ => hl i)
abbrev FiniteOrderRequiresFiniteFamily := @p084_l07

variable (T : Triangulation I V X)

lemma tile_connected (i : I) : IsConnected (tile T i) := by
  have hn : (T.labels i).Nonempty := Finset.card_pos.mp (by rw [T.three]; decide)
  letI : Nonempty ↥(T.labels i) := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  exact isConnected_range (T.continuous i)

lemma growing_connected {l : List I} (h : Growing T.labels l) :
    IsPreconnected (⋃ i ∈ l, tile T i) := by
  induction h with
  | nil => simpa using (isPreconnected_empty : IsPreconnected (∅ : Set X))
  | @add i l _ _ hstep ih =>
    have he : (⋃ j ∈ i :: l, tile T j) = tile T i ∪ ⋃ j ∈ l, tile T j := by
      ext x
      simp only [mem_iUnion,List.mem_cons,Set.mem_union]
      grind
    rw [he]
    rcases hstep with rfl | ⟨j,hj,ha⟩
    · simpa using (tile_connected T i).isPreconnected
    · obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (T.labels j ∩ T.labels i).card from
        lt_of_lt_of_eq (by decide : 0 < 2) ha.symm)
      obtain ⟨x,hxj,hxi⟩ := (tile_inter T j i).mpr ⟨v,Finset.mem_inter.mp hv⟩
      exact (tile_connected T i).isPreconnected.union x hxi (mem_biUnion hj hxj) ih

theorem p084_l19 (ord : OrderedByEdges T.labels) : PreconnectedSpace X := by
  obtain ⟨l,h,hl⟩ := ord
  have he : (⋃ i ∈ l, tile T i) = univ := by
    simp only [hl,iUnion_true,tile]
    exact T.cover
  exact ⟨he ▸ growing_connected T h⟩
abbrev EdgeOrderImpliesConnected := @p084_l19

/-- Any two triangles sharing a vertex agree on a predicate constant
across each shared edge. A pinched pair of stars would break this. -/
theorem figure_4_43 (hs : TriangulatedSurface T) (P : I → Prop)
    (step : ∀ i j, adjacent T.labels i j → (P i ↔ P j))
    {i j : I} (h : (tile T i ∩ tile T j).Nonempty) : P i ↔ P j := by
  obtain ⟨v,hi,hj⟩ := (tile_inter T i j).mp h
  obtain ⟨a,l,_,hall,hc⟩ := hs.2.2.2 v ⟨i,hi⟩
  have chain : (a :: (l ++ [a])).IsChain (fun r s => P r = P s) :=
    hc.imp (fun r s hrs => propext (step r s hrs))
  letI : Trans (fun r s => P r = P s) (fun r s => P r = P s)
      (fun r s => P r = P s) := ⟨fun h₁ h₂ => h₁.trans h₂⟩
  have same (b : I) (hb : v ∈ T.labels b) : P a = P b := by
    rcases List.mem_cons.mp ((hall b).mpr hb) with rfl | hbl
    · rfl
    · exact chain.rel_cons (List.mem_append_left _ hbl)
  exact Iff.of_eq ((same i hi).symm.trans (same j hj))
abbrev VertexFanCannotSplit := @figure_4_43

lemma cut_edge [Finite I] [T2Space X] (hc : PreconnectedSpace X)
    (hs : TriangulatedSurface T) (S : Set I) (ha : S.Nonempty) (hb : Sᶜ.Nonempty) :
    ∃ i ∈ S, ∃ j ∉ S, adjacent T.labels i j := by
  classical
  let U (s : Set I) := ⋃ i ∈ s, tile T i
  have cl (s : Set I) : IsClosed (U s) :=
    s.toFinite.isClosed_biUnion fun i _ => (isCompact_range (T.continuous i)).isClosed
  have cover : univ ⊆ U S ∪ U Sᶜ := by
    intro x hx
    rw [← T.cover] at hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    by_cases h : i ∈ S
    · exact Or.inl (mem_biUnion h hi)
    · exact Or.inr (mem_biUnion (show i ∈ Sᶜ from h) hi)
  have ne (s : Set I) (h : s.Nonempty) : (univ ∩ U s).Nonempty := by
    obtain ⟨i,hi⟩ := h
    obtain ⟨x,hx⟩ := (tile_connected T i).nonempty
    exact ⟨x,trivial,mem_biUnion hi hx⟩
  obtain ⟨x,_,hx,hy⟩ := isPreconnected_closed_iff.mp hc.isPreconnected_univ _ _
    (cl S) (cl Sᶜ) cover (ne _ ha) (ne _ hb)
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hx
  obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hy
  by_contra! hn
  have step (a b : I) (h : adjacent T.labels a b) : a ∈ S ↔ b ∈ S :=
    ⟨fun h₁ => Classical.byContradiction fun h₂ => hn a h₁ b h₂ h,
     fun h₁ => Classical.byContradiction fun h₂ => hn b h₁ a h₂ ((adjacent_comm _ _ _).mp h)⟩
  exact hj ((figure_4_43 T hs (· ∈ S) step (i := i) (j := j) ⟨x,hi',hj'⟩).mp hi)

-- `[Finite I]` (a compact surface) added because of Errata Kinsey-003
theorem theorem_4_13_corrected [Finite I] [T2Space X] (hs : TriangulatedSurface T) :
    PreconnectedSpace X ↔ OrderedByEdges T.labels := by
  classical
  refine ⟨fun hc => ?_,p084_l19 T⟩
  letI := Fintype.ofFinite I
  suffices grow : ∀ n : ℕ, ∀ l : List I, Growing T.labels l →
      Fintype.card I ≤ n + l.length → OrderedByEdges T.labels by
    exact grow (Fintype.card I) [] .nil (by simp)
  intro n
  induction n with
  | zero =>
    intro l hl h
    refine ⟨l,hl,fun i => ?_⟩
    by_contra hn
    have := (List.nodup_cons.mpr ⟨hn,hl.nodup⟩).length_le_card
    simp only [List.length_cons] at this
    omega
  | succ n ih =>
    intro l hl h
    by_cases hall : ∀ i, i ∈ l
    · exact ⟨l,hl,hall⟩
    push Not at hall
    obtain ⟨i,hi⟩ := hall
    cases l with
    | nil => exact ih [i] (.add .nil hi (.inl rfl)) (by simpa using h)
    | cons a l =>
      obtain ⟨j,hj,k,hk,e⟩ := cut_edge T hc hs {x | x ∈ a :: l}
        ⟨a,List.mem_cons_self⟩ ⟨i,hi⟩
      exact ih (k :: a :: l) (.add hl hk (.inr ⟨j,hj,e⟩))
        (by simp only [List.length_cons] at *; omega)
abbrev ConnectedIffFiniteEdgeGrowth := @theorem_4_13_corrected

theorem theorem_4_13_counterexample :
    Surface (Chapter02.Point 2) ∧ ConnectedSpace (Chapter02.Point 2) ∧
    ∀ (I V : Type) [DecidableEq V] (T : Triangulation I V (Chapter02.Point 2)),
      ¬ OrderedByEdges T.labels := by
  refine ⟨p071_l07 2,inferInstance,fun I V _ T h => ?_⟩
  exact (not_compactSpace_iff.mpr inferInstance) ((theorem_4_12 T).mpr (p084_l07 h))
abbrev ConnectedPlaneHasNoFiniteOrdering := theorem_4_13_counterexample

end
end Kinsey.TopologyOfSurfaces.Chapter04
