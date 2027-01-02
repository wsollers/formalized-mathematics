import Kinsey.TopologyOfSurfaces.Chapter04.DiscSystems
import Kinsey.TopologyOfSurfaces.Chapter04.Pasting

/-!
Finitely many closed curves crossing finitely often form a graph. Each closed curve inside the
graph passes along a cyclic word of its edges.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04.Nets
open Set Function Topology Metric Chapter10.Tiling
noncomputable section

variable {X : Type*} [TopologicalSpace X] {V Γ A S T : Set X}

def Edge (V A : Set X) : Prop := ∃ p q, Arc A p q ∧ A ∩ V = {p,q}

def Edged (V S : Set X) : Prop := ∃ 𝓔 : Set (Set X), 𝓔.Finite ∧ (∀ A ∈ 𝓔, Edge V A) ∧
  ⋃₀ 𝓔 = S ∧ 𝓔.Pairwise fun A B => A ∩ B ⊆ V

lemma Edged.union (h : Edged V S) (k : Edged V T) (meet : S ∩ T ⊆ V) : Edged V (S ∪ T) := by
  obtain ⟨𝓔,f,c,rfl,a⟩ := h
  obtain ⟨𝓕,g,d,rfl,b⟩ := k
  refine ⟨𝓔 ∪ 𝓕,f.union g,fun U => Or.rec (c U) (d U),sUnion_union _ _,?_⟩
  rintro A (hA | hA) B (hB | hB) ne
  · exact a hA hB ne
  · exact fun x hx => meet ⟨⟨A,hA,hx.1⟩,B,hB,hx.2⟩
  · exact fun x hx => meet ⟨⟨B,hB,hx.2⟩,A,hA,hx.1⟩
  · exact b hA hB ne

lemma arc_edged [T2Space X] {p q : X} (a : Arc A p q) (hp : p ∈ V) (hq : q ∈ V)
    (fin : (A ∩ V).Finite) : Edged V A := by
  induction n : (A ∩ V).ncard using Nat.strong_induction_on generalizing A p q with
  | _ n ih =>
    by_cases k : A ∩ V ⊆ {p,q}
    · refine ⟨{A},finite_singleton A,?_,sUnion_singleton A,pairwise_singleton _ _⟩
      rintro _ rfl
      refine ⟨p,q,a,k.antisymm ?_⟩
      rintro _ (rfl | rfl)
      · exact ⟨a.left,hp⟩
      · exact ⟨a.right,hq⟩
    obtain ⟨r,⟨rA,rV⟩,nr⟩ := not_subset.mp k
    obtain ⟨B,C,b,c,meet,rfl⟩ := a.cut rA (fun e => nr (Or.inl e)) fun e => nr (Or.inr e)
    subst n
    have sB : B ∩ V ⊆ (B ∪ C) ∩ V := inter_subset_inter_left _ subset_union_left
    have sC : C ∩ V ⊆ (B ∪ C) ∩ V := inter_subset_inter_left _ subset_union_right
    have h1 := ih _ (ncard_lt_ncard (sB.ssubset_of_ne fun e => by
      have : q ∈ B ∩ V := e ▸ ⟨Or.inr c.right,hq⟩
      exact c.ne (meet ⟨this.1,c.right⟩).symm) fin) b hp rV (fin.subset sB) rfl
    have h2 := ih _ (ncard_lt_ncard (sC.ssubset_of_ne fun e => by
      have : p ∈ C ∩ V := e ▸ ⟨Or.inl b.left,hp⟩
      exact b.ne (meet ⟨b.left,this.1⟩)) fin) c rV hq (fin.subset sC) rfl
    exact h1.union h2 (meet.trans (singleton_subset_iff.mpr rV))

lemma loop_edged [T2Space X] (l : Loop S) (fin : (S ∩ V).Finite) (two : (S ∩ V).Nontrivial) :
    Edged V S := by
  obtain ⟨p,hp,q,hq,ne⟩ := two
  obtain ⟨A,B,a,b,meet,rfl⟩ := l.split hp.1 hq.1 ne
  exact (arc_edged a hp.2 hq.2 (fin.subset (inter_subset_inter_left _ subset_union_left))).union
    (arc_edged b hp.2 hq.2 (fin.subset (inter_subset_inter_left _ subset_union_right)))
    (meet.trans (by rintro _ (rfl | rfl); exacts [hp.2,hq.2]))

lemma Edged.iUnion {ι : Type*} [Finite ι] {T : ι → Set X} (h : ∀ i, Edged V (T i))
    (meet : ∀ i j, i ≠ j → T i ∩ T j ⊆ V) : Edged V (⋃ i, T i) := by
  classical
  have := Fintype.ofFinite ι
  have grow (s : Finset ι) : Edged V (⋃ i ∈ s, T i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨∅,finite_empty,by simp,by simp,by simp⟩
    | @insert j s hj ih =>
      rw [Finset.set_biUnion_insert]
      refine (h j).union ih ?_
      rintro x ⟨a,b⟩
      obtain ⟨i,hi,b⟩ := mem_iUnion₂.mp b
      exact meet j i (by rintro rfl; exact hj hi) ⟨a,b⟩
  simpa using grow Finset.univ

/-- A graph on the vertices `V`, with numbered and directed edges. -/
structure Web (V Γ : Set X) (n : ℕ) (e : ℕ → C(unitInterval,X)) : Prop where
  inj : ∀ c < n, Injective (e c)
  first : ∀ c < n, e c 0 ∈ V
  last : ∀ c < n, e c 1 ∈ V
  inner : ∀ c < n, ∀ t, e c t ∈ V → t = 0 ∨ t = 1
  apart : ∀ c < n, ∀ d < n, ∀ s t, e c s = e d t → e c s ∉ V → c = d
  cover : ⋃ c < n, range (e c) = Γ

lemma Edged.web [Nonempty X] (h : Edged V Γ) : ∃ n e, Web V Γ n e := by
  classical
  obtain ⟨𝓔,fin,edges,rfl,apart⟩ := h
  have := fin.to_subtype
  obtain ⟨n,⟨f⟩⟩ := Finite.exists_equiv_fin 𝓔
  have pick (c : ℕ) : ∃ γ : C(unitInterval,X), ∀ h : c < n, Injective γ ∧ γ 0 ∈ V ∧ γ 1 ∈ V ∧
      (∀ t, γ t ∈ V → t = 0 ∨ t = 1) ∧ range γ = f.symm ⟨c,h⟩ := by
    by_cases h : c < n
    · obtain ⟨p,q,⟨γ,i,rfl,rfl,r⟩,m⟩ := edges _ (f.symm ⟨c,h⟩).2
      refine ⟨γ,fun _ => ⟨i,(m.superset (Or.inl rfl)).2,(m.superset (Or.inr rfl)).2,fun t ht => ?_,r⟩⟩
      exact (m.subset ⟨r ▸ ⟨t,rfl⟩,ht⟩).imp (fun e => i e) fun e => i e
    · exact ⟨.const _ (Classical.arbitrary X),fun k => (h k).elim⟩
  choose e he using pick
  refine ⟨n,e,fun c h => (he c h).1,fun c h => (he c h).2.1,fun c h => (he c h).2.2.1,
    fun c h => (he c h).2.2.2.1,?_,?_⟩
  · intro c hc d hd s t k nV
    by_contra ne
    have a : e c s ∈ (f.symm ⟨c,hc⟩ : Set X) := (he c hc).2.2.2.2 ▸ ⟨s,rfl⟩
    have b : e c s ∈ (f.symm ⟨d,hd⟩ : Set X) := (he d hd).2.2.2.2 ▸ ⟨t,k.symm⟩
    exact nV (apart (f.symm _).2 (f.symm _).2 (fun e =>
      ne (congrArg Fin.val (f.symm.injective (Subtype.ext e)))) ⟨a,b⟩)
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨c,hc,hx⟩
      exact ⟨_,(f.symm ⟨c,hc⟩).2,(he c hc).2.2.2.2 ▸ hx⟩
    · rintro ⟨A,hA,hx⟩
      refine ⟨f ⟨A,hA⟩,(f ⟨A,hA⟩).2,?_⟩
      rw [(he _ (f ⟨A,hA⟩).2).2.2.2.2]
      simpa using hx

variable {n : ℕ} {e : ℕ → C(unitInterval,X)}

/-- A connected part of the graph without vertices lies in one edge. -/
lemma Web.one [T2Space X] (W : Web V Γ n e) (c : IsPreconnected T) (ne : T.Nonempty) (sub : T ⊆ Γ)
    (off : ∀ x ∈ T, x ∉ V) : ∃ c < n, T ⊆ range (e c) := by
  obtain ⟨x,hx⟩ := ne
  have cov : ∀ y ∈ T, ∃ c < n, y ∈ range (e c) := fun y hy => by
    have := W.cover.superset (sub hy)
    simpa only [mem_iUnion,exists_prop] using this
  obtain ⟨c',hc,xc⟩ := cov x hx
  refine ⟨c',hc,?_⟩
  by_contra k
  obtain ⟨y,hy,yc⟩ := not_subset.mp k
  let R : Set X := ⋃ d ∈ {d | d < n ∧ d ≠ c'}, range (e d)
  have R0 : IsClosed R := ((finite_lt_nat n).subset fun d h => h.1).isClosed_biUnion fun d _ =>
    (isCompact_range (e d).continuous).isClosed
  have all : T ⊆ range (e c') ∪ R := fun z hz => by
    obtain ⟨d,hd,zd⟩ := cov z hz
    by_cases m : d = c'
    · exact Or.inl (m ▸ zd)
    · exact Or.inr (mem_iUnion₂.mpr ⟨d,⟨hd,m⟩,zd⟩)
  obtain ⟨z,hz,⟨s,rfl⟩,m⟩ := isPreconnected_closed_iff.mp c _ _
    (isCompact_range (e c').continuous).isClosed R0 all ⟨x,hx,xc⟩ ⟨y,hy,(all hy).resolve_left yc⟩
  obtain ⟨d,hd,t,ht⟩ := mem_iUnion₂.mp m
  exact hd.2 (W.apart _ hc _ hd.1 _ _ ht.symm (off _ hz)).symm

/-- An arc between neighbouring vertices is an edge. -/
lemma Web.edge [T2Space X] (W : Web V Γ n e) {p q : X} (a : Arc A p q) (sub : A ⊆ Γ)
    (m : A ∩ V ⊆ {p,q}) (hp : p ∈ V) (hq : q ∈ V) : ∃ c < n, range (e c) = A ∧
      ((e c 0 = p ∧ e c 1 = q) ∨ (e c 1 = p ∧ e c 0 = q)) := by
  have ne := a.ne
  have cA := a.connected
  obtain ⟨γ,i,rfl,rfl,rfl⟩ := a
  have mid : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  obtain ⟨c,hc,k⟩ := W.one (T := γ '' Ioo 0 1) (isPreconnected_Ioo.image γ γ.continuous.continuousOn)
    ⟨_,⟨1/2,mid⟩,⟨Subtype.mk_lt_mk.mpr (by norm_num),Subtype.mk_lt_mk.mpr (by norm_num)⟩,rfl⟩
    ((image_subset_range _ _).trans sub) (by
      rintro _ ⟨t,ht,rfl⟩ v
      rcases m ⟨⟨t,rfl⟩,v⟩ with e | e
      · exact ht.1.ne' (i e)
      · exact ht.2.ne (i e))
  have dense : closure (Ioo (0:unitInterval) 1) = univ := by
    rw [closure_Ioo zero_ne_one]
    exact eq_univ_of_forall fun t => ⟨t.2.1,t.2.2⟩
  have all : range γ ⊆ range (e c) := by
    rw [range_subset_iff]
    intro t
    have : t ∈ closure (Ioo (0:unitInterval) 1) := by rw [dense]; trivial
    exact (map_mem_closure γ.continuous this fun s hs => k ⟨s,hs,rfl⟩) |>
      (isCompact_range (e c).continuous).isClosed.closure_eq.subset
  obtain ⟨s,hs⟩ := all ⟨0,rfl⟩
  obtain ⟨t,ht⟩ := all ⟨1,rfl⟩
  have ends : (e c 0 = γ 0 ∧ e c 1 = γ 1) ∨ (e c 1 = γ 0 ∧ e c 0 = γ 1) := by
    rcases W.inner c hc s (hs ▸ hp) with rfl | rfl <;>
      rcases W.inner c hc t (ht ▸ hq) with rfl | rfl
    · exact (ne (hs.symm.trans ht)).elim
    · exact Or.inl ⟨hs,ht⟩
    · exact Or.inr ⟨hs,ht⟩
    · exact (ne (hs.symm.trans ht)).elim
  refine ⟨c,hc,?_,ends⟩
  have whole : Arc (range (e c)) (e c 0) (e c 1) := ⟨e c,W.inj c hc,rfl,rfl,rfl⟩
  refine (whole.whole cA all ?_ ?_).symm
  · rcases ends with h | h
    · exact h.1 ▸ ⟨0,rfl⟩
    · exact h.2 ▸ ⟨1,rfl⟩
  · rcases ends with h | h
    · exact h.2 ▸ ⟨1,rfl⟩
    · exact h.1 ▸ ⟨0,rfl⟩

/-- A closed curve in the graph passes at least two vertices. -/
lemma Web.two [T2Space X] (W : Web V Γ n e) (l : Loop S) (sub : S ⊆ Γ) : (S ∩ V).Nontrivial := by
  by_contra few
  rw [not_nontrivial_iff] at few
  obtain ⟨f,hf,i,rfl⟩ := l.map
  obtain ⟨u,hu⟩ : ∃ u, ∀ x ∈ range f, x ≠ f u → x ∉ V := by
    rcases few.eq_empty_or_singleton with e | ⟨p,e⟩
    · exact ⟨1,fun x hx _ k => (e.subset ⟨hx,k⟩ : x ∈ (∅ : Set X))⟩
    · obtain ⟨u,rfl⟩ := (e ▸ mem_singleton p : p ∈ range f ∩ V).1
      exact ⟨u,fun x hx ne k => ne (e.subset ⟨hx,k⟩)⟩
  obtain ⟨x,hx,ne⟩ := (loop_nontrivial l).exists_ne (f u)
  obtain ⟨c,hc,k⟩ := W.one (loop_punctured l (f u)) ⟨x,hx,ne⟩ (sdiff_subset.trans sub)
    fun x hx => hu x hx.1 hx.2
  have : Nontrivial Circle := by
    obtain ⟨_,⟨v,rfl⟩,ne⟩ := (loop_nontrivial l).exists_ne (f u)
    exact ⟨v,u,fun e => ne (congrArg f e)⟩
  have all : range f ⊆ range (e c) := by
    rw [range_subset_iff]
    intro v
    exact (map_mem_closure hf (dense_compl_singleton u v)
      fun w hw => k ⟨⟨w,rfl⟩,fun e => hw (i e)⟩) |>
      (isCompact_range (e c).continuous).isClosed.closure_eq.subset
  obtain ⟨x,hx,y,hy,ne⟩ := loop_nontrivial l
  obtain ⟨A,B,a,b,meet,cov⟩ := l.split hx hy ne
  have ie := (e c).continuous.isClosedEmbedding (W.inj c hc)
  have pre {A} (h : IsPreconnected A) (s : A ⊆ range (e c)) : IsPreconnected (e c ⁻¹' A) := by
    rw [← ie.isInducing.isPreconnected_image,image_preimage_eq_of_subset s]
    exact h
  have pA := pre a.connected ((cov ▸ subset_union_left).trans all)
  have pB := pre b.connected ((cov ▸ subset_union_right).trans all)
  obtain ⟨s,rfl⟩ := all hx
  obtain ⟨t,rfl⟩ := all hy
  have go {s t : unitInterval} (lt : s < t) (a : Icc s t ⊆ e c ⁻¹' A) (b : Icc s t ⊆ e c ⁻¹' B) :
      ∃ m, m ≠ s ∧ m ≠ t ∧ e c m ∈ A ∩ B := by
    obtain ⟨m,h1,h2⟩ := exists_between lt
    exact ⟨m,h1.ne',h2.ne,a ⟨h1.le,h2.le⟩,b ⟨h1.le,h2.le⟩⟩
  rcases lt_or_gt_of_ne fun h : s = t => ne (congrArg (e c) h) with lt | lt
  · obtain ⟨m,h1,h2,h⟩ := go lt (pA.Icc_subset a.left a.right) (pB.Icc_subset b.left b.right)
    exact (meet h).elim (fun e => h1 (W.inj c hc e)) fun e => h2 (W.inj c hc e)
  · obtain ⟨m,h1,h2,h⟩ := go lt (pA.Icc_subset a.right a.left) (pB.Icc_subset b.right b.left)
    exact (meet h).elim (fun e => h2 (W.inj c hc e)) fun e => h1 (W.inj c hc e)

end
end Kinsey.TopologyOfSurfaces.Chapter04.Nets
