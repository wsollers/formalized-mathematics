import Kinsey.TopologyOfSurfaces.Chapter04.Cells
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Two ways to get a cell complex from others: map it injectively into another space, or take the
product of two complexes. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Metric Topology
noncomputable section
variable {I J X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma complex_of {C : Cells I X} {K : Set I} (fin : K.Finite) (data : ∀ i ∈ K, CellData C i)
    (closed : FaceClosed C K) (apart : K.Pairwise fun i j => Disjoint (C.core i) (C.core j)) :
    CellComplex C K :=
  ⟨fin,fun i hi => ⟨data i hi,fun _ hj => data _ (closed i hi hj),apart.mono (closed i hi)⟩,closed,apart⟩

/-- A subfamily that contains all faces is again a complex. -/
lemma complex_sub {C : Cells I X} {K L : Set I} (hK : CellComplex C K) (h : L ⊆ K)
    (closed : FaceClosed C L) : CellComplex C L :=
  ⟨hK.1.subset h,fun i hi => hK.2.1 i (h hi),closed,hK.2.2.2.mono h⟩

/-- The same cells, mapped by `f`. -/
def Cells.push (C : Cells I X) (f : X → Y) : Cells I Y where
  dim := C.dim
  core i := f '' C.core i
  faces := C.faces

theorem push_complex [T2Space Y] {C : Cells I X} {K : Set I} (hK : CellComplex C K)
    (hc : IsCompact (Realization C K)) {f : X → Y} (cf : ContinuousOn f (Realization C K))
    (inj : InjOn f (Realization C K)) :
    CellComplex (C.push f) K ∧ Realization (C.push f) K = f '' Realization C K := by
  have sub {i} (hi : i ∈ K) : closure (C.core i) ⊆ Realization C K := fun x hx => mem_iUnion₂.mpr ⟨i,hi,hx⟩
  have cl {i} (hi : i ∈ K) : closure (f '' C.core i) = f '' closure (C.core i) := by
    refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_) ?_
    · exact ((hc.of_isClosed_subset isClosed_closure (sub hi)).image_of_continuousOn
        (cf.mono (sub hi))).isClosed
    · exact (cf.mono (sub hi)).image_closure
  haveI : CompactSpace (Realization C K) := isCompact_iff_compactSpace.mp hc
  have emb : IsEmbedding ((Realization C K).restrict f) :=
    (cf.restrict.isClosedEmbedding (injOn_iff_injective.mp inj)).isEmbedding
  refine ⟨complex_of hK.1 (fun i hi => ⟨?_,(hK.2.1 i hi).1.2.1,(hK.2.1 i hi).1.2.2.1,?_⟩) hK.2.2.1 ?_,?_⟩
  · obtain ⟨e⟩ := (hK.2.1 i hi).1.1
    have s : C.core i ⊆ Realization C K := subset_closure.trans (sub hi)
    have h : IsEmbedding (fun x : C.core i => f x.val) := emb.comp (IsEmbedding.inclusion s)
    have r : range (fun x : C.core i => f x.val) = f '' C.core i := (image_eq_range _ _).symm
    exact ⟨((Homeomorph.setCongr r).symm.trans h.toHomeomorph.symm).trans e⟩
  · change closure (f '' C.core i) \ f '' C.core i = ⋃ j ∈ C.faces i, f '' C.core j
    rw [cl hi,← image_iUnion₂,← (hK.2.1 i hi).1.2.2.2]
    exact ((inj.mono (sub hi)).image_sdiff_subset (subset_closure)).symm
  · intro i hi j hj n
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    rw [inj (sub hj (subset_closure hy)) (sub hi (subset_closure hx)) e] at hy
    exact disjoint_left.mp (hK.2.2.2 hi hj n) hx hy
  · change ⋃ i ∈ K, closure (f '' C.core i) = f '' ⋃ i ∈ K, closure (C.core i)
    rw [image_iUnion₂]
    exact iUnion₂_congr fun i hi => cl hi

/-- The product of two open discs is an open disc. -/
lemma disc_times (m n : ℕ) : Nonempty (Disc m × Disc n ≃ₜ Disc (m+n)) := by
  let e : (Chapter02.Point m × Chapter02.Point n) ≃L[ℝ] Chapter02.Point (m+n) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Chapter02.Point])
  exact ⟨((Homeomorph.unitBall.symm.prodCongr Homeomorph.unitBall.symm).trans
    e.toHomeomorph).trans Homeomorph.unitBall⟩

/-- Products of cells. The faces of a product are the products of faces, or of one cell with a face
of the other. -/
def Cells.times (C : Cells I X) (D : Cells J Y) : Cells (I × J) (X × Y) where
  dim p := C.dim p.1 + D.dim p.2
  core p := C.core p.1 ×ˢ D.core p.2
  faces p := {q | q ≠ p ∧ (q.1 = p.1 ∨ q.1 ∈ C.faces p.1) ∧ (q.2 = p.2 ∨ q.2 ∈ D.faces p.2)}

theorem times_complex {C : Cells I X} {D : Cells J Y} {K : Set I} {L : Set J} (hK : CellComplex C K)
    (hL : CellComplex D L) :
    CellComplex (C.times D) (K ×ˢ L) ∧
    Realization (C.times D) (K ×ˢ L) = Realization C K ×ˢ Realization D L := by
  have closed : FaceClosed (C.times D) (K ×ˢ L) := by
    rintro ⟨i,j⟩ ⟨hi,hj⟩ ⟨a,b⟩ ⟨-,ha,hb⟩
    exact ⟨ha.elim (fun e => e ▸ hi) fun h => hK.2.2.1 i hi h,hb.elim (fun e => e ▸ hj) fun h => hL.2.2.1 j hj h⟩
  have drop : ∀ p ∈ K ×ˢ L, ∀ q ∈ (C.times D).faces p, (C.times D).dim q < (C.times D).dim p := by
    rintro ⟨i,j⟩ ⟨hi,hj⟩ ⟨a,b⟩ ⟨n,ha,hb⟩
    change C.dim a + D.dim b < C.dim i + D.dim j
    change a = i ∨ a ∈ C.faces i at ha
    change b = j ∨ b ∈ D.faces j at hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl n
    · have := ((hL.2.1 j hj).1.2.2.1 b hb).1; omega
    · have := ((hK.2.1 i hi).1.2.2.1 a ha).1; omega
    · have := ((hK.2.1 i hi).1.2.2.1 a ha).1
      have := ((hL.2.1 j hj).1.2.2.1 b hb).1; omega
  refine ⟨complex_of (hK.1.prod hL.1) ?_ closed ?_,?_⟩
  · rintro ⟨i,j⟩ ⟨hi,hj⟩
    change i ∈ K at hi; change j ∈ L at hj
    have di := (hK.2.1 i hi).1
    have dj := (hL.2.1 j hj).1
    refine ⟨?_,?_,fun q hq => ⟨drop _ ⟨hi,hj⟩ q hq,?_⟩,?_⟩
    · obtain ⟨e⟩ := di.1
      obtain ⟨e'⟩ := dj.1
      obtain ⟨g⟩ := disc_times (C.dim i) (D.dim j)
      exact ⟨((Homeomorph.Set.prod _ _).trans (e.prodCongr e')).trans g⟩
    · refine ((di.2.1.insert i).prod (dj.2.1.insert j)).subset ?_
      rintro ⟨a,b⟩ ⟨-,ha,hb⟩
      exact ⟨ha,hb⟩
    · rintro ⟨a,b⟩ hr
      obtain ⟨c,d⟩ := q
      have lt := (drop _ (closed _ ⟨hi,hj⟩ hq) _ hr).trans (drop _ ⟨hi,hj⟩ _ hq)
      obtain ⟨-,hc,hd⟩ := hq
      obtain ⟨-,ha,hb⟩ := hr
      change c = i ∨ c ∈ C.faces i at hc
      change d = j ∨ d ∈ D.faces j at hd
      change a = c ∨ a ∈ C.faces c at ha
      change b = d ∨ b ∈ D.faces d at hb
      refine ⟨fun e => lt.ne (congrArg _ e),?_,?_⟩
      · change a = i ∨ a ∈ C.faces i
        rcases hc with rfl | hc
        · exact ha
        · exact .inr (ha.elim (fun e => e ▸ hc) fun h => (di.2.2.1 c hc).2 h)
      · change b = j ∨ b ∈ D.faces j
        rcases hd with rfl | hd
        · exact hb
        · exact .inr (hb.elim (fun e => e ▸ hd) fun h => (dj.2.2.1 d hd).2 h)
    · change closure (C.core i ×ˢ D.core j) \ C.core i ×ˢ D.core j = _
      rw [closure_prod_eq]
      have out {x a} (ha : a ∈ C.faces i) (hx : x ∈ C.core a) : x ∉ C.core i :=
        (di.2.2.2.ge (mem_iUnion₂.mpr ⟨a,ha,hx⟩)).2
      have out' {y b} (hb : b ∈ D.faces j) (hy : y ∈ D.core b) : y ∉ D.core j :=
        (dj.2.2.2.ge (mem_iUnion₂.mpr ⟨b,hb,hy⟩)).2
      ext ⟨x,y⟩
      simp only [mem_sdiff,mem_prod,mem_iUnion]
      rw [p062_l24 C (hK.2.1 i hi),p062_l24 D (hL.2.1 j hj)]
      constructor
      · rintro ⟨⟨hx,hy⟩,n⟩
        have hx' : ∃ a, (a = i ∨ a ∈ C.faces i) ∧ x ∈ C.core a :=
          hx.elim (fun h => ⟨i,.inl rfl,h⟩) fun ⟨a,ha,h⟩ => ⟨a,.inr ha,h⟩
        have hy' : ∃ b, (b = j ∨ b ∈ D.faces j) ∧ y ∈ D.core b :=
          hy.elim (fun h => ⟨j,.inl rfl,h⟩) fun ⟨b,hb,h⟩ => ⟨b,.inr hb,h⟩
        obtain ⟨a,ha,xa⟩ := hx'
        obtain ⟨b,hb,yb⟩ := hy'
        refine ⟨(a,b),⟨fun e => n ?_,ha,hb⟩,xa,yb⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨xa,yb⟩
      · rintro ⟨⟨a,b⟩,⟨n,ha,hb⟩,xa,yb⟩
        change a = i ∨ a ∈ C.faces i at ha
        change b = j ∨ b ∈ D.faces j at hb
        refine ⟨⟨?_,?_⟩,fun h => ?_⟩
        · exact ha.elim (fun e => .inl (e ▸ xa)) fun h => .inr ⟨a,h,xa⟩
        · exact hb.elim (fun e => .inl (e ▸ yb)) fun h => .inr ⟨b,h,yb⟩
        · rcases ha with rfl | ha
          · rcases hb with rfl | hb
            · exact n rfl
            · exact out' hb yb h.2
          · exact out ha xa h.1
  · rintro ⟨i,j⟩ ⟨hi,hj⟩ ⟨a,b⟩ ⟨ha,hb⟩ n
    refine disjoint_left.mpr ?_
    rintro ⟨x,y⟩ ⟨h1,h2⟩ ⟨h3,h4⟩
    by_cases e : i = a
    · exact disjoint_left.mp (hL.2.2.2 hj hb fun k => n (Prod.ext e k)) h2 h4
    · exact disjoint_left.mp (hK.2.2.2 hi ha e) h1 h3
  · ext ⟨x,y⟩
    simp only [Realization,definition_4_3,mem_iUnion,mem_prod]
    constructor
    · rintro ⟨⟨i,j⟩,⟨hi,hj⟩,h⟩
      have h : (x,y) ∈ closure (C.core i ×ˢ D.core j) := h
      rw [closure_prod_eq] at h
      exact ⟨⟨i,hi,h.1⟩,⟨j,hj,h.2⟩⟩
    · rintro ⟨⟨i,hi,hx⟩,⟨j,hj,hy⟩⟩
      refine ⟨(i,j),⟨hi,hj⟩,?_⟩
      change (x,y) ∈ closure (C.core i ×ˢ D.core j)
      rw [closure_prod_eq]
      exact ⟨hx,hy⟩

end
end Kinsey.TopologyOfSurfaces.Chapter04
