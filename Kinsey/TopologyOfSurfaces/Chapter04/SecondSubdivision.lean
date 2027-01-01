import Kinsey.TopologyOfSurfaces.Chapter04.BarycentricSpaces

/-! Dividing every triangle of a pattern into its six flags leaves the space unchanged. The second
subdivision therefore triangulates the original space. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Function Set Topology
noncomputable section
namespace Bary

variable {V E F : Type*} (K : Incidences V E F)

/-- A point with no weight at corner `i` lies on side `i`, at one position for all flags. -/
lemma rest_on (i : Fin 3) {a : Tri} (h : a.val i = 0) :
    ∃ t, ∀ p : Flag F, along (definition_4_10 K) p i t = a := by
  have s := a.property.2
  have n := a.property.1
  have small (j) : a.val j ≤ 1 := by
    have := n 0; have := n 1; have := n 2
    rw [Fin.sum_univ_three] at s
    fin_cases j <;> simp <;> linarith
  rw [Fin.sum_univ_three] at s
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases all i with rfl | rfl | rfl
  · refine ⟨⟨a.val 2,n 2,small 2⟩,fun p => tri_ext ?_ ?_ ?_⟩ <;>
      simp [along,span,definition_4_10] <;> linarith
  · refine ⟨⟨a.val 2,n 2,small 2⟩,fun p => tri_ext ?_ ?_ ?_⟩ <;>
      simp [along,span,definition_4_10] <;> linarith
  · refine ⟨⟨a.val 1,n 1,small 1⟩,fun p => tri_ext ?_ ?_ ?_⟩ <;>
      simp [along,span,definition_4_10] <;> linarith

lemma along_zero (p : Flag F) (i : Fin 3) (t : unitInterval) :
    (along (definition_4_10 K) p i t).val i = 0 := by
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases all i with rfl | rfl | rfl <;> simp [along,span,definition_4_10]

lemma flags_meet {p q : Flag F} {i : Fin 3} {a : Tri} (h : a.val i = 0)
    (e : (definition_4_10 K).side p i = (definition_4_10 K).side q i) :
    point (definition_4_10 K) p a = point (definition_4_10 K) q a := by
  obtain ⟨t,ht⟩ := rest_on K i h
  have := Quot.sound (Glued.side (K := definition_4_10 K) e t)
  rwa [ht,ht] at this

lemma flags_meet' {p q : Flag F} {i : Fin 3}
    (e : (definition_4_10 K).corner p i = (definition_4_10 K).corner q i) :
    point (definition_4_10 K) p (vert i) = point (definition_4_10 K) q (vert i) :=
  Quot.sound (Glued.corner (K := definition_4_10 K) e)

def divide (x : Σ _ : Flag F, Tri) : Σ _ : F, Tri := ⟨x.1.1,flagPoint K x.1 x.2⟩

lemma divide_quotient : IsQuotientMap (divide K) := by
  have c : Continuous (divide K) := continuous_sigma fun p =>
    (continuous_sigmaMk (σ := fun _ : F => Tri) (i := p.1)).comp (flag_cont K p)
  refine isQuotientMap_iff_isClosed.mpr ⟨?_,fun S => ⟨fun h => h.preimage c,fun h => ?_⟩⟩
  · rintro ⟨f,P⟩
    obtain ⟨i,b,a,rfl⟩ := flag_onto K f P
    exact ⟨⟨(f,i,b),a⟩,rfl⟩
  · exact isClosed_sigma_iff.mpr fun f => slices K f fun i b => isClosed_sigma_iff.mp h (f,i,b)

/-- Barycentric subdivision does not change the space. -/
theorem subdivision_space : ∃ e : Realized (definition_4_10 K) ≃ₜ Realized K,
    ∀ p a, e (point _ p a) = point K p.1 (flagPoint K p a) := by
  have all : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  suffices key : ∃ e : Realized (definition_4_10 K) ≃ₜ Realized K,
      ∀ x, e (Quot.mk _ x) = Quot.mk _ (divide K x) by
    obtain ⟨e,he⟩ := key
    exact ⟨e,fun p a => he ⟨p,a⟩⟩
  refine compare (r := Glued (definition_4_10 K)) (s := Glued K) (divide K)
    (divide_quotient K) ?_ ?_ ?_
  · rintro _ _ (@⟨p,i,q,j,h,t⟩ | @⟨p,i,q,j,h⟩)
    · have same : i = j := by
        rcases all i with rfl | rfl | rfl <;> rcases all j with rfl | rfl | rfl <;>
          first | rfl | simp [definition_4_10] at h
      subst same
      have z := along_zero K p i t
      change point K p.1 (flagPoint K p (along (definition_4_10 K) p i t)) =
        point K q.1 (flagPoint K q (along (definition_4_10 K) p i t))
      generalize along (definition_4_10 K) p i t = a at z
      obtain ⟨f,x,b⟩ := p
      obtain ⟨g,y,c⟩ := q
      rcases all i with rfl | rfl | rfl
      · have h : (f,x) = (g,y) := Sum.inl_injective h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact congrArg (point K f) (place_congr (.inl z) (.inr rfl))
      · have h : (f,K.cornerAt f x b) = (g,K.cornerAt g y c) :=
          Sum.inl_injective (Sum.inr_injective h)
        obtain ⟨rfl,h⟩ := Prod.mk.inj h
        exact congrArg (point K f) (place_congr (.inr h) (.inl z))
      · have h : (K.side f x,b) = (K.side g y,c) := Sum.inr_injective (Sum.inr_injective h)
        obtain ⟨h,h'⟩ := Prod.mk.inj h
        exact side_same K z h (.inr h')
    · have same : i = j := by
        rcases all i with rfl | rfl | rfl <;> rcases all j with rfl | rfl | rfl <;>
          first | rfl | simp [definition_4_10] at h
      subst same
      change point K p.1 (flagPoint K p (vert i)) = point K q.1 (flagPoint K q (vert i))
      obtain ⟨f,x,b⟩ := p
      obtain ⟨g,y,c⟩ := q
      rcases all i with rfl | rfl | rfl
      · exact corner_same K (by simp [vert]) (by simp [vert]) (Sum.inl_injective h)
      · exact side_same K (by simp [vert]) (Sum.inl_injective (Sum.inr_injective h))
          (.inl (by simp [vert]))
      · obtain rfl : f = g := Sum.inr_injective (Sum.inr_injective h)
        exact congrArg (point K f) (place_congr (.inl (by simp [vert])) (.inl (by simp [vert])))
  · rintro ⟨⟨f,x,b⟩,a⟩ ⟨⟨g,y,c⟩,a'⟩ h
    obtain ⟨rfl,h⟩ := Sigma.mk.inj h
    obtain ⟨rfl,h0,h1⟩ := place_same (eq_of_heq h)
    change a.val 0 = 0 ∨ K.cornerAt f x b = K.cornerAt f y c at h0
    change a.val 1 = 0 ∨ x = y at h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · obtain rfl : a = vert 2 := by
        have s := a.property.2
        rw [Fin.sum_univ_three,h0,h1] at s
        exact tri_ext (by simp [vert,h0]) (by simp [vert,h1]) (by simp [vert]; linarith)
      exact flags_meet' K rfl
    · obtain rfl : x = y := h1
      exact flags_meet K h0 rfl
    · refine flags_meet K h1 ?_
      change Sum.inr (Sum.inl (f,K.cornerAt f x b)) = Sum.inr (Sum.inl (f,K.cornerAt f y c))
      rw [show K.cornerAt f x b = K.cornerAt f y c from h0]
    · obtain rfl : x = y := h1
      have : b = c := by
        have d := K.distinct f x
        have h0 : K.cornerAt f x b = K.cornerAt f x c := h0
        cases b <;> cases c <;> first | rfl | exact absurd h0 d | exact absurd h0.symm d
      rw [this]
  · rintro _ _ (@⟨f,i,g,j,h,t⟩ | @⟨f,i,g,j,h⟩)
    · have t0 := t.property.1
      have t1 := t.property.2
      obtain ⟨b,a,ha,hb⟩ : ∃ (b : Bool) (a : Tri), a.val 2 = 0 ∧ spot b a = t := by
        rcases le_total (1/2) t.val with c | c
        · refine ⟨true,⟨![2*t.val-1,2-2*t.val,0],?_,?_⟩,rfl,Subtype.ext ?_⟩
          · intro i; fin_cases i <;> simp <;> linarith
          · rw [Fin.sum_univ_three]; simp; ring
          · simp [spot]; ring
        · refine ⟨false,⟨![1-2*t.val,2*t.val,0],?_,?_⟩,rfl,Subtype.ext ?_⟩
          · intro i; fin_cases i <;> simp <;> linarith
          · rw [Fin.sum_univ_three]; simp
          · simp [spot]
      refine ⟨⟨(f,i,b),a⟩,⟨(g,j,b),a⟩,?_,?_,flags_meet K ha ?_⟩
      · rw [divide,on_side K f i b ha,hb]
      · rw [divide,on_side K g j b ha,hb]
      · change Sum.inr (Sum.inr (K.side f i,b)) = Sum.inr (Sum.inr (K.side g j,b))
        rw [h]
    · have whole (f : F) (i : Fin 3) : ∃ p : Flag F, p.1 = f ∧
          K.cornerAt p.1 p.2.1 p.2.2 = i := by
        obtain ⟨p,_,h,_,_,h',_⟩ := vert_flag K f i
        exact ⟨p,h,h'⟩
      obtain ⟨p,rfl,rfl⟩ := whole f i
      obtain ⟨q,rfl,rfl⟩ := whole g j
      refine ⟨⟨p,vert 0⟩,⟨q,vert 0⟩,?_,?_,flags_meet' K ?_⟩
      · rw [divide,on_corner K p (by simp [vert]) (by simp [vert])]
      · rw [divide,on_corner K q (by simp [vert]) (by simp [vert])]
      · change Sum.inl (K.tip _ _) = Sum.inl (K.tip _ _)
        rw [K.tipMatchesCorner,K.tipMatchesCorner,h]

end Bary

/-! ### Renaming a triangulation -/

section Rename
variable {I J V W X Y : Type*} [DecidableEq V] [DecidableEq W] [TopologicalSpace X]
  [TopologicalSpace Y]

def Face.rename (e : V ≃ W) (s : Finset V) (p : Face (s.map e.toEmbedding)) : Face s :=
  ⟨fun v => p.val ⟨e v.val,Finset.mem_map_of_mem e.toEmbedding v.property⟩,fun v => p.property.1 _,by
    have h := p.property.2
    rw [← h]
    exact Fintype.sum_bijective
      (fun v : ↥s => (⟨e v.val,Finset.mem_map_of_mem e.toEmbedding v.property⟩ :
        ↥(s.map e.toEmbedding)))
      ⟨fun v w h => Subtype.ext (e.injective (congrArg Subtype.val h)),fun ⟨w,hw⟩ => by
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
        exact ⟨⟨v,hv⟩,rfl⟩⟩ _ _ fun v => rfl⟩

lemma Face.rename_weight (e : V ≃ W) (s : Finset V) (p : Face (s.map e.toEmbedding)) (v : V) :
    weight (Face.rename e s p) v = weight p (e v) := by
  unfold weight
  by_cases h : v ∈ s
  · have m : e v ∈ s.map e.toEmbedding := Finset.mem_map_of_mem e.toEmbedding h
    rw [dif_pos h,dif_pos m]
    rfl
  · rw [dif_neg h,dif_neg (by simpa using h)]

omit [DecidableEq V] [DecidableEq W] in
lemma Face.rename_cont (e : V ≃ W) (s : Finset V) : Continuous (Face.rename e s) := by
  refine Continuous.subtype_mk (continuous_pi fun v : ↥s => ?_) _
  exact (continuous_apply (⟨e v.val,Finset.mem_map_of_mem e.toEmbedding v.property⟩ :
    ↥(s.map e.toEmbedding))).comp continuous_subtype_val

omit [DecidableEq V] [DecidableEq W] in
lemma Face.rename_onto (e : V ≃ W) (s : Finset V) : Surjective (Face.rename e s) := by
  intro p
  let back (w : ↥(s.map e.toEmbedding)) : ↥s := ⟨e.symm w.val,by
    obtain ⟨v,hv,h⟩ := Finset.mem_map.mp w.property
    rw [← h]
    simpa using hv⟩
  refine ⟨⟨fun w => p.val (back w),fun w => p.property.1 _,?_⟩,?_⟩
  · rw [← p.property.2]
    refine Fintype.sum_bijective back ⟨fun v w h => Subtype.ext ?_,fun v => ?_⟩ _ _ fun v => rfl
    · exact e.symm.injective (congrArg Subtype.val h)
    · exact ⟨⟨e v.val,Finset.mem_map_of_mem e.toEmbedding v.property⟩,Subtype.ext (by simp [back])⟩
  · refine Subtype.ext (funext fun v => ?_)
    exact congrArg p.val (Subtype.ext (by simp [back]))

/-- A triangulation with new names for its triangles and vertices, carried to another space. -/
def Triangulation.rename (T : Triangulation I V X) (i : J ≃ I) (e : V ≃ W) (h : X ≃ₜ Y) :
    Triangulation J W Y where
  labels j := (T.labels (i j)).map e.toEmbedding
  three j := (Finset.card_map _).trans (T.three _)
  unique j k g := i.injective (T.unique (Finset.map_injective _ g))
  chart j p := h (T.chart (i j) (Face.rename e _ p))
  continuous j := h.continuous.comp ((T.continuous _).comp (Face.rename_cont e _))
  fibers j k p q := by
    rw [h.injective.eq_iff,T.fibers]
    constructor
    · intro g
      funext w
      have := congrFun g (e.symm w)
      rwa [Face.rename_weight,Face.rename_weight,e.apply_symm_apply] at this
    · intro g
      funext v
      rw [Face.rename_weight,Face.rename_weight,g]
  cover := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨k,p,hp⟩ := mem_iUnion.mp (T.cover.ge (mem_univ (h.symm y)))
    obtain ⟨j,rfl⟩ := i.surjective k
    obtain ⟨q,rfl⟩ := Face.rename_onto e _ p
    exact mem_iUnion.mpr ⟨j,q,(congrArg h hp).trans (h.apply_symm_apply y)⟩
  finalTopology U hU := by
    rw [← h.isClosed_preimage]
    refine T.finalTopology _ fun k => ?_
    obtain ⟨j,rfl⟩ := i.surjective k
    have q : IsQuotientMap (Face.rename e (T.labels (i j))) :=
      .of_surjective_continuous (Face.rename_onto e _) (Face.rename_cont e _)
    exact q.isClosed_preimage.mp (hU j)

end Rename

section Second
set_option synthInstance.maxSize 1000
variable {V E F : Type*} (K : Incidences V E F)

/-- The second barycentric subdivision of any pattern of triangles is a triangulation of its
space, with thirty-six triangles for each original one. -/
theorem second_subdivision [DecidableEq V] [DecidableEq E] [DecidableEq F] :
    ∃ T : Triangulation (Flag (Flag F)) (NewPoint (NewPoint V E F) (NewSide E F) (Flag F))
      (Bary.Realized K), T.labels = Bary.names (definition_4_10 K) := by
  obtain ⟨e,_⟩ := Bary.subdivision_space K
  refine ⟨(Bary.firstSubdivision _ (subdivided_regular K)).rename (.refl _) (.refl _) e,?_⟩
  funext p
  exact Finset.map_refl

/-- The pattern with unused points and edges left out. -/
def trim : Incidences (range (uncurry K.corner)) (range (uncurry K.side)) F where
  tip e b := ⟨K.tip e.val b,by
    obtain ⟨_,⟨⟨f,i⟩,rfl⟩⟩ := e
    exact ⟨(f,K.cornerAt f i b),(K.tipMatchesCorner f i b).symm⟩⟩
  side f i := ⟨K.side f i,(f,i),rfl⟩
  corner f i := ⟨K.corner f i,(f,i),rfl⟩
  cornerAt := K.cornerAt
  tipMatchesCorner f i b := Subtype.ext (K.tipMatchesCorner f i b)
  distinct := K.distinct
  opposite := K.opposite

lemma trim_space : Nonempty (Bary.Realized (trim K) ≃ₜ Bary.Realized K) := by
  have : Bary.Glued (trim K) = Bary.Glued K := by
    funext x y
    refine propext ⟨?_,?_⟩
    · rintro (⟨h,t⟩ | h)
      · exact .side (congrArg Subtype.val h) t
      · exact .corner (congrArg Subtype.val h)
    · rintro (⟨h,t⟩ | h)
      · exact Bary.Glued.side (K := trim K) (Subtype.ext h) t
      · exact Bary.Glued.corner (K := trim K) (Subtype.ext h)
  unfold Bary.Realized
  rw [this]
  exact ⟨.refl _⟩

lemma finite_triangulation [Finite V] [Finite E] [Finite F] [Nonempty F] :
    definition_4_9 (Bary.Realized K) := by
  classical
  obtain ⟨T,_⟩ := second_subdivision K
  obtain ⟨m,⟨i⟩⟩ := Finite.exists_equiv_fin (Flag (Flag F))
  obtain ⟨n,⟨j⟩⟩ := Finite.exists_equiv_fin (NewPoint (NewPoint V E F) (NewSide E F) (Flag F))
  refine ⟨m,n,?_,⟨T.rename i.symm j (.refl _)⟩⟩
  obtain ⟨f⟩ := ‹Nonempty F›
  exact Fin.pos (i ((f,0,true),0,true))

/-- So the space of finitely many triangles glued in any pattern has a finite triangulation. -/
theorem second_subdivision_finite [Finite F] [Nonempty F] : definition_4_9 (Bary.Realized K) := by
  obtain ⟨e⟩ := trim_space K
  obtain ⟨m,n,h,⟨T⟩⟩ := finite_triangulation (trim K)
  exact ⟨m,n,h,⟨T.rename (.refl _) (.refl _) e⟩⟩

end Second
end
end Kinsey.TopologyOfSurfaces.Chapter04
