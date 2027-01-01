import Kinsey.TopologyOfSurfaces.Chapter05.EdgeTurns
import Kinsey.TopologyOfSurfaces.Chapter05.Differences

/-! The local difference classes of a triangulated surface are the edge values that add up around
every triangle, modulo differences of values at the vertices. Their number is therefore found by
counting vertices, edges and triangles. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.EdgeValues
open Chapter04 Chapter04.Words Function Module Set Topology Differences
noncomputable section
open scoped Classical

variable {m n : ℕ} {T : Fin m → Corners n} {K : Type*} [Field K]

variable (T) in
abbrev Space := MeshSpace fun i => corners (T i)

lemma top_exists (w : Space T) : ∃ v, ∀ u, w.val u ≤ w.val v := by
  have : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := w.property.2.2
    simp at this
  exact Finite.exists_max w.val

/-- A vertex of largest weight. -/
def peak (w : Space T) : Fin n := (top_exists w).choose

lemma le_peak (w : Space T) (u : Fin n) : w.val u ≤ w.val (peak w) := (top_exists w).choose_spec u

lemma peak_pos (w : Space T) : 0 < w.val (peak w) := by
  by_contra h
  have z (u) : w.val u = 0 := le_antisymm ((le_peak w u).trans (not_lt.mp h)) (w.property.1 u)
  have := w.property.2.2
  simp [z] at this

/-- Near a point the largest weight is at a vertex of its own face. -/
lemma peak_near (w : Space T) : ∃ N ∈ 𝓝 w, ∀ y ∈ N, w.val (peak y) ≠ 0 := by
  refine ⟨{y | ∀ v, w.val v = 0 → y.val v < y.val (peak w)},?_,?_⟩
  · have c (v : Fin n) : Continuous fun y : Space T => y.val v :=
      (continuous_apply v).comp continuous_subtype_val
    have o : IsOpen {y : Space T | ∀ v, w.val v = 0 → y.val v < y.val (peak w)} := by
      have e : {y : Space T | ∀ v, w.val v = 0 → y.val v < y.val (peak w)} =
          ⋂ v, ⋂ (_ : w.val v = 0), {y | y.val v < y.val (peak w)} := by ext; simp
      rw [e]
      refine isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun _ => ?_
      exact isOpen_lt (c v) (c _)
    exact o.mem_nhds fun v hv => by rw [hv]; exact peak_pos w
  · intro y hy zero
    exact absurd (le_peak y (peak w)) (not_le.mpr (hy _ zero))

def chart (i : Fin m) : C(Face (corners (T i)),Space T) :=
  ⟨meshChart (fun i => corners (T i)) i,meshChart_cont _ i⟩

lemma chart_val (i : Fin m) (p : Face (corners (T i))) : (chart i p : Space T).val = weight p := rfl

lemma weight_off {s : Finset (Fin n)} (p : Face s) {v : Fin n} (h : weight p v ≠ 0) : v ∈ s := by
  by_contra k
  exact h (by simp [weight,k])

lemma peak_mem (i : Fin m) (p : Face (corners (T i))) : peak (chart i p) ∈ corners (T i) :=
  weight_off p (peak_pos (chart i p)).ne'

/-- Two nearby points have their largest weights in one triangle. -/
lemma common (w : Space T) : ∃ N ∈ 𝓝 w, ∃ i, ∀ y ∈ N, peak y ∈ corners (T i) := by
  obtain ⟨N,hN,h⟩ := peak_near w
  obtain ⟨i,off⟩ := w.property.2.1
  exact ⟨N,hN,i,fun y hy => by_contra fun k => h y hy (off _ k)⟩

/-- Edge values define a function of two points. -/
def lift (up : ∀ i, Rising (T i)) :
    LinearMap.ker (rim T K).mulVecLin →ₗ[K] Closed (Space T) K where
  toFun z := ⟨fun x y => value T z.1 (peak x) (peak y),fun w => by
    obtain ⟨N,hN,i,h⟩ := common w
    exact ⟨N,hN,fun a ha b hb c hc => adds up z.2 i (h a ha) (h b hb) (h c hc)⟩⟩
  map_add' z y := Subtype.ext (funext₂ fun a b => value_add z.1 y.1 _ _)
  map_smul' r z := Subtype.ext (funext₂ fun a b => value_smul r z.1 _ _)

lemma lift_apply (up : ∀ i, Rising (T i)) (z : LinearMap.ker (rim T K).mulVecLin) (x y : Space T) :
    (lift up z).val x y = value T z.1 (peak x) (peak y) := rfl

/-- The point of a triangle at one of its corners. -/
def spot {s : Finset (Fin n)} (v : ↥s) : Face s := (Face.corner v).choose

lemma spot_weight {s : Finset (Fin n)} (v : ↥s) (u : Fin n) :
    weight (spot v) u = if u = v.1 then 1 else 0 := (Face.corner v).choose_spec u

lemma spot_same {i j : Fin m} {v : Fin n} (hi : v ∈ corners (T i)) (hj : v ∈ corners (T j)) :
    (chart i (spot ⟨v,hi⟩) : Space T) = chart j (spot ⟨v,hj⟩) := by
  apply Subtype.ext
  rw [chart_val,chart_val]
  funext u
  rw [spot_weight,spot_weight]

lemma spot_peak {i : Fin m} {v : Fin n} (hi : v ∈ corners (T i)) :
    peak (chart i (spot ⟨v,hi⟩) : Space T) = v := by
  by_contra h
  have := peak_pos (chart i (spot ⟨v,hi⟩) : Space T)
  rw [chart_val,spot_weight,if_neg h] at this
  exact lt_irrefl _ this

def line {s : Finset (Fin n)} (p q : Face s) : C(unitInterval,Face s) :=
  ⟨fun t => ⟨(1-(t:ℝ)) • p.val + (t:ℝ) • q.val,
    (convex_stdSimplex ℝ ↥s) p.2 q.2 (by linarith [t.2.2]) t.2.1 (by ring)⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

lemma line_weight {s : Finset (Fin n)} (p q : Face s) (t : unitInterval) (v : Fin n) :
    weight (line p q t) v = (1-(t:ℝ)) * weight p v + (t:ℝ) * weight q v := by
  unfold weight
  by_cases h : v ∈ s
  · simp only [dif_pos h]; rfl
  · simp [dif_neg h]

lemma line_start {s : Finset (Fin n)} (p q : Face s) : line p q 0 = p :=
  Subtype.ext (by simp [line])

lemma line_stop {s : Finset (Fin n)} (p q : Face s) : line p q 1 = q :=
  Subtype.ext (by simp [line])

/-- Primitives on two triangles differ by a constant on their common part. -/
lemma overlap {s : Closed (Space T) K} {i j : Fin m} {g : Face (corners (T i)) → K}
    {h : Face (corners (T j)) → K} (hg : Primitive g (Differences.pull (chart i) s).val)
    (hh : Primitive h (Differences.pull (chart j) s).val) {p q : Face (corners (T i))}
    {p' q' : Face (corners (T j))} (hp : (chart i p : Space T) = chart j p')
    (hq : (chart i q : Space T) = chart j q') : g q - g p = h q' - h p' := by
  have := hg.along hh (line p q) (line p' q') (fun t => by
    apply Subtype.ext
    have a := congrArg Subtype.val hp
    have b := congrArg Subtype.val hq
    rw [chart_val,chart_val] at a b ⊢
    funext v
    rw [line_weight,line_weight,a,b]) 0 1
  rw [line_start,line_start,line_stop,line_stop] at this
  linear_combination -this

lemma face_simple (i : Fin m) : Simple (Face (corners (T i))) K :=
  convex_simple (convex_stdSimplex ℝ _) (isCompact_stdSimplex ℝ _)
    ⟨_,(spot ⟨(T i).1,by simp [corners]⟩ : Face (corners (T i))).2⟩

instance (i : Fin m) : PreconnectedSpace (Face (corners (T i))) :=
  Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected

instance (i : Fin m) : CompactSpace (Face (corners (T i))) :=
  isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ _)

variable (T) in
def faces : C(Σ i, Face (corners (T i)),Space T) :=
  ⟨fun p => chart p.1 p.2,continuous_sigma fun i => (chart i).continuous⟩

lemma faces_quotient : IsQuotientMap (faces T) :=
  IsQuotientMap.of_surjective_continuous (fun w => by
    obtain ⟨i,p,h⟩ := meshChart_cover w
    exact ⟨⟨i,p⟩,h⟩) (faces T).continuous

/-- Every class comes from edge values. -/
lemma lift_onto (up : ∀ i, Rising (T i)) (s : Closed (Space T) K) :
    ∃ z, lift up z - s ∈ Exact (Space T) K := by
  have ex (i : Fin m) := face_simple i (Differences.pull (chart i) s).val (Differences.pull (chart i) s).2
  choose g hg using ex
  let z : Edge T → K := fun e => g e.2.2.choose (spot ⟨e.1.2,e.2.2.choose_spec.2⟩) -
    g e.2.2.choose (spot ⟨e.1.1,e.2.2.choose_spec.1⟩)
  have up_edge (e : Edge T) (i) (h : Holds T i e.1.1 e.1.2) :
      z e = g i (spot ⟨e.1.2,h.2⟩) - g i (spot ⟨e.1.1,h.1⟩) :=
    overlap (hg _) (hg i) (spot_same _ _) (spot_same _ _)
  have val (i) {a b : Fin n} (ha : a ∈ corners (T i)) (hb : b ∈ corners (T i)) :
      value T z a b = g i (spot ⟨b,hb⟩) - g i (spot ⟨a,ha⟩) := by
    rcases lt_trichotomy a b with h | h | h
    · exact (value_edge z ⟨(a,b),h,i,ha,hb⟩).trans (up_edge ⟨(a,b),h,i,ha,hb⟩ i ⟨ha,hb⟩)
    · subst h; rw [value_self,sub_self]
    · rw [value_swap]
      have := (value_edge z ⟨(b,a),h,i,hb,ha⟩).trans (up_edge ⟨(b,a),h,i,hb,ha⟩ i ⟨hb,ha⟩)
      dsimp only at this
      rw [this]; exact neg_sub _ _
  have hz : (rim T K).mulVecLin z = 0 := by
    funext i
    have a : (T i).1 ∈ corners (T i) := by simp [corners]
    have b : (T i).2.1 ∈ corners (T i) := by simp [corners]
    have c : (T i).2.2 ∈ corners (T i) := by simp [corners]
    rw [rim_value up,val i a b,val i b c,val i a c,Pi.zero_apply]; ring
  refine ⟨⟨z,hz⟩,exact_of_pieces faces_quotient _
    (fun p => g p.1 (spot ⟨peak (chart p.1 p.2),peak_mem p.1 p.2⟩) - g p.1 p.2) ?_ ?_⟩
  · rintro ⟨i,p⟩
    obtain ⟨N,hN,flat⟩ := hg i p
    refine ⟨Sigma.mk i '' N,IsOpenEmbedding.sigmaMk.isOpenMap.image_mem_nhds hN,?_⟩
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    have f := flat a ha b hb
    have v := val i (peak_mem i a) (peak_mem i b)
    change value T z (peak (chart i a)) (peak (chart i b)) - s.val (chart i a) (chart i b) - _ = 0
    change s.val (chart i a) (chart i b) - _ = 0 at f
    dsimp only
    rw [v]
    linear_combination -f
  · rintro ⟨i,p⟩ ⟨j,q⟩ h
    have h : (chart i p : Space T) = chart j q := h
    have hj : peak (chart i p) ∈ corners (T j) := by rw [h]; exact peak_mem j q
    have e := overlap (hg i) (hg j) h (spot_same (peak_mem i p) hj)
    have r : (⟨peak (chart i p),hj⟩ : ↥(corners (T j))) = ⟨peak (chart j q),peak_mem j q⟩ :=
      Subtype.ext (congrArg peak h)
    rw [r] at e
    exact e

/-- Edge values give the zero class exactly when they are differences of values at the vertices. -/
lemma lift_exact (up : ∀ i, Rising (T i)) (z : LinearMap.ker (rim T K).mulVecLin) :
    lift up z ∈ Exact (Space T) K ↔ ∃ f, slopes T K f = z.1 := by
  constructor
  · rintro ⟨g,hg⟩
    have mem (v : Vertex T) : ∃ i, v.1 ∈ corners (T i) := by
      obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp v.2; exact ⟨i,h⟩
    choose home hh using mem
    refine ⟨fun v => g (chart (home v) (spot ⟨v.1,hh v⟩)),funext fun e => ?_⟩
    obtain ⟨i,ha,hb⟩ := e.2.2
    change g _ - g _ = _
    rw [spot_same (hh _) hb,spot_same (hh _) ha]
    have p : Primitive (fun p => value T z.1 e.1.1 (peak (chart i p)))
        (Differences.pull (chart i) (lift up z)).val := fun p => ⟨univ,Filter.univ_mem,fun a _ b _ => by
      have := adds up z.2 i ha (peak_mem i a) (peak_mem i b)
      change value T z.1 (peak (chart i a)) (peak (chart i b)) -
        (value T z.1 e.1.1 (peak (chart i b)) - value T z.1 e.1.1 (peak (chart i a))) = 0
      rw [← this]; ring⟩
    have u := p.unique (hg.pull (chart i)) (spot ⟨e.1.1,ha⟩) (spot ⟨e.1.2,hb⟩)
    simp only [comp_apply,spot_peak,value_self,value_edge] at u
    linear_combination u
  · rintro ⟨f,hf⟩
    have mem (w : Space T) : peak w ∈ used fun i => corners (T i) := by
      obtain ⟨N,hN,i,h⟩ := common w
      exact face_sub (fun i => corners (T i)) i (h w (mem_of_mem_nhds hN))
    refine ⟨fun w => f ⟨peak w,mem w⟩,fun w => ?_⟩
    obtain ⟨N,hN,i,h⟩ := common w
    refine ⟨N,hN,fun a ha b hb => ?_⟩
    change value T z.1 (peak a) (peak b) - _ = 0
    rw [← hf,value_slopes f i (h a ha) (h b hb),sub_self]

lemma space_linked (h : ClosedSurfaceIncidence fun i => corners (T i))
    (hc : PreconnectedSpace (Space T)) : Linked T := by
  intro P step i j hi
  by_contra hn
  obtain ⟨a,ha,b,hb,adj⟩ := cut_edge (triangulateMesh h (Homeomorph.refl (Space T))) hc h {i | P i}
    ⟨i,hi⟩ ⟨j,hn⟩
  exact hb (step a b ha adj)

/-- The number of independent classes of a triangulated closed connected surface. -/
theorem mesh_classes (up : ∀ i, Rising (T i)) (root : Fin m)
    (h : ClosedSurfaceIncidence fun i => corners (T i)) (hc : PreconnectedSpace (Space T)) :
    (finrank K (Differences.Classes (Space T) K) : ℤ) =
      1 + finrank K (Cancelling T K) - meshEuler fun i => corners (T i) := by
  have c := count up root (space_linked h hc) ((Exact (Space T) K).mkQ ∘ₗ lift up) (fun c => by
      obtain ⟨s,rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨z,hz⟩ := lift_onto up s
      exact ⟨z,(Submodule.Quotient.eq _).mpr hz⟩)
    (fun z => by
      rw [← lift_exact up z]
      exact Submodule.Quotient.mk_eq_zero _)
  change finrank K (Differences.Classes (Space T) K) + _ + _ = _ at c
  rw [edge_count,Fintype.card_coe] at c
  unfold meshEuler euler Cancelling
  rw [Fintype.card_fin]
  omega

end
end Kinsey.TopologyOfSurfaces.Chapter05.EdgeValues
