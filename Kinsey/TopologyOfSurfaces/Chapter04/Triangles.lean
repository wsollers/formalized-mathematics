import Kinsey.TopologyOfSurfaces.Chapter04.Manifolds
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.List.Chain

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Function
noncomputable section

variable {I V X : Type*} [DecidableEq V] [TopologicalSpace X]

theorem p079_l09 {n : ℕ} (v : Fin (n+1) → V) (h : Injective v) :
    (Finset.univ.image v).card = n+1 := by
  rw [Finset.card_image_of_injective _ h,Finset.card_univ,Fintype.card_fin]
abbrev SimplexVertexCount := @p079_l09

abbrev Face (s : Finset V) := ↥(stdSimplex ℝ ↥s)

def weight {s : Finset V} (p : Face s) (v : V) : ℝ :=
  if h : v ∈ s then p.val ⟨v,h⟩ else 0

lemma weight_ext {s : Finset V} {p q : Face s} (h : weight p = weight q) : p = q := by
  apply Subtype.ext
  funext v
  simpa [weight,v.property] using congrFun h v.val

/-- Both finite and infinite versions use the identification topology.
Equality of zero-extended barycentric coordinates glues precisely the
common face, not an arbitrary portion of it. No manifold is assumed. -/
structure Triangulation (I V X : Type*) [DecidableEq V] [TopologicalSpace X] where
  labels : I → Finset V
  three : ∀ i, (labels i).card = 3
  unique : Injective labels
  chart : ∀ i, Face (labels i) → X
  continuous : ∀ i, Continuous (chart i)
  fibers : ∀ i j p q, chart i p = chart j q ↔ weight p = weight q
  cover : (⋃ i, range (chart i)) = univ
  finalTopology : ∀ U : Set X, (∀ i, IsClosed (chart i ⁻¹' U)) → IsClosed U

def definition_4_9 (X : Type*) [TopologicalSpace X] :=
  ∃ m n : ℕ, 0 < m ∧ Nonempty (Triangulation (Fin m) (Fin n) X)
abbrev FinitelyTriangulable := definition_4_9

def p083_l09 (X : Type*) [TopologicalSpace X] :=
  ∃ (I V : Type) (d : DecidableEq V), letI := d; Nonempty I ∧ Nonempty (Triangulation I V X)
abbrev TriangulableAllowingInfiniteFamilies := p083_l09

def p079_l17 (L : I → Finset V) (s : Finset V) :=
  s.Nonempty ∧ ∃ i, s ⊆ L i
abbrev Simplex := @p079_l17

variable (T : Triangulation I V X)

theorem p080_l02 (i j : I) :
    (T.labels i = T.labels j ↔ i = j) ∧
    (i ≠ j → (T.labels i ∩ T.labels j).card ≤ 2) := by
  refine ⟨T.unique.eq_iff,fun h => ?_⟩
  by_contra! he
  have a : T.labels i ∩ T.labels j = T.labels i :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [T.three]; omega)
  have b : T.labels i ∩ T.labels j = T.labels j :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [T.three]; omega)
  exact h (T.unique (a.symm.trans b))
abbrev VertexLabelsDetermineTriangle := @p080_l02

def incident (L : I → Finset V) (v : V) := {i | v ∈ L i}

def adjacent (L : I → Finset V) (i j : I) :=
  (L i ∩ L j).card = 2

lemma adjacent_comm (L : I → Finset V) (i j : I) :
    adjacent L i j ↔ adjacent L j i := by
  unfold adjacent
  rw [Finset.inter_comm]

def edgeStar (L : I → Finset V) (e : Finset V) := {i | e ⊆ L i}

def cyclicStar (L : I → Finset V) (v : V) :=
  ∃ (i : I) (l : List I), (i :: l).Nodup ∧
    (∀ j, j ∈ i :: l ↔ v ∈ L j) ∧
    (i :: (l ++ [i])).IsChain (adjacent L)

def p082_l08 (L : I → Finset V) : Prop :=
  (∀ i, (L i).card = 3) ∧ Injective L ∧
  (∀ e : Finset V, e.card = 2 → (edgeStar L e).Nonempty →
    ∃ i j, i ≠ j ∧ edgeStar L e = {i,j}) ∧
  (∀ v, (incident L v).Nonempty → cyclicStar L v)
abbrev ClosedSurfaceIncidence := @p082_l08

def definition_4_11 (T : Triangulation I V X) := ClosedSurfaceIncidence T.labels
abbrev TriangulatedSurface := @definition_4_11

theorem figure_4_41 (h : TriangulatedSurface T) {e : Finset V} (he : e.card = 2)
    {a b c : I} (ha : e ⊆ T.labels a) (hb : e ⊆ T.labels b) (hc : e ⊆ T.labels c) :
    a = b ∨ a = c ∨ b = c := by
  obtain ⟨i,j,_,hij⟩ := h.2.2.1 e he ⟨a,ha⟩
  have mem (x : I) (hx : e ⊆ T.labels x) : x = i ∨ x = j := by
    have : x ∈ edgeStar T.labels e := hx
    simpa [hij] using this
  have ea := mem a ha
  have eb := mem b hb
  have ec := mem c hc
  grind
abbrev NoThreeSheetsAlongEdge := @figure_4_41

theorem p083_l12 (h : TriangulatedSurface T) (v : V) :
    (incident T.labels v).Finite := by
  rcases (incident T.labels v).eq_empty_or_nonempty with he | hne
  · rw [he]; exact finite_empty
  obtain ⟨i,l,_,hs,_⟩ := h.2.2.2 v hne
  exact (List.finite_toSet (i :: l)).subset fun j hj => (hs j).mpr hj
abbrev FiniteVertexStar := @p083_l12

lemma Face.corner {s : Finset V} (v : ↥s) :
    ∃ p : Face s, ∀ w, weight p w = if w = v.val then 1 else 0 := by
  refine ⟨⟨Pi.single v 1,single_mem_stdSimplex ℝ v⟩,fun w => ?_⟩
  by_cases hw : w ∈ s
  · simp [weight,hw,Pi.single_apply,Subtype.ext_iff]
  · have hne : w ≠ v.val := fun e => hw (e.symm ▸ v.property)
    simp [weight,hw,hne]

lemma Face.some_weight {s : Finset V} (p : Face s) :
    ∃ v ∈ s, weight p v ≠ 0 := by
  by_contra! h
  have hz : ∀ v : ↥s, p.val v = 0 := fun v => by
    simpa [weight,v.property] using h v.val v.property
  have := p.property.2
  simp [hz] at this

def tile (i : I) := range (T.chart i)

lemma tile_inter (i j : I) :
    (tile T i ∩ tile T j).Nonempty ↔ ∃ v, v ∈ T.labels i ∧ v ∈ T.labels j := by
  constructor
  · rintro ⟨x,⟨p,rfl⟩,⟨q,he⟩⟩
    obtain ⟨v,hv,hp⟩ := Face.some_weight p
    refine ⟨v,hv,?_⟩
    by_contra hn
    rw [← (T.fibers j i q p).mp he] at hp
    exact hp (dif_neg hn)
  · rintro ⟨v,hi,hj⟩
    obtain ⟨p,hp⟩ := Face.corner (s := T.labels i) ⟨v,hi⟩
    obtain ⟨q,hq⟩ := Face.corner (s := T.labels j) ⟨v,hj⟩
    exact ⟨_,⟨p,rfl⟩,⟨q,(T.fibers _ _ _ _).mpr (funext fun w => (hq w).trans (hp w).symm)⟩⟩

end
end Kinsey.TopologyOfSurfaces.Chapter04
