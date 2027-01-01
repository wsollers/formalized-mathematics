import Kinsey.TopologyOfSurfaces.Chapter04.Stars
import Kinsey.TopologyOfSurfaces.Chapter05.EulerInvariant
import Kinsey.TopologyOfSurfaces.Chapter05.Reclassified

/-! Triangle lists with boundary. Filling each boundary circuit with a cone gives a closed
list, whose characteristic and directions name its standard surface. Removing the open cones
again shows which surface with holes the original list describes. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words EdgeValues Set Topology

/-- `X` is `Y` with the interiors of `k` separate discs removed. -/
def Holed (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (k : ℕ) : Prop :=
  ∃ p : Fin k → Patch Y,
    Pairwise (fun i j => Disjoint (range (p i).map) (range (p j).map)) ∧
    Nonempty (X ≃ₜ ↥((⋃ i, (p i).core)ᶜ))

/-- `X` is the closed standard surface of `a` with `a.holes` separate open discs removed. -/
abbrev Pierced (X : Type) [TopologicalSpace X] (a : Normal) : Prop :=
  Holed X (Pasted [a.word]) a.holes

/-- Carry a patch along a homeomorphism. -/
def carry {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (p : Patch X) : Patch Y where
  map := e ∘ p.map
  embedding := e.isEmbedding.comp p.embedding
  openCore := by rw [image_comp]; exact e.isOpenMap _ p.openCore

lemma carry_core {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (p : Patch X) :
    (carry e p).core = e '' p.core :=
  image_comp e p.map {z | ‖z.val‖ < 1}

lemma carry_range {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (p : Patch X) :
    range (carry e p).map = e '' range p.map :=
  range_comp e p.map

lemma Holed.congr {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {k : ℕ}
    (h : Holed X Y k) (q : Y ≃ₜ Z) : Holed X Z k := by
  obtain ⟨p,dis,⟨g⟩⟩ := h
  refine ⟨fun i => carry q (p i),fun i j ij => ?_,⟨g.trans ?_⟩⟩
  · change Disjoint (range (carry q (p i)).map) (range (carry q (p j)).map)
    rw [carry_range,carry_range,disjoint_image_iff q.injective]
    exact dis ij
  · refine (q.image _).trans (Homeomorph.setCongr ?_)
    rw [image_compl_eq q.bijective,image_iUnion]
    simp only [carry_core]

/-- A finite table certifies that a list of triangles closes up around every side and vertex. -/
lemma closed_table {m n : ℕ} (L : Mesh m n) (a : Fin n → Fin m) (rest : Fin n → List (Fin m))
    (h : ∀ i, (L i).card = 3) (hi : ∀ i j, L i = L j → i = j)
    (he : ∀ x y, x ≠ y → edgeCount L x y = 0 ∨ edgeCount L x y = 2)
    (hv : ∀ v, (a v :: rest v).Nodup ∧ (∀ j, j ∈ a v :: rest v ↔ v ∈ L j) ∧
      (a v :: (rest v ++ [a v])).IsChain (adjacent L)) : ClosedSurfaceIncidence L := by
  refine ⟨h,fun {i j} => hi i j,?_,fun v _ => ⟨a v,rest v,hv v⟩⟩
  rintro e hn ⟨i,hi⟩
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hn
  have hmem (j) : j ∈ edgeStar L {x,y} ↔
      j ∈ Finset.univ.filter (fun t => x ∈ L t ∧ y ∈ L t) := by simp [mem_edgeStar_pair]
  have pos : 0 < edgeCount L x y := Finset.card_pos.mpr ⟨i,(hmem i).mp hi⟩
  obtain ⟨p,q,hpq,ht⟩ := Finset.card_eq_two.mp ((he x y hxy).resolve_left pos.ne')
  refine ⟨p,q,hpq,?_⟩
  ext j
  rw [hmem,ht]
  simp

instance {m n : ℕ} (L : Mesh m n) : DecidableRel (adjacent L) := fun i j =>
  inferInstanceAs (Decidable ((L i ∩ L j).card = 2))

/-- Triangles that are chained together by common vertices form a connected space. -/
lemma linked_mesh {m n : ℕ} (L : Mesh m n) (root : Fin m) (par : Fin m → Fin m) (d : ℕ)
    (reach : ∀ i, par^[d] i = root) (meet : ∀ i, (L i ∩ L (par i)).Nonempty) :
    ConnectedSpace (MeshSpace L) := by
  have line (i : Fin m) (x y : MeshSpace L) (hx : ∀ v, v ∉ L i → x.val v = 0)
      (hy : ∀ v, v ∉ L i → y.val v = 0) : Joined x y := by
    have ok (t : unitInterval) : (∀ v, 0 ≤ (1-t.val)*x.val v + t.val*y.val v) ∧
        OnMesh L (fun v => (1-t.val)*x.val v + t.val*y.val v) ∧
        ∑ v, ((1-t.val)*x.val v + t.val*y.val v) = 1 := by
      have t0 := t.property.1
      have t1 := t.property.2
      refine ⟨fun v => add_nonneg (mul_nonneg (by linarith) (x.property.1 v))
        (mul_nonneg t0 (y.property.1 v)),⟨i,fun v hv => by simp [hx v hv,hy v hv]⟩,?_⟩
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,x.property.2.2,y.property.2.2]
      ring
    exact ⟨⟨⟨fun t => ⟨fun v => (1-t.val)*x.val v + t.val*y.val v,ok t⟩,by fun_prop⟩,
      Subtype.ext (funext fun v => by simp),Subtype.ext (funext fun v => by simp)⟩⟩
  have point (i : Fin m) (v : Fin n) (hv : v ∈ L i) : ∃ x : MeshSpace L, ∀ w, w ≠ v → x.val w = 0 :=
    ⟨⟨Pi.single v 1,fun w => by rw [Pi.single_apply]; split_ifs <;> norm_num,
      ⟨i,fun w hw => Pi.single_eq_of_ne (fun e => hw (by rw [e]; exact hv)) _⟩,by simp⟩,
      fun w hw => Pi.single_eq_of_ne hw _⟩
  obtain ⟨c,hc⟩ := meet root
  have cr := (Finset.mem_inter.mp hc).1
  obtain ⟨o,ho⟩ := point root c cr
  have all (t : ℕ) : ∀ i, par^[t] i = root → ∀ x : MeshSpace L, (∀ v, v ∉ L i → x.val v = 0) → Joined x o := by
    induction t with
    | zero =>
      intro i hi x hx
      change i = root at hi
      subst hi
      exact line i x o hx fun v hv => ho v fun e => hv (e ▸ cr)
    | succ t ih =>
      intro i hi x hx
      obtain ⟨v,hv⟩ := meet i
      obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hv
      obtain ⟨y,hy⟩ := point i v h1
      exact (line i x y hx fun w hw => hy w fun e => hw (e ▸ h1)).trans
        (ih (par i) hi y fun w hw => hy w fun e => hw (e ▸ h2))
  have : PathConnectedSpace (MeshSpace L) := by
    refine ⟨⟨o⟩,fun x y => ?_⟩
    obtain ⟨i,hi⟩ := x.property.2.1
    obtain ⟨j,hj⟩ := y.property.2.1
    exact (all d i (reach i) x hi).trans (all d j (reach j) y hj).symm
  infer_instance

/-- The characteristic and the directions of the capped list name the surface with holes. -/
theorem capped {m n m' : ℕ} (a : Normal) (L : Mesh m n) (T : Fin m' → Corners (n+a.holes))
    (root : Fin m') (up : ∀ i, Rising (T i)) (closed : ClosedSurfaceIncidence fun i => corners (T i))
    (conn : ConnectedSpace (Space T))
    (chi : (meshEuler fun i => corners (T i)) = a.chi + a.holes)
    (dir : Directed T ↔ a.twisted = false)
    (k : Fin a.holes → ℕ) (u : Fin a.holes → ℕ → Fin (n+a.holes))
    (fan : ∀ i, Fan (fun i => corners (T i)) (Fin.natAdd n i) (k i) (u i))
    (old : ∀ i, ∃ j, ∀ v ∈ L i, Fin.castAdd a.holes v ∈ corners (T j))
    (new : ∀ j, ∃ i, ∀ v, Fin.castAdd a.holes v ∈ corners (T j) → v ∈ L i)
    (apart : ∀ i j b c, Fin.natAdd n b ∈ corners (T i) → Fin.natAdd n c ∈ corners (T j) → b ≠ c →
      Disjoint (corners (T i)) (corners (T j))) : Pierced (MeshSpace L) a := by
  obtain ⟨v,ne,hp,⟨e⟩⟩ := develop_mesh (Fin.pos root) closed conn
  obtain ⟨b,hb,⟨f⟩⟩ := word_normal hp ne
  have t := mesh_type up root closed hb (e.trans f)
  have kind : a.twisted = b.twisted := by
    have := dir.symm.trans t.2
    cases h1 : a.twisted <;> cases h2 : b.twisted <;> simp [h1,h2] at this ⊢
  have size : a.genus = b.genus := by
    have := chi.symm.trans t.1
    simp only [Normal.chi,hb,kind] at this
    split_ifs at this <;> push_cast at this <;> omega
  have same : b.word = a.word := by simp only [Normal.word,kind,size]
  rw [same] at f
  exact Holed.congr (uncapped L _ k u fan old new apart) (e.trans f)

/-- The polygons of the sphere, the projective plane and the Klein bottle. -/
lemma sphere_named (k : ℕ) (h) : Nonempty (Pasted [(⟨false,0,k,h⟩ : Normal).word] ≃ₜ Chapter01.Globe) :=
  sphere_word 0

lemma plane_named (k : ℕ) (h) : Nonempty (Pasted [(⟨true,1,k,h⟩ : Normal).word] ≃ₜ ProjectivePlane) :=
  plane_word 0

lemma klein_named (k : ℕ) (h) : Nonempty (Pasted [(⟨true,2,k,h⟩ : Normal).word] ≃ₜ KleinBottle) := by
  obtain ⟨e⟩ := klein_turn (a := 1) (b := 0) (by decide) (P := []) (V := []) free_nil free_nil free_nil free_nil
  obtain ⟨f⟩ := klein_word (a := 1) (b := 0) (by decide)
  exact ⟨e.symm.trans f⟩

/-- The boundary sides of a list, arranged in circuits without common vertices. -/
def Circuits {m n : ℕ} (L : Mesh m n) (c : List (List (Fin n))) : Prop :=
  c.flatten.Nodup ∧ ∀ x y, x ≠ y → (edgeCount L x y = 1 ↔
    ∃ r ∈ c, (x,y) ∈ r.zip (r.rotate 1) ∨ (y,x) ∈ r.zip (r.rotate 1))

instance {m n : ℕ} (L : Mesh m n) (c) : Decidable (Circuits L c) := by
  unfold Circuits; infer_instance

/-- The triangles can be directed so that neighbors run oppositely along each inner side. -/
def DirectedInside {m n : ℕ} (T : Fin m → Corners n) : Prop :=
  ∃ s : Fin m → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧
    ∀ a b, edgeCount (fun i => corners (T i)) a b = 2 → ∑ i, s i * along (T i) a b = 0

/-- Passing around a closed chain of neighbors must restore the direction. -/
lemma chain_undirected {m n r : ℕ} {T : Fin m → Corners n} (c : ℕ → Fin m) (e : ℕ → Fin n × Fin n)
    (back : c r = c 0) (two : ∀ i < r, edgeCount (fun i => corners (T i)) (e i).1 (e i).2 = 2)
    (ne : ∀ i < r, c i ≠ c (i+1))
    (unit : ∀ i < r, along (T (c i)) (e i).1 (e i).2 * along (T (c i)) (e i).1 (e i).2 = 1)
    (only : ∀ i < r, ∀ j, j ≠ c i → j ≠ c (i+1) → along (T j) (e i).1 (e i).2 = 0)
    (odd : ∏ i ∈ Finset.range r, -(along (T (c i)) (e i).1 (e i).2 * along (T (c (i+1))) (e i).1 (e i).2) = -1) :
    ¬ DirectedInside T := by
  rintro ⟨s,hs,eq⟩
  have step (i) (hi : i < r) : s (c i) =
      -(along (T (c i)) (e i).1 (e i).2 * along (T (c (i+1))) (e i).1 (e i).2) * s (c (i+1)) := by
    have q := eq _ _ (two i hi)
    rw [Finset.sum_eq_add (c i) (c (i+1)) (ne i hi)
      (fun j _ hj => by rw [only i hi j hj.1 hj.2,mul_zero]) (by simp) (by simp)] at q
    linear_combination along (T (c i)) (e i).1 (e i).2 * q - s (c i) * unit i hi
  have all : ∀ t ≤ r, s (c 0) = (∏ i ∈ Finset.range t,
      -(along (T (c i)) (e i).1 (e i).2 * along (T (c (i+1))) (e i).1 (e i).2)) * s (c t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      rw [Finset.prod_range_succ,mul_assoc,← step t (by omega)]
      exact ih (by omega)
  have := all r (le_refl r)
  rw [odd,back] at this
  rcases hs (c 0) with h | h <;> omega

end Kinsey.TopologyOfSurfaces.Chapter05
