import Kinsey.TopologyOfSurfaces.Chapter04.MeshDevelop
import Kinsey.TopologyOfSurfaces.Chapter05.Reclassified
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Values on the edges of a triangulated surface that add up around every triangle, and a count
of them from the numbers of vertices, edges and triangles. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.EdgeValues
open Chapter04 Chapter04.Words Function Module
noncomputable section
open scoped Classical

variable {m n : ℕ} (T : Fin m → Corners n) {K : Type*} [Field K]

/-- The triangle with corners `T i` has the edge from `a` to `b`. -/
def Holds (i : Fin m) (a b : Fin n) : Prop := a ∈ corners (T i) ∧ b ∈ corners (T i)

/-- The edges, each directed from its smaller to its larger vertex. -/
abbrev Edge := {e : Fin n × Fin n // e.1 < e.2 ∧ ∃ i, Holds T i e.1 e.2}

abbrev Vertex := ↥(used fun i => corners (T i))

/-- The value along the edge from `a` to `b`, in either direction. -/
def value (z : Edge T → K) (a b : Fin n) : K :=
  if h : a < b ∧ ∃ i, Holds T i a b then z ⟨(a,b),h⟩
  else if h : b < a ∧ ∃ i, Holds T i b a then -z ⟨(b,a),h⟩ else 0

variable {T}

lemma value_self (z : Edge T → K) (a : Fin n) : value T z a a = 0 := by simp [value]

lemma value_swap (z : Edge T → K) (a b : Fin n) : value T z b a = -value T z a b := by
  unfold value
  by_cases h : a < b ∧ ∃ i, Holds T i a b
  · rw [dif_pos h,dif_neg (fun k => lt_asymm h.1 k.1),dif_pos h]
  · by_cases k : b < a ∧ ∃ i, Holds T i b a
    · rw [dif_pos k,dif_neg h,dif_pos k,neg_neg]
    · rw [dif_neg k,dif_neg h,dif_neg h,dif_neg k,neg_zero]

lemma value_add (z y : Edge T → K) (a b : Fin n) :
    value T (z+y) a b = value T z a b + value T y a b := by
  unfold value
  split_ifs <;> simp [Pi.add_apply,add_comm]

lemma value_smul (r : K) (z : Edge T → K) (a b : Fin n) :
    value T (r•z) a b = r * value T z a b := by
  unfold value
  split_ifs <;> simp

lemma value_edge (z : Edge T → K) (e : Edge T) : value T z e.1.1 e.1.2 = z e := by
  unfold value; rw [dif_pos e.2]

lemma along_off {p : Corners n} {a b : Fin n} (h : ¬(a ∈ corners p ∧ b ∈ corners p)) :
    along p a b = 0 := by
  simp only [corners,Finset.mem_insert,Finset.mem_singleton] at h
  unfold along
  rw [if_neg (by grind),if_neg (by grind),if_neg (by grind)]; rfl

lemma along_on {p : Corners n} (up : Rising p) {a b : Fin n} (h : a < b) (ha : a ∈ corners p)
    (hb : b ∈ corners p) : along p a b = 1 ∨ along p a b = -1 := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨xy,yz⟩ := up
  dsimp only at xy yz
  simp only [corners,Finset.mem_insert,Finset.mem_singleton] at ha hb
  unfold along
  have xz := xy.trans yz
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | omega | simp_all [ne_of_lt,ne_of_gt]

lemma along_down {p : Corners n} (up : Rising p) {a b : Fin n} (h : ¬ a < b) :
    along p a b = 0 := by
  obtain ⟨xy,yz⟩ := up
  unfold along
  rw [if_neg (by rintro ⟨rfl,rfl⟩; exact h xy),if_neg (by rintro ⟨rfl,rfl⟩; exact h yz),
    if_neg (by rintro ⟨rfl,rfl⟩; exact h (xy.trans yz))]; rfl

variable (T K) in
def rim : Matrix (Fin m) (Edge T) K := fun i e => (along (T i) e.1.1 e.1.2 : K)

private lemma pick (z : Edge T → K) {a b : Fin n} (h : a < b ∧ ∃ i, Holds T i a b) :
    ∑ e : Edge T, (if a = e.1.1 ∧ b = e.1.2 then (1:K) else 0) * z e = value T z a b := by
  rw [Finset.sum_eq_single (⟨(a,b),h⟩ : Edge T)]
  · rw [if_pos ⟨rfl,rfl⟩,one_mul]; exact (value_edge z ⟨(a,b),h⟩).symm
  · intro e _ ne
    rw [if_neg,zero_mul]
    rintro ⟨rfl,rfl⟩; exact ne rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The sum of the values around a triangle. -/
lemma rim_value (up : ∀ i, Rising (T i)) (z : Edge T → K) (i : Fin m) :
    (rim T K).mulVecLin z i =
      value T z (T i).1 (T i).2.1 + value T z (T i).2.1 (T i).2.2 -
        value T z (T i).1 (T i).2.2 := by
  have a : (T i).1 ∈ corners (T i) := by simp [corners]
  have b : (T i).2.1 ∈ corners (T i) := by simp [corners]
  have c : (T i).2.2 ∈ corners (T i) := by simp [corners]
  rw [← pick z ⟨(up i).1,i,a,b⟩,← pick z ⟨(up i).2,i,b,c⟩,
    ← pick z ⟨(up i).1.trans (up i).2,i,a,c⟩,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  change ∑ e, rim T K i e * z e = _
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← add_mul,← sub_mul]
  simp only [rim,along]
  push_cast
  rfl

/-- Within a triangle the values add up. -/
lemma adds (up : ∀ i, Rising (T i)) {z : Edge T → K} (hz : (rim T K).mulVecLin z = 0)
    (i : Fin m) {a b c : Fin n} (ha : a ∈ corners (T i)) (hb : b ∈ corners (T i))
    (hc : c ∈ corners (T i)) : value T z a b + value T z b c = value T z a c := by
  have e := (rim_value up z i).symm.trans (congrFun hz i)
  have s := value_swap z
  have o := value_self z
  simp only [corners,Finset.mem_insert,Finset.mem_singleton] at ha hb hc
  have e' : value T z (T i).1 (T i).2.2 =
      value T z (T i).1 (T i).2.1 + value T z (T i).2.1 (T i).2.2 := by
    have : _ - _ = (0:K) := e
    linear_combination -this
  have s1 := s (T i).1 (T i).2.1
  have s2 := s (T i).2.1 (T i).2.2
  have s3 := s (T i).1 (T i).2.2
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc <;>
    rw [ha,hb,hc] <;> simp only [o,s1,s2,s3,e'] <;> ring

variable (T K) in
/-- Differences of values at the vertices. -/
def slopes : (Vertex T → K) →ₗ[K] (Edge T → K) where
  toFun f e := f ⟨e.1.2,by
      obtain ⟨i,h⟩ := e.2.2; exact face_sub (fun i => corners (T i)) i h.2⟩ -
    f ⟨e.1.1,by obtain ⟨i,h⟩ := e.2.2; exact face_sub (fun i => corners (T i)) i h.1⟩
  map_add' f g := by funext e; simp only [Pi.add_apply]; ring
  map_smul' r f := by funext e; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

lemma value_slopes (f : Vertex T → K) (i : Fin m) {a b : Fin n} (ha : a ∈ corners (T i))
    (hb : b ∈ corners (T i)) : value T (slopes T K f) a b =
      f ⟨b,face_sub (fun i => corners (T i)) i hb⟩ -
        f ⟨a,face_sub (fun i => corners (T i)) i ha⟩ := by
  rcases lt_trichotomy a b with h | h | h
  · exact value_edge (slopes T K f) ⟨(a,b),h,i,ha,hb⟩
  · subst h; rw [value_self,sub_self]
  · rw [value_swap]
    have := value_edge (slopes T K f) ⟨(b,a),h,i,hb,ha⟩
    dsimp only at this
    rw [this]; exact neg_sub _ _

lemma slopes_closed (up : ∀ i, Rising (T i)) (f : Vertex T → K) :
    slopes T K f ∈ LinearMap.ker (rim T K).mulVecLin := by
  rw [LinearMap.mem_ker]
  funext i
  have a : (T i).1 ∈ corners (T i) := by simp [corners]
  have b : (T i).2.1 ∈ corners (T i) := by simp [corners]
  have c : (T i).2.2 ∈ corners (T i) := by simp [corners]
  rw [rim_value up,value_slopes f i a b,value_slopes f i b c,value_slopes f i a c,Pi.zero_apply]
  ring

/-- One can pass from any triangle to any other across common edges. -/
def Linked (T : Fin m → Corners n) : Prop :=
  ∀ P : Fin m → Prop, (∀ i j, P i → adjacent (fun i => corners (T i)) i j → P j) →
    ∀ i j, P i → P j

lemma slopes_kernel (root : Fin m) (link : Linked T) :
    finrank K (LinearMap.ker (slopes T K)) = 1 := by
  let p : Vertex T := ⟨(T root).1,face_sub (fun i => corners (T i)) root (by simp [corners])⟩
  have const (f : Vertex T → K) (hf : f ∈ LinearMap.ker (slopes T K)) (v) : f v = f p := by
    have step (i) {a b : Fin n} (ha : a ∈ corners (T i)) (hb : b ∈ corners (T i)) :
        f ⟨b,face_sub (fun i => corners (T i)) i hb⟩ =
          f ⟨a,face_sub (fun i => corners (T i)) i ha⟩ := by
      have := value_slopes f i ha hb
      rw [LinearMap.mem_ker.mp hf] at this
      refine sub_eq_zero.mp (this.symm.trans ?_)
      simp [value]
    have all := link (fun i => ∀ a (ha : a ∈ corners (T i)),
      f ⟨a,face_sub (fun i => corners (T i)) i ha⟩ = f p) (by
        intro i j hi adj a ha
        obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (corners (T i) ∩ corners (T j)).card by
          have : (corners (T i) ∩ corners (T j)).card = 2 := adj
          omega)
        rw [Finset.mem_inter] at hb
        rw [step j hb.2 ha,hi b hb.1]) root
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp v.2
    exact all i (fun a ha => step root (by simp [corners]) ha) v.1 hi
  let c : LinearMap.ker (slopes T K) ≃ₗ[K] K :=
    { toFun := fun f => f.1 p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun r => ⟨fun _ => r,by
        rw [LinearMap.mem_ker]; funext e; exact sub_self r⟩
      left_inv := fun f => Subtype.ext (funext fun v => (const f.1 f.2 v).symm)
      right_inv := fun _ => rfl }
  rw [c.finrank_eq,finrank_self]

/-- The number of independent classes of edge values. -/
theorem count (up : ∀ i, Rising (T i)) (root : Fin m) (link : Linked T) {W : Type*}
    [AddCommGroup W] [Module K W] (c : LinearMap.ker (rim T K).mulVecLin →ₗ[K] W)
    (onto : Surjective c) (zero : ∀ z, c z = 0 ↔ ∃ f, slopes T K f = z.1) :
    finrank K W + Fintype.card (Vertex T) + m =
      Fintype.card (Edge T) + finrank K (LinearMap.ker (rim T K).transpose.mulVecLin) + 1 := by
  have one := LinearMap.finrank_range_add_finrank_ker c
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at one
  have two := LinearMap.finrank_range_add_finrank_ker (slopes T K)
  rw [slopes_kernel root link,finrank_fintype_fun_eq_card] at two
  have three := LinearMap.finrank_range_add_finrank_ker (rim T K).mulVecLin
  rw [finrank_fintype_fun_eq_card] at three
  have four := LinearMap.finrank_range_add_finrank_ker (rim T K).transpose.mulVecLin
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at four
  have five : finrank K (LinearMap.range (rim T K).transpose.mulVecLin) =
      finrank K (LinearMap.range (rim T K).mulVecLin) := (rim T K).rank_transpose
  have six : finrank K (LinearMap.ker c) = finrank K (LinearMap.range (slopes T K)) := by
    have e : (LinearMap.ker c).map (LinearMap.ker (rim T K).mulVecLin).subtype =
        LinearMap.range (slopes T K) := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact (zero z).mp hz
      · rintro ⟨f,rfl⟩
        exact ⟨⟨_,slopes_closed up f⟩,(zero _).mpr ⟨f,rfl⟩,rfl⟩
    rw [← e]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
      (Submodule.injective_subtype _) _))
  omega

lemma edge_count : Fintype.card (Edge T) = (sides fun i => corners (T i)).card := by
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun e _ => {e.1.1,e.1.2}) ?_ ?_ ?_
  · intro e _
    obtain ⟨i,h⟩ := e.2.2
    exact (in_sides _ _).mpr ⟨Finset.card_pair e.2.1.ne,i,by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h.1
      · rw [Finset.mem_singleton.mp hx]; exact h.2⟩
  · rintro ⟨⟨a,b⟩,ab,_⟩ _ ⟨⟨c,d⟩,cd,_⟩ _ h
    dsimp only at ab cd h
    have h1 : a ∈ ({c,d} : Finset (Fin n)) := h ▸ (by simp)
    have h2 : b ∈ ({c,d} : Finset (Fin n)) := h ▸ (by simp)
    have h3 : c ∈ ({a,b} : Finset (Fin n)) := h ▸ (by simp)
    simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2 h3
    have : a = c ∧ b = d := by omega
    exact Subtype.ext (Prod.ext this.1 this.2)
  · intro s hs
    obtain ⟨two,i,hi⟩ := (in_sides _ _).mp hs
    obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp two
    have ha := hi (Finset.mem_insert_self a {b})
    have hb := hi (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rcases lt_or_gt_of_ne ab with h | h
    · exact ⟨⟨(a,b),h,i,ha,hb⟩,Finset.mem_univ _,rfl⟩
    · exact ⟨⟨(b,a),h,i,hb,ha⟩,Finset.mem_univ _,Finset.pair_comm b a⟩

end
end Kinsey.TopologyOfSurfaces.Chapter05.EdgeValues
