import Kinsey.TopologyOfSurfaces.Chapter04.ClosedLists
import Kinsey.TopologyOfSurfaces.Chapter04.Interlacing
import Kinsey.TopologyOfSurfaces.Chapter05.Genus
import Kinsey.TopologyOfSurfaces.Chapter05.Meshes

/-! Exercise 5.10: the surfaces of Exercises 4.16 and 4.17 from their Euler characteristics.
The characteristic alone decides the type when it is odd. When it is even one has to look for
consistent directions of the faces as well. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words

/-- How the boundary of the triangle with corners `p` runs along the edge from `a` to `b`. -/
def along (p : Corners n) (a b : Fin n) : ℤ :=
  (if p.1 = a ∧ p.2.1 = b then 1 else 0) + (if p.2.1 = a ∧ p.2.2 = b then 1 else 0) -
    (if p.1 = a ∧ p.2.2 = b then 1 else 0)

/-- The triangles can be directed so that neighbors run oppositely along their common edge. -/
def Directed (T : Fin m → Corners n) : Prop :=
  ∃ s : Fin m → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧ ∀ a b, ∑ i, s i * along (T i) a b = 0

/-- A tree of neighboring triangles, with the sign that each passes on to the next. -/
structure Spread (T : Fin m → Corners n) (root : Fin m) (par : Fin m → Fin m)
    (sign : Fin m → ℤ) (edge : Fin m → Fin n × Fin n) (depth : ℕ) : Prop where
  start : sign root = 1
  unit : ∀ i, sign i = 1 ∨ sign i = -1
  reach : ∀ i, par^[depth] i = root
  other : ∀ i, i ≠ root → par i ≠ i
  seam : ∀ i, i ≠ root → along (T i) (edge i).1 (edge i).2 ≠ 0 ∧
    sign i * along (T i) (edge i).1 (edge i).2 +
      sign (par i) * along (T (par i)) (edge i).1 (edge i).2 = 0
  only : ∀ i, i ≠ root → ∀ j, j ≠ i → j ≠ par i → along (T j) (edge i).1 (edge i).2 = 0
  fixed : par root = root

/-- The boundary equations along the tree leave one free coefficient. -/
lemma Spread.solve {T : Fin m → Corners n} {root par sign edge depth}
    (h : Spread T root par sign edge depth) {x : Fin m → ℤ}
    (hx : ∀ a b, ∑ i, x i * along (T i) a b = 0) (i : Fin m) : x i = x root * sign i := by
  have step (i) : sign i * x i = sign (par i) * x (par i) := by
    by_cases hi : i = root
    · rw [hi,h.fixed]
    obtain ⟨ne,eq⟩ := h.seam i hi
    have e := hx (edge i).1 (edge i).2
    rw [Finset.sum_eq_add i (par i) (Ne.symm (h.other i hi))
      (fun j _ hj => by rw [h.only i hi j hj.1 hj.2,mul_zero]) (by simp) (by simp)] at e
    have k : (sign i * x i - sign (par i) * x (par i)) *
        along (T i) (edge i).1 (edge i).2 = 0 := by
      have a := h.unit i
      have b := h.unit (par i)
      rcases a with a | a <;> rcases b with b | b <;> rw [a,b] at eq ⊢
      · linear_combination e - x (par i) * eq
      · linear_combination e + x (par i) * eq
      · linear_combination -e + x (par i) * eq
      · linear_combination -e - x (par i) * eq
    have := (mul_eq_zero.mp k).resolve_right ne
    linarith
  have all (t : ℕ) : ∀ i, sign i * x i = sign (par^[t] i) * x (par^[t] i) := by
    induction t with
    | zero => intro i; rfl
    | succ t ih => intro i; rw [step i,ih (par i),Function.iterate_succ_apply]
  have e := all depth i
  rw [h.reach i,h.start] at e
  rcases h.unit i with a | a <;> rw [a] at e ⊢ <;> linarith

lemma Spread.directed {T : Fin m → Corners n} {root par sign edge depth}
    (h : Spread T root par sign edge depth)
    (ok : ∀ a b, ∑ i, sign i * along (T i) a b = 0) : Directed T := ⟨sign,h.unit,ok⟩

lemma Spread.undirected {T : Fin m → Corners n} {root par sign edge depth}
    (h : Spread T root par sign edge depth) {a b : Fin n}
    (bad : ∑ i, sign i * along (T i) a b ≠ 0) : ¬ Directed T := by
  rintro ⟨x,hx,eq⟩
  have e : x root * ∑ i, sign i * along (T i) a b = 0 := by
    rw [← eq a b,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h.solve eq i,mul_assoc]
  have := (mul_eq_zero.mp e).resolve_right bad
  rcases hx root with k | k <;> omega

/-- A polygon has `k` vertices once its paired sides are glued. -/
def Vertices {n : ℕ} (w : Fin n → Mark) (k : ℕ) : Prop :=
  ∃ q : Fin n → Fin k, Function.Surjective q ∧
    ∀ i j, identified (cornerPairs w) i j ↔ q i = q j

lemma vertices {n k : ℕ} (w : Fin n → Mark) (q : Fin n → Fin k) (rep : Fin k → Fin n)
    (par : Fin n → Fin n) (d : ℕ) (left : ∀ c, q (rep c) = c)
    (ok : ∀ p ∈ cornerPairs w, q p.1 = q p.2)
    (near : ∀ i, par i = i ∨ (i,par i) ∈ cornerPairs w ∨ (par i,i) ∈ cornerPairs w)
    (reach : ∀ i, par^[d] i = rep (q i)) : Vertices w k := by
  refine ⟨q,fun c => ⟨rep c,left c⟩,fun i j => ?_⟩
  rw [p088_l03]
  constructor
  · intro h
    induction h with
    | rel x y h => exact ok (x,y) h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  · intro h
    have step (i) : Relation.EqvGen (fun x y => (x,y) ∈ cornerPairs w) i (par i) := by
      rcases near i with h | h | h
      · rw [h]; exact .refl _
      · exact .rel _ _ h
      · exact .symm _ _ (.rel _ _ h)
    have all (t : ℕ) : ∀ i, Relation.EqvGen (fun x y => (x,y) ∈ cornerPairs w) i (par^[t] i) := by
      induction t with
      | zero => exact fun i => .refl _
      | succ t ih => intro i; rw [Function.iterate_succ_apply]; exact .trans _ _ _ (step i) (ih _)
    have a := all d i
    have b := all d j
    rw [reach] at a b
    rw [h] at a
    exact .trans _ _ _ a (.symm _ _ b)

/-- An odd characteristic leaves one closed normal form. -/
lemma odd_form {k : ℕ} {c : ℤ} (hk : Odd k) (hc : c = 2 - k) (a : Normal)
    (ha : a.holes = 0) (h : a.chi = c) : a.twisted = true ∧ a.genus = k := by
  have t := (p113_l06 a ha).2 (by
    rw [h,hc]; obtain ⟨r,rfl⟩ := hk; exact ⟨-r,by push_cast; ring⟩)
  simp only [Normal.chi,ha,t,if_true] at h
  exact ⟨t,by omega⟩

/-- With an even characteristic the directions of the faces decide. -/
lemma even_form (g : ℕ) (a : Normal) (ha : a.holes = 0) (h : a.chi = 2 - 2*(g : ℤ)) :
    (a.twisted = false → a.genus = g) ∧ (a.twisted = true → a.genus = 2*g) := by
  constructor <;> intro t <;> simp [Normal.chi,ha,t] at h <;> omega

lemma firstMesh_spread : Spread firstMeshTriples 0
    ![0,14,1,11,25,17,25,6,9,14,0,0,11,12,10,7,13,0,3,18,9,1,12,5,10,17]
    ![1,1,-1,1,-1,-1,-1,1,-1,-1,-1,-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,1,1]
    ![(0,1),(1,11),(1,9),(0,2),(1,7),(0,6),(6,7),(4,7),(4,10),(4,11),(1,3),(0,3),(2,3),(2,5),(1,
    4),(4,5),(1,5),(0,1),(2,8),(7,8),(10,11),(9,11),(3,5),(6,8),(3,4),(1,6)] 5 := by
  constructor <;> decide +kernel

/-- Exercise 5.10 for the list of Exercise 4.16(1). The characteristic is -1, which is odd, so
the surface is the sum of three projective planes. -/
theorem exercise_5_10_16_1 :
    census firstMesh = ⟨12,39,26⟩ ∧ (census firstMesh).chi = -1 ∧
    (∀ a : Normal, a.holes = 0 → a.chi = (census firstMesh).chi → a.twisted = true ∧ a.genus = 3) ∧
    IteratedSum ProjectivePlane 3 (MeshSpace firstMesh) := by
  have c : census firstMesh = ⟨12,39,26⟩ := by decide +kernel
  have x : (census firstMesh).chi = -1 := by rw [c]; decide
  exact ⟨c,x,fun a ha h => odd_form (by decide) (by rw [x]; norm_num) a ha h,exercise_4_16_1.2⟩
abbrev FirstListReclassified := exercise_5_10_16_1

lemma secondMesh_spread : Spread secondMeshTriples 0
    ![0,0,1,2,3,4,7,52,9,10,11,0,23,12,15,9,10,20,17,36,22,20,11,22,25,0,25,26,1,28,32,32,2,3,
    35,27,37,53,37,21,39,30,43,31,18,46,16,15,47,51,14,53,24,26]
    ![1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1,-1,-1,-1,-1,
    1,-1,1,-1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,1,-1,-1]
    ![(0,1),(0,7),(0,6),(0,14),(0,5),(0,23),(0,9),(2,9),(0,18),(0,4),(0,25),(0,1),(2,22),(18,
    22),(13,18),(4,18),(4,25),(21,25),(21,24),(15,16),(22,25),(21,22),(1,25),(1,22),(1,8),(1,7),
    (7,8),(7,11),(6,7),(6,10),(6,19),(14,19),(6,14),(5,14),(10,15),(10,11),(11,16),(11,12),(12,
    16),(17,21),(16,21),(5,19),(19,20),(15,19),(20,24),(3,24),(4,24),(4,13),(3,13),(9,12),(13,
    17),(8,12),(2,8),(8,11)] 6 := by
  constructor <;> decide +kernel

/-- Exercise 5.10 for the list of Exercise 4.16(2). The characteristic is -1, which is odd, so
the surface is the sum of three projective planes. -/
theorem exercise_5_10_16_2 :
    census secondMesh = ⟨26,81,54⟩ ∧ (census secondMesh).chi = -1 ∧
    (∀ a : Normal, a.holes = 0 → a.chi = (census secondMesh).chi → a.twisted = true ∧ a.genus = 3) ∧
    IteratedSum ProjectivePlane 3 (MeshSpace secondMesh) := by
  have c : census secondMesh = ⟨26,81,54⟩ := by decide +kernel
  have x : (census secondMesh).chi = -1 := by rw [c]; decide
  exact ⟨c,x,fun a ha h => odd_form (by decide) (by rw [x]; norm_num) a ha h,exercise_4_16_2.2⟩
abbrev SecondListReclassified := exercise_5_10_16_2

lemma thirdMesh_spread : Spread thirdMeshTriples 0
    ![0,0,1,2,5,0,3,2,6,8,9,15,8,14,16,14,33,16,17,18,29,20,23,24,17,7,1,26,4,31,0,30,33,5]
    ![1,-1,1,1,-1,-1,-1,1,-1,1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1,1,-1]
    ![(0,1),(0,1),(1,4),(4,6),(3,5),(1,3),(5,6),(1,6),(5,8),(8,9),(9,13),(10,13),(5,9),(5,11),
    (5,13),(11,13),(5,7),(7,13),(7,14),(11,14),(7,8),(8,11),(12,14),(8,14),(13,14),(1,8),(0,4),
    (2,4),(3,4),(3,7),(0,3),(2,3),(1,7),(1,5)] 7 := by
  constructor <;> decide +kernel

/-- Exercise 5.10 for the list of Exercise 4.16(3). The characteristic is -2 and the triangles
can be directed consistently, so the surface is the sum of two tori. -/
theorem exercise_5_10_16_3 :
    census thirdMesh = ⟨15,51,34⟩ ∧ (census thirdMesh).chi = -2 ∧ Directed thirdMeshTriples ∧
    (∀ a : Normal, a.holes = 0 → a.chi = (census thirdMesh).chi → a.twisted = false → a.genus = 2) ∧
    IteratedSum Torus 2 (MeshSpace thirdMesh) := by
  have c : census thirdMesh = ⟨15,51,34⟩ := by decide +kernel
  have x : (census thirdMesh).chi = -2 := by rw [c]; decide
  exact ⟨c,x,thirdMesh_spread.directed (by decide +kernel),
    fun a ha h => (even_form 2 a ha (by rw [h,x]; norm_num)).1,exercise_4_16_3.2⟩
abbrev ThirdListReclassified := exercise_5_10_16_3

/-! The polygons of Exercise 4.17. -/

def firstPolygon : Word :=
    [Mark.mk 0 true,Mark.mk 1 true,Mark.mk 2 true,Mark.mk 3 true,Mark.mk 4 true,Mark.mk 2 false,
    Mark.mk 3 true,Mark.mk 0 false,Mark.mk 1 false,Mark.mk 4 false]

lemma firstPolygon_vertices : Vertices (n := 10) firstPolygon.get 1 :=
  vertices (n := 10) firstPolygon.get
    ![0,0,0,0,0,0,0,0,0,0] ![0]
    ![0,7,8,6,0,9,2,4,0,1] 5
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def secondPolygon : Word :=
    [Mark.mk 0 true,Mark.mk 4 false,Mark.mk 0 false,Mark.mk 1 true,Mark.mk 3 true,
    Mark.mk 1 false,Mark.mk 2 true,Mark.mk 4 true,Mark.mk 3 false,Mark.mk 2 false]

lemma secondPolygon_vertices : Vertices (n := 10) secondPolygon.get 2 :=
  vertices (n := 10) secondPolygon.get
    ![0,1,1,0,1,1,0,1,1,1] ![0,1]
    ![0,1,1,0,5,8,0,2,1,7] 3
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def fourthPolygon : Word :=
    [Mark.mk 0 true,Mark.mk 1 true,Mark.mk 2 true,Mark.mk 3 true,Mark.mk 1 true,Mark.mk 4 true,
    Mark.mk 0 true,Mark.mk 5 true,Mark.mk 6 true,Mark.mk 3 false,Mark.mk 6 false,Mark.mk 7 true,
    Mark.mk 2 true,Mark.mk 8 true,Mark.mk 5 true,Mark.mk 4 false,Mark.mk 8 true,Mark.mk 7 false]

lemma fourthPolygon_vertices : Vertices (n := 18) fourthPolygon.get 2 :=
  vertices (n := 18) fourthPolygon.get
    ![0,1,1,1,1,1,0,1,0,1,1,0,1,1,1,0,1,1] ![0,1]
    ![0,1,12,10,1,2,0,1,11,4,9,0,17,3,7,6,13,14] 6
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Exercise 5.10 for the first polygon of Exercise 4.17. One vertex, five edges and one face give
the odd characteristic -3, so the surface is the sum of five projective planes. -/
theorem exercise_5_10_17_1 :
    Vertices (n := 10) firstPolygon.get 1 ∧ euler 1 (firstPolygon.length / 2) 1 = -3 ∧
    (∀ a : Normal, a.holes = 0 → a.chi = -3 → a.twisted = true ∧ a.genus = 5) ∧
    IteratedSum ProjectivePlane 5 (Pasted [firstPolygon]) :=
  ⟨firstPolygon_vertices,by decide,
    fun a ha h => odd_form (by decide) (by norm_num) a ha h,exercise_4_17_1⟩
abbrev FirstPolygonReclassified := exercise_5_10_17_1

/-- Exercise 5.10 for the second polygon of Exercise 4.17. The characteristic is -2 and no pair is
twisted, so the surface is the sum of two tori. -/
theorem exercise_5_10_17_2 :
    Vertices (n := 10) secondPolygon.get 2 ∧ euler 2 (secondPolygon.length / 2) 1 = -2 ∧
    (∀ p ∈ secondPolygon, ∀ q ∈ secondPolygon, p ≠ q → ¬ Twisted p q) ∧
    secondPolygon.Nodup ∧
    (∀ a : Normal, a.holes = 0 → a.chi = -2 → a.twisted = false → a.genus = 2) ∧
    IteratedSum Torus 2 (Pasted [secondPolygon]) := by
  refine ⟨secondPolygon_vertices,by decide,?_,by decide,
    fun a ha h => (even_form 2 a ha (by rw [h]; norm_num)).1,exercise_4_17_2⟩
  rintro ⟨a,b⟩ _ ⟨c,d⟩ _ ne ⟨h,k⟩
  exact ne (by simp_all)
abbrev SecondPolygonReclassified := exercise_5_10_17_2

/-- Exercise 5.10 for the fourth polygon of Exercise 4.17. The characteristic is -6. The side 1
occurs twice in the same direction, so the surface is the sum of eight projective planes. -/
theorem exercise_5_10_17_4 :
    Vertices (n := 18) fourthPolygon.get 2 ∧ euler 2 (fourthPolygon.length / 2) 1 = -6 ∧
    Twisted (fourthPolygon.get ⟨1,by decide⟩) (fourthPolygon.get ⟨4,by decide⟩) ∧
    (∀ a : Normal, a.holes = 0 → a.chi = -6 → a.twisted = true → a.genus = 8) ∧
    IteratedSum ProjectivePlane 8 (Pasted [fourthPolygon]) :=
  ⟨fourthPolygon_vertices,by decide,⟨rfl,rfl⟩,
    fun a ha h => (even_form 4 a ha (by rw [h]; norm_num)).2,exercise_4_17_4⟩
abbrev FourthPolygonReclassified := exercise_5_10_17_4

end Kinsey.TopologyOfSurfaces.Chapter05
