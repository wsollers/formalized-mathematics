import Kinsey.TopologyOfSurfaces.Chapter05.Trees

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter01 Function

namespace TreeCatalogue

variable {A B G : Drawing}

def EndsAt (G : Drawing) (e : Fin G.strokes) (x y : Fin G.vertices) : Prop :=
  (x = ports G e false ∧ y = ports G e true) ∨
  (x = ports G e true ∧ y = ports G e false)

def Preserves (A B : Drawing) (v : Fin A.vertices → Fin B.vertices)
    (e : Fin A.strokes → Fin B.strokes) : Prop :=
  ∀ i, EndsAt B (e i) (v (ports A i false)) (v (ports A i true))

def Isomorphic (A B : Drawing) : Prop :=
  ∃ (v : Fin A.vertices ≃ Fin B.vertices) (e : Fin A.strokes ≃ Fin B.strokes),
    Preserves A B v e

private def Fits (A G : Drawing) : Prop :=
  ∃ (v : Fin A.vertices → Fin G.vertices) (e : Fin A.strokes → Fin G.strokes),
    Injective v ∧ Injective e ∧ Preserves A G v e

private lemma compose (ab : Fits A B) (bg : Fits B G) : Fits A G := by
  obtain ⟨v,e,hv,he,h⟩ := ab
  obtain ⟨w,d,hw,hd,k⟩ := bg
  refine ⟨w ∘ v,d ∘ e,hw.comp hv,hd.comp he,fun i => ?_⟩
  simp only [comp_apply]
  rcases h i with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
    exact k (e i)
  rw [a,b]
  exact (k (e i)).elim (fun p => .inr ⟨p.2,p.1⟩) (fun p => .inl ⟨p.2,p.1⟩)

private def grow (A : Drawing) (j : Fin A.vertices) : Drawing where
  vertices := A.vertices + 1
  strokes := A.strokes + 1
  attach p := Fin.lastCases (motive := fun _ => Fin (A.vertices+1))
    (if p.2 then Fin.last A.vertices else j.castSucc)
    (fun i => (ports A i p.2).castSucc) p.1

private lemma extend_inj {n : ℕ} {X : Type} {f : Fin n → X} {z : X}
    (inj : Injective f) (fresh : z ∉ Set.range f) :
    Injective (Fin.lastCases (motive := fun _ => X) z f) := by
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [Fin.lastCases_last,Fin.lastCases_castSucc]
  · exact fun _ => True.intro
  · exact fun h => (fresh ⟨_,h.symm⟩).elim
  · exact fun h => (fresh ⟨_,h⟩).elim
  · exact fun h => congrArg Fin.castSucc (inj h)

-- A proper nonempty set of vertices has a crossing edge. Its outside
-- end and the edge itself are both fresh, even for a multigraph.
private lemma extend (connected : Graph G) (placed : Fits A G)
    (positive : 0 < A.vertices) (small : A.vertices < G.vertices) :
    ∃ j, Fits (grow A j) G := by
  obtain ⟨v,e,hv,he,h⟩ := placed
  have missing : ¬ Surjective v := by
    intro onto
    have bound := Fintype.card_le_of_surjective v onto
    simp only [Fintype.card_fin] at bound
    exact small.not_ge bound
  obtain ⟨z,hz⟩ : ∃ z, z ∉ Set.range v :=
    not_forall.mp (show ¬ ∀ z, z ∈ Set.range v from missing)
  have crosses : ∃ d, ∃ j, ∃ y ∉ Set.range v, EndsAt G d (v j) y := by
    by_contra none
    have constant : ConstantOnEdges (ports G) Finset.univ (fun x => x ∈ Set.range v) := by
      intro d _
      apply propext
      constructor
      · rintro ⟨j,hj⟩
        exact Classical.byContradiction fun out => none ⟨d,j,_,out,.inl ⟨hj,rfl⟩⟩
      · rintro ⟨j,hj⟩
        exact Classical.byContradiction fun out => none ⟨d,j,_,out,.inr ⟨hj,rfl⟩⟩
    let start : Fin A.vertices := ⟨0,positive⟩
    have same := ((p097_l24_connected G).mp connected).2 (v start) z _ constant
    exact hz ((iff_of_eq same).mp ⟨start,rfl⟩)
  obtain ⟨d,j,y,outside,link⟩ := crosses
  have unused : d ∉ Set.range e := by
    rintro ⟨i,rfl⟩
    apply outside
    rcases h i with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases link with ⟨_,c⟩ | ⟨_,c⟩
    · exact ⟨_,b.trans c.symm⟩
    · exact ⟨_,a.trans c.symm⟩
    · exact ⟨_,a.trans c.symm⟩
    · exact ⟨_,b.trans c.symm⟩
  refine ⟨j,Fin.lastCases (motive := fun _ => Fin G.vertices) y v,
    Fin.lastCases (motive := fun _ => Fin G.strokes) d e,
    extend_inj hv outside,extend_inj he unused,?_⟩
  intro i
  change Fin (A.strokes+1) at i
  induction i using Fin.lastCases with
  | last => simpa [ports,grow] using link
  | cast i => simpa [ports,grow] using h i

def row (n : Fin 8) := catalogue[n.val]'(by exact n.isLt)
abbrev Index (n : Fin 8) := Fin (row n).length

private theorem valid (n : Fin 8) (i : Index n) :
    ∃ h : GoodParents (row n)[i.val], (rooted (row n)[i.val] h).vertices = n.val+1 ∧
      Tree (rooted (row n)[i.val] h) :=
  exercise_5_2_drawings.2 ⟨n.val,n.isLt⟩ _ (List.getElem_mem i.isLt)

def entry (n : Fin 8) (i : Index n) := rooted (row n)[i.val] (valid n i).choose

-- Each certificate names a tree in the next row and gives its vertex
-- and edge maps into the drawing obtained by adjoining a single leaf.
private abbrev Certificate := ℕ × List ℕ × List ℕ
private def extensions : List (List (List Certificate)) :=
  [[[(0,[0,1],[0])]],
   [[(0,[1,0,2],[0,1]),
      (0,[0,1,2],[0,1])]],
   [[(0,[2,1,0,3],[1,0,2]),
      (1,[1,0,2,3],[0,1,2]),
      (0,[0,1,2,3],[0,1,2])]],
   [[(0,[3,2,1,0,4],[2,1,0,3]),
      (2,[1,2,0,4,3],[1,0,3,2]),
      (2,[2,1,3,4,0],[1,2,3,0]),
      (0,[0,1,2,3,4],[0,1,2,3])],
     [(1,[0,1,2,3,4],[0,1,2,3]),
      (2,[0,1,2,3,4],[0,1,2,3]),
      (2,[0,2,1,3,4],[1,0,2,3]),
      (2,[0,3,1,2,4],[2,0,1,3])]],
   [[(0,[4,3,2,1,0,5],[3,2,1,0,4]),
      (3,[1,2,0,5,3,4],[1,0,4,2,3]),
      (4,[2,1,3,5,0,4],[1,2,4,0,3]),
      (3,[3,2,4,5,1,0],[2,3,4,1,0]),
      (0,[0,1,2,3,4,5],[0,1,2,3,4])],
     [(1,[0,1,2,3,4,5],[0,1,2,3,4]),
      (2,[0,1,2,3,4,5],[0,1,2,3,4]),
      (2,[0,2,1,3,4,5],[1,0,2,3,4]),
      (2,[0,3,1,2,4,5],[2,0,1,3,4]),
      (2,[0,4,1,2,3,5],[3,0,1,2,4])],
     [(2,[0,1,2,3,5,4],[0,1,2,4,3]),
      (5,[0,1,2,3,4,5],[0,1,2,3,4]),
      (4,[0,1,2,3,4,5],[0,1,2,3,4]),
      (4,[0,1,3,2,4,5],[0,2,1,3,4]),
      (3,[0,1,2,3,4,5],[0,1,2,3,4])]],
   [[(0,[5,4,3,2,1,0,6],[4,3,2,1,0,5]),
      (6,[1,2,0,6,3,4,5],[1,0,5,2,3,4]),
      (7,[2,3,1,6,4,5,0],[2,1,5,3,4,0]),
      (7,[3,2,4,6,1,0,5],[2,3,5,1,0,4]),
      (6,[4,3,5,6,2,1,0],[3,4,5,2,1,0]),
      (0,[0,1,2,3,4,5,6],[0,1,2,3,4,5])],
     [(1,[0,1,2,3,4,5,6],[0,1,2,3,4,5]),
      (2,[0,1,2,3,4,5,6],[0,1,2,3,4,5]),
      (2,[0,2,1,3,4,5,6],[1,0,2,3,4,5]),
      (2,[0,3,1,2,4,5,6],[2,0,1,3,4,5]),
      (2,[0,4,1,2,3,5,6],[3,0,1,2,4,5]),
      (2,[0,5,1,2,3,4,6],[4,0,1,2,3,5])],
     [(2,[0,1,2,3,4,6,5],[0,1,2,3,5,4]),
      (5,[0,1,2,3,4,5,6],[0,1,2,3,4,5]),
      (4,[0,1,2,3,4,5,6],[0,1,2,3,4,5]),
      (4,[0,1,3,2,4,5,6],[0,2,1,3,4,5]),
      (4,[0,1,4,2,3,5,6],[0,3,1,2,4,5]),
      (3,[0,1,2,3,4,5,6],[0,1,2,3,4,5])],
     [(3,[0,1,2,3,6,4,5],[0,1,2,5,3,4]),
      (10,[1,0,4,6,2,3,5],[0,3,5,1,2,4]),
      (7,[0,1,2,3,4,5,6],[0,1,2,3,4,5]),
      (7,[0,1,3,2,4,5,6],[0,2,1,3,4,5]),
      (9,[0,1,2,3,4,5,6],[0,1,2,3,4,5]),
      (6,[0,1,2,3,4,5,6],[0,1,2,3,4,5])],
     [(4,[0,1,2,3,6,4,5],[0,1,2,5,3,4]),
      (10,[0,1,2,3,4,6,5],[0,1,2,3,5,4]),
      (10,[0,2,1,3,5,6,4],[1,0,2,4,5,3]),
      (8,[0,1,2,3,4,5,6],[0,1,2,3,4,5]),
      (7,[0,1,2,3,4,6,5],[0,1,2,3,5,4]),
      (7,[0,2,1,3,5,6,4],[1,0,2,4,5,3])],
     [(5,[0,1,2,3,6,4,5],[0,1,2,5,3,4]),
      (5,[1,0,4,5,6,2,3],[0,3,4,5,1,2]),
      (10,[0,1,2,3,4,5,6],[0,1,2,3,4,5]),
      (10,[0,1,3,2,4,5,6],[0,2,1,3,4,5]),
      (10,[1,0,4,5,2,3,6],[0,3,4,1,2,5]),
      (10,[1,0,5,4,2,3,6],[0,4,3,1,2,5])]],
   [[(0,[6,5,4,3,2,1,0,7],[5,4,3,2,1,0,6]),
      (13,[1,2,0,7,3,4,5,6],[1,0,6,2,3,4,5]),
      (14,[2,3,1,7,4,5,6,0],[2,1,6,3,4,5,0]),
      (15,[3,2,4,7,1,0,5,6],[2,3,6,1,0,4,5]),
      (14,[4,3,5,7,2,1,0,6],[3,4,6,2,1,0,5]),
      (13,[5,4,6,7,3,2,1,0],[4,5,6,3,2,1,0]),
      (0,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6])],
     [(1,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (2,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (2,[0,2,1,3,4,5,6,7],[1,0,2,3,4,5,6]),
      (2,[0,3,1,2,4,5,6,7],[2,0,1,3,4,5,6]),
      (2,[0,4,1,2,3,5,6,7],[3,0,1,2,4,5,6]),
      (2,[0,5,1,2,3,4,6,7],[4,0,1,2,3,5,6]),
      (2,[0,6,1,2,3,4,5,7],[5,0,1,2,3,4,6])],
     [(2,[0,1,2,3,4,5,7,6],[0,1,2,3,4,6,5]),
      (5,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (4,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (4,[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6]),
      (4,[0,1,4,2,3,5,6,7],[0,3,1,2,4,5,6]),
      (4,[0,1,5,2,3,4,6,7],[0,4,1,2,3,5,6]),
      (3,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6])],
     [(3,[0,1,2,3,4,7,5,6],[0,1,2,3,6,4,5]),
      (10,[0,1,2,3,4,5,7,6],[0,1,2,3,4,6,5]),
      (7,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (7,[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6]),
      (7,[0,1,4,2,3,5,6,7],[0,3,1,2,4,5,6]),
      (9,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (6,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6])],
     [(4,[0,1,2,3,4,7,5,6],[0,1,2,3,6,4,5]),
      (11,[0,1,2,3,4,5,7,6],[0,1,2,3,4,6,5]),
      (11,[0,2,1,3,4,6,7,5],[1,0,2,3,5,6,4]),
      (8,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (8,[0,1,2,4,3,5,6,7],[0,1,3,2,4,5,6]),
      (7,[0,1,2,3,4,5,7,6],[0,1,2,3,4,6,5]),
      (7,[0,2,1,3,4,6,7,5],[1,0,2,3,5,6,4])],
     [(5,[0,1,2,3,4,7,5,6],[0,1,2,3,6,4,5]),
      (12,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (11,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (11,[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6]),
      (11,[0,1,4,2,3,5,6,7],[0,3,1,2,4,5,6]),
      (10,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (10,[0,1,2,3,4,6,5,7],[0,1,2,3,5,4,6])],
     [(6,[0,1,2,3,7,4,5,6],[0,1,2,6,3,4,5]),
      (19,[1,0,4,7,2,3,5,6],[0,3,6,1,2,4,5]),
      (14,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (14,[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6]),
      (18,[4,1,5,7,0,2,3,6],[3,4,6,0,1,2,5]),
      (17,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (13,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6])],
     [(7,[0,1,2,3,7,4,5,6],[0,1,2,6,3,4,5]),
      (21,[0,1,2,3,4,7,6,5],[0,1,2,3,6,5,4]),
      (19,[0,2,1,3,6,7,4,5],[1,0,2,5,6,3,4]),
      (16,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (18,[0,1,2,3,4,5,7,6],[0,1,2,3,4,6,5]),
      (14,[0,1,2,3,4,5,7,6],[0,1,2,3,4,6,5]),
      (15,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6])],
     [(8,[0,1,2,3,7,4,5,6],[0,1,2,6,3,4,5]),
      (20,[0,1,2,3,4,7,5,6],[0,1,2,3,6,4,5]),
      (20,[0,2,1,3,5,7,4,6],[1,0,2,4,6,3,5]),
      (20,[0,3,1,2,6,7,4,5],[2,0,1,5,6,3,4]),
      (16,[0,1,2,3,4,7,5,6],[0,1,2,3,6,4,5]),
      (16,[0,2,1,3,5,7,4,6],[1,0,2,4,6,3,5]),
      (16,[0,3,1,2,6,7,4,5],[2,0,1,5,6,3,4])],
     [(9,[0,1,2,3,7,4,5,6],[0,1,2,6,3,4,5]),
      (22,[1,0,4,7,2,3,5,6],[0,3,6,1,2,4,5]),
      (18,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (18,[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6]),
      (9,[4,1,5,6,7,0,2,3],[3,4,5,6,0,1,2]),
      (18,[4,1,5,6,0,2,3,7],[3,4,5,0,1,2,6]),
      (18,[4,1,6,5,0,2,3,7],[3,5,4,0,1,2,6])],
     [(11,[0,1,2,3,7,4,5,6],[0,1,2,6,3,4,5]),
      (10,[1,0,4,5,7,2,3,6],[0,3,4,6,1,2,5]),
      (22,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (20,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (21,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6]),
      (21,[0,1,2,3,5,4,6,7],[0,1,2,4,3,5,6]),
      (19,[0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6])]]]

private def witness (n : Fin 7) (i : Index n.castSucc)
    (j : Fin (entry n.castSucc i).vertices) : Certificate :=
  ((extensions.getD n.val []).getD i.val []).getD j.val (0,[],[])

private lemma populated : ∀ n : Fin 8, 0 < (row n).length := by decide

private def nextIndex (n : Fin 7) (i : Index n.castSucc)
    (j : Fin (entry n.castSucc i).vertices) : Index n.succ :=
  ⟨(witness n i j).1 % (row n.succ).length,Nat.mod_lt _ (populated _)⟩

private def decode {m : ℕ} (labels : List ℕ) (k : ℕ) (i : Fin m) : Fin (k+1) :=
  ⟨labels.getD i.val 0 % (k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

private instance (G : Drawing) (e : Fin G.strokes) (x y : Fin G.vertices) :
    Decidable (EndsAt G e x y) := by
  unfold EndsAt
  infer_instance

set_option maxHeartbeats 3000000 in
private lemma checked : ∀ (n : Fin 7) (i : Index n.castSucc)
    (j : Fin (entry n.castSucc i).vertices),
    let a := entry n.castSucc i
    let b := entry n.succ (nextIndex n i j)
    let c := witness n i j
    let v := decode (m := b.vertices) c.2.1 a.vertices
    let e := decode (m := b.strokes) c.2.2 a.strokes
    (∀ x y, v x = v y → x = y) ∧ (∀ x y, e x = e y → x = y) ∧
      ∀ k, EndsAt (grow a j) (e k) (v (ports b k false)) (v (ports b k true)) := by
  dsimp only
  decide +kernel

private lemma cover (connected : Graph G) (n : Fin 8) (enough : n.val+1 ≤ G.vertices) :
    ∃ i : Index n, Fits (entry n i) G := by
  induction n using Fin.induction with
  | zero =>
    refine ⟨⟨0,by decide⟩,fun _ => ⟨0,connected.1⟩,Fin.elim0,?_,?_,?_⟩
    · intro x y _
      exact Subsingleton.elim (α := Fin 1) x y
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨i,placed⟩ := ih (Nat.le_of_succ_le enough)
    have size : (entry n.castSucc i).vertices = n.val + 1 := (valid _ i).choose_spec.1
    obtain ⟨j,larger⟩ := extend connected placed (by rw [size]; omega) (by rw [size]; exact enough)
    obtain ⟨hv,he,matchEnds⟩ := checked n i j
    let a := entry n.castSucc i
    let c := witness n i j
    refine ⟨nextIndex n i j,compose ?_ larger⟩
    exact ⟨decode c.2.1 a.vertices,decode c.2.2 a.strokes,
      fun {x y} => hv x y,fun {x y} => he x y,matchEnds⟩

private lemma bijective {m n : ℕ} {f : Fin m → Fin n} (h : Injective f) (size : m = n) :
    Bijective f := by
  subst n
  exact Finite.injective_iff_bijective.mp h

private lemma full (placed : Fits A G) (a : Tree A) (g : Tree G)
    (size : A.vertices = G.vertices) : Isomorphic A G := by
  obtain ⟨v,e,hv,he,h⟩ := placed
  have same : A.strokes = G.strokes := by
    have left := theorem_5_5 A a
    have right := theorem_5_5 G g
    unfold GraphEuler definition_5_4 at left right
    omega
  exact ⟨Equiv.ofBijective v (bijective hv size),Equiv.ofBijective e (bijective he same),h⟩

-- A walk of length four is a pair of two-step walks with a common
-- starting vertex. Count them without enumerating vertex permutations.
private def step (A : Drawing) (w : Fin A.vertices → ℕ) (x : Fin A.vertices) :=
  ∑ i : Fin A.strokes,
    ((if x = ports A i false then w (ports A i true) else 0) +
     (if x = ports A i true then w (ports A i false) else 0))

private def walks (A : Drawing) :=
  ∑ x : Fin A.vertices, (step A (step A (fun _ => 1)) x)^2

private lemma counts (iso : Isomorphic A B) : walks A = walks B := by
  obtain ⟨v,e,h⟩ := iso
  have transport (w : Fin A.vertices → ℕ) (u : Fin B.vertices → ℕ)
      (same : ∀ x, w x = u (v x)) (x) : step A w x = step B u (v x) := by
    unfold step
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rcases h i with ⟨a,b⟩ | ⟨a,b⟩
    · simp only [← a,← b,v.injective.eq_iff,same]
    · simp only [← a,← b,v.injective.eq_iff,same,add_comm]
  have oneStep := transport (fun _ => 1) (fun _ => 1) (fun _ => rfl)
  unfold walks
  exact Fintype.sum_equiv v _ _ fun x => congrArg (fun k : ℕ => k^2)
    (transport _ _ oneStep x)

-- Verify the walk count once per entry, separately from the pairwise
-- comparison; the numbers are only certificates, not assumptions.
private def totals : List (List ℕ) :=
  [[0],[2],[12],[26,36],[42,80,54],[58,150,102,72,74,86],
   [74,252,176,122,126,138,88,92,96,104,108],
   [90,392,282,198,204,216,138,146,152,156,162,164,194,104,108,110,114,118,124,126,132,130,144]]

private def countAt (n : Fin 8) (i : Index n) := (totals.getD n.val []).getD i.val 0

set_option maxHeartbeats 3000000 in
private lemma counted : ∀ (n : Fin 8) (i : Index n), walks (entry n i) = countAt n i := by
  decide +kernel

private lemma distinct : ∀ (n : Fin 8) (i j : Index n),
    countAt n i = countAt n j → i = j := by
  decide +kernel

end TreeCatalogue

open TreeCatalogue

-- Exercise 5.2, p. 92: isomorphism remembers the vertices of the drawing,
-- but neither their numbering nor the direction in which edges are drawn.
-- Isomorphism of graphs replaces homeomorphism because of Errata Kinsey-017.
theorem exercise_5_2 :
    catalogue.map List.length = [1,1,1,2,3,6,11,23] ∧
    (∀ n i, (entry n i).vertices = n.val+1 ∧ Tree (entry n i)) ∧
    ∀ (n : Fin 8) (G : Drawing), Tree G → G.vertices = n.val+1 →
      ∃! i : Index n, Isomorphic (entry n i) G := by
  refine ⟨exercise_5_2_drawings.1,fun n i => (valid n i).choose_spec,?_⟩
  intro n G tree size
  obtain ⟨i,placed⟩ := cover tree.1 n size.ge
  have hi := (valid n i).choose_spec
  have iso := full placed hi.2 tree (hi.1.trans size.symm)
  refine ⟨i,iso,fun j other => distinct n j i ?_⟩
  rw [← counted,← counted,counts other,counts iso]
abbrev ClassifyTreesThroughEightVertices := exercise_5_2

end Kinsey.TopologyOfSurfaces.Chapter05
