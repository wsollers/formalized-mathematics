import Kinsey.TopologyOfSurfaces.Chapter04.Ordering
import Kinsey.TopologyOfSurfaces.Chapter05.Triangulations
import Mathlib.Data.ZMod.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter05.TwistBound
open Chapter04 Finset Function
noncomputable section

abbrev Bit := ZMod 2
variable {I V X : Type*} [DecidableEq V] [TopologicalSpace X]

-- The signs at the corners change by a constant on each overlap, but
-- changing signs one triangle at a time cannot make them global.
def Twisted (L : I → Finset V) :=
  ∃ s : I → V → Bit,
    (∀ i j, ∃ d, ∀ v ∈ L i, v ∈ L j → s i v = s j v + d) ∧
    ¬ ∃ x : V → Bit, ∀ i, ∃ d, ∀ v ∈ L i, s i v = x v + d

-- Several twists, no nontrivial combination of which can be made global.
def TwistedBy {K : Type*} [Fintype K] (L : I → Finset V) (s : K → I → V → Bit) :=
  (∀ k i j, ∃ d, ∀ v ∈ L i, v ∈ L j → s k i v = s k j v + d) ∧
  ∀ c : K → Bit, (∃ x : V → Bit, ∀ i, ∃ d, ∀ v ∈ L i, ∑ k, c k * s k i v = x v + d) → c = 0

lemma twice : ∀ a : Bit, a + a = 0 := by decide

private def edges (x : V → Bit) (e : Finset V) := ∑ v ∈ e, x v
private def defect (L : I → Finset V) (r : Finset V → Bit) (i : I) :=
  ∑ e ∈ (L i).powersetCard 2, r e

private lemma defect_add (L : I → Finset V) (r t : Finset V → Bit) (i : I) :
    defect L (r + t) i = defect L r i + defect L t i := by
  simp [defect,sum_add_distrib]

private lemma edge_pair (x : V → Bit) {a b : V} (h : a ≠ b) :
    edges x {a,b} = x a + x b := by simp [edges,h]

private lemma defect_edges {L : I → Finset V} (three : ∀ i, (L i).card = 3)
    (x : V → Bit) (i : I) : defect L (edges x) i = 0 := by
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp (three i)
  have diff₁ : ({a,b} : Finset V) ≠ {a,c} := fun h => by
    have : b ∈ ({a,c} : Finset V) := h ▸ (show b ∈ ({a,b} : Finset V) by simp)
    simp [ab.symm,bc] at this
  have diff₂ : ({a,b} : Finset V) ≠ {b,c} := fun h => by
    have : a ∈ ({b,c} : Finset V) := h ▸ (show a ∈ ({a,b} : Finset V) by simp)
    simp [ab,ac] at this
  have diff₃ : ({a,c} : Finset V) ≠ {b,c} := fun h => by
    have : a ∈ ({b,c} : Finset V) := h ▸ (show a ∈ ({a,c} : Finset V) by simp)
    simp [ab,ac] at this
  have pairs : (L i).powersetCard 2 = {{a,b},{a,c},{b,c}} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,singleton_subset_iff,mem_powersetCard,eq,ab,ac,bc]
    · have size : ({{a,b},{a,c},{b,c}} : Finset (Finset V)).card = 3 :=
        card_eq_three.mpr ⟨_,_,_,diff₁,diff₂,diff₃,rfl⟩
      rw [card_powersetCard,three,size]
      decide
  have outside : ({a,b} : Finset V) ∉ ({{a,c},{b,c}} : Finset (Finset V)) :=
    by simp [diff₁,diff₂]
  have other : ({a,c} : Finset V) ∉ ({{b,c}} : Finset (Finset V)) := by simp [diff₃]
  unfold defect
  rw [pairs,sum_insert outside,sum_insert other,
    sum_singleton,edge_pair x ab,edge_pair x ac,edge_pair x bc]
  exact (by decide : ∀ a b c : Bit, (a+b) + ((a+c) + (b+c)) = 0) _ _ _

variable [Fintype I] {L : I → Finset V}

private lemma local_constant {i : I} {x y : V → Bit}
    (h : ∀ e ∈ (L i).powersetCard 2, edges x e = edges y e)
    {a : V} (ha : a ∈ L i) (v : V) (hv : v ∈ L i) :
    x v + y v = x a + y a := by
  by_cases ne : v = a
  · rw [ne]
  have sub : ({v,a} : Finset V) ⊆ L i :=
    insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr ha⟩
  have eq := h {v,a} (mem_powersetCard.mpr ⟨sub,by simp [ne]⟩)
  rw [edge_pair x ne,edge_pair y ne] at eq
  exact (by decide : ∀ p q r s : Bit, p+q = r+s → p+r = q+s) _ _ _ _ eq

-- Adjacent triangles give a common side the same sign.
private lemma edgeSign {s : I → V → Bit}
    (compat : ∀ i j, ∃ d, ∀ v ∈ L i, v ∈ L j → s i v = s j v + d) :
    ∃ r : Finset V → Bit, ∀ i, ∀ e ∈ (L i).powersetCard 2, r e = edges (s i) e := by
  classical
  have pick (e : Finset V) : ∃ b : Bit, ∀ i, e ∈ (L i).powersetCard 2 → b = edges (s i) e := by
    by_cases h : ∃ j, e ∈ (L j).powersetCard 2
    · obtain ⟨j,hj⟩ := h
      refine ⟨edges (s j) e,fun i hi => ?_⟩
      obtain ⟨d,hd⟩ := compat j i
      obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hi).2
      have common (v) (hv : v ∈ ({a,b} : Finset V)) :=
        hd v ((mem_powersetCard.mp hj).1 hv) ((mem_powersetCard.mp hi).1 hv)
      rw [edge_pair _ ne,edge_pair _ ne,common a (by simp),common b (by simp)]
      exact (by decide : ∀ u v t : Bit, u+t+(v+t) = u+v) _ _ _
    · exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩
  choose r hr using pick
  exact ⟨r,fun i e he => hr e i he⟩

-- Signs with the same side sums as a global choice are global themselves.
private lemma flatten (three : ∀ i, (L i).card = 3) {s : I → V → Bit} {x : V → Bit}
    (agree : ∀ i, ∀ e ∈ (L i).powersetCard 2, edges (s i) e = edges x e) (i : I) :
    ∃ d, ∀ v ∈ L i, s i v = x v + d := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (L i).card by rw [three]; decide)
  refine ⟨s i a + x a,fun v hv => ?_⟩
  rw [← local_constant (L := L) (i := i) (agree i) ha v hv]
  exact (by decide : ∀ p q : Bit, p = q+(p+q)) _ _

variable (T : Triangulation I V X) [T2Space X]

private lemma spread (hc : PreconnectedSpace X) (hs : TriangulatedSurface T)
    (P : I → Prop) {root : I} (first : P root)
    (step : ∀ i j, P i → adjacent T.labels i j → P j) : ∀ j, P j := by
  intro j
  by_contra hn
  obtain ⟨a,ha,b,hb,adj⟩ := cut_edge T hc hs {i | P i} ⟨root,first⟩ ⟨j,hn⟩
  exact hb (step a b ha adj)

-- Toggling the common side of two triangles changes exactly their
-- two defects. Walk from a fixed root to prescribe all other defects.
private lemma prescribe (hc : PreconnectedSpace X) (hs : TriangulatedSurface T) (root : I)
    (y : I → Bit) : ∃ r, ∀ i, i ≠ root → defect T.labels r i = y i := by
  classical
  let P (j : I) := ∃ r, ∀ i, i ≠ root → defect T.labels r i = if i = j then 1 else 0
  have first : P root := ⟨0,fun i hi => by simp [defect,hi]⟩
  have step (j k) (hj : P j) (adj : adjacent T.labels j k) : P k := by
    obtain ⟨r,hr⟩ := hj
    let e := T.labels j ∩ T.labels k
    have two : e.card = 2 := adj
    have ne : j ≠ k := by
      intro he
      have : (T.labels j ∩ T.labels k).card = 2 := adj
      rw [he,inter_self,T.three] at this
      contradiction
    have sub (i : I) : e ⊆ T.labels i ↔ i = j ∨ i = k := by
      constructor
      · intro hi
        rcases figure_4_41 T hs two hi (show e ⊆ T.labels j from inter_subset_left)
          (show e ⊆ T.labels k from inter_subset_right) with a|b|c
        · exact .inl a
        · exact .inr b
        · exact (ne c).elim
      · rintro (rfl|rfl)
        · exact inter_subset_left
        · exact inter_subset_right
    let toggle (f : Finset V) : Bit := if f = e then 1 else 0
    refine ⟨r + toggle,fun i hi => ?_⟩
    rw [defect_add,hr i hi]
    have value : defect T.labels toggle i = if i = j ∨ i = k then 1 else 0 := by
      simp [defect,toggle,mem_powersetCard,two,sub i]
    rw [value]
    by_cases ij : i = j
    · subst i; simp [ne,twice]
    · simp [ij]
  choose r hr using (show ∀ j, P j from spread T hc hs P first step)
  refine ⟨fun e => ∑ j, y j * r j e,fun i hi => ?_⟩
  unfold defect
  rw [sum_comm]
  simp only [← mul_sum,show ∀ j, ∑ e ∈ (T.labels i).powersetCard 2, r j e =
    if i = j then 1 else 0 from fun j => hr j i hi]
  simp [mul_ite]

private lemma determine (hc : PreconnectedSpace X) (hs : TriangulatedSurface T)
    (root : I) {a : V} (ha : a ∈ T.labels root) {x z : V → Bit} (base : x a = z a)
    (same : ∀ e ∈ sides T.labels, edges x e = edges z e) :
    ∀ v ∈ used T.labels, x v = z v := by
  let P (i : I) := ∀ v ∈ T.labels i, x v = z v
  have face (i) (u : V) (hu : u ∈ T.labels i) (eq : x u = z u) : P i := by
    intro v hv
    have val := local_constant (L := T.labels) (i := i) (x := x) (y := z)
      (fun e he => same e (mem_biUnion.mpr ⟨i,mem_univ _,he⟩)) hu v hv
    rw [eq,twice] at val
    exact (by decide : ∀ p q : Bit, p+q = 0 → p = q) _ _ val
  have all : ∀ i, P i := by
    apply spread T hc hs P (face root a ha base)
    intro i j h adj
    have two : (T.labels i ∩ T.labels j).card = 2 := adj
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (T.labels i ∩ T.labels j).card by rw [two]; decide)
    exact face j u (mem_inter.mp hu).2 (h u (mem_inter.mp hu).1)
  intro v hv
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
  exact all i v hi

-- Vertex signs (up to one constant), the independent twists, and all
-- but one triangle defect can be recovered from the edge signs.
theorem count_many {K : Type*} [Fintype K] (hc : PreconnectedSpace X) (hs : TriangulatedSurface T)
    {s : K → I → V → Bit} (ht : TwistedBy T.labels s) (root : I) :
    (used T.labels).card + Fintype.card I + Fintype.card K ≤ (sides T.labels).card + 2 := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (T.labels root).card by rw [T.three]; decide)
  choose q hq using fun k => edgeSign (ht.1 k)
  choose g hg using prescribe T hc hs root
  let extend (x : ↥(used T.labels) → Bit) (v : V) :=
    if h : v ∈ used T.labels then x ⟨v,h⟩ else 0
  let r (c : K → Bit) (e : Finset V) := ∑ k, c k * q k e
  have rule (c i e) (he : e ∈ (T.labels i).powersetCard 2) :
      r c e = edges (fun v => ∑ k, c k * s k i v) e := by
    unfold r edges
    rw [sum_comm]
    exact sum_congr rfl fun k _ => by rw [hq k i e he,← mul_sum,edges]
  have hr (c i) : defect T.labels (r c) i = 0 :=
    (sum_congr rfl fun e he => rule c i e he).trans (defect_edges T.three _ i)
  have radd (c d e) : r (c+d) e = r c e + r d e := by
    simp [r,add_mul,sum_add_distrib]
  let code (x : ↥(used T.labels) → Bit) (c : K → Bit) (y : I → Bit) :=
    edges (extend x) + r c + g y
  have read (x c y i) (hi : i ≠ root) : defect T.labels (code x c y) i = y i := by
    unfold code
    rw [defect_add,defect_add,defect_edges T.three,hg y i hi,hr,zero_add,zero_add]
  let f : ((↥(used T.labels) → Bit) × (K → Bit) × (I → Bit)) →
      ((↥(sides T.labels) → Bit) × Bit × Bit) :=
    fun (x,c,y) => (fun e => code x c y e.val,extend x a,y root)
  have inj : Injective f := by
    rintro ⟨x,b,y⟩ ⟨z,c,w⟩ eq
    simp only [f,Prod.mk.injEq] at eq
    obtain ⟨he,base,last⟩ := eq
    have same (e) (h : e ∈ sides T.labels) : code x b y e = code z c w e :=
      congrFun he ⟨e,h⟩
    have yw : y = w := by
      funext i
      by_cases hi : i = root
      · subst i; exact last
      rw [← read x b y i hi,← read z c w i hi]
      exact sum_congr rfl (fun e h => same e (mem_biUnion.mpr ⟨i,mem_univ _,h⟩))
    subst w
    have equal (e) (h : e ∈ sides T.labels) :
        edges (extend x) e + r b e = edges (extend z) e + r c e := by
      simpa [code] using same e h
    have zero : b + c = 0 := by
      apply ht.2
      refine ⟨extend x + extend z,flatten T.three fun i e he => ?_⟩
      have add : edges (extend x + extend z) e = edges (extend x) e + edges (extend z) e := by
        simp [edges,sum_add_distrib]
      rw [← rule _ i e he,add,radd]
      exact (by decide : ∀ p q u v : Bit, u + p = v + q → p + q = u + v) _ _ _ _
        (equal e (mem_biUnion.mpr ⟨i,mem_univ _,he⟩))
    have bc : b = c := funext fun k =>
      (by decide : ∀ p q : Bit, p+q = 0 → p = q) _ _ (congrFun zero k)
    subst c
    have xz : x = z := by
      funext v
      have h := determine T hc hs root ha (x := extend x) (z := extend z) base
        (fun e he => add_right_cancel (equal e he)) v.val v.property
      simpa [extend,v.property] using h
    rw [xz]
  have h := Fintype.card_le_of_injective f inj
  have powers : 2 ^ ((used T.labels).card + Fintype.card K + Fintype.card I) ≤
      2 ^ ((sides T.labels).card + 1 + 1) := by
    simpa [Fintype.card_fun,Bit,ZMod.card,pow_add,mul_assoc] using h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp powers
  omega

theorem count (hc : PreconnectedSpace X) (hs : TriangulatedSurface T)
    (ht : Twisted T.labels) (root : I) :
    (used T.labels).card + Fintype.card I ≤ (sides T.labels).card + 1 := by
  obtain ⟨s,compat,free⟩ := ht
  have many : TwistedBy T.labels (fun _ : Fin 1 => s) := by
    refine ⟨fun _ => compat,fun c hc => funext fun k => ?_⟩
    rw [Subsingleton.elim k 0]
    rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) (c 0) with h|h
    · exact h
    · exact (free (by simpa [h] using hc)).elim
  have := count_many T hc hs many root
  simp only [Fintype.card_fin] at this
  omega

end
end Kinsey.TopologyOfSurfaces.Chapter05.TwistBound
