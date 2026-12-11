from pathlib import Path
from itertools import permutations, product
root=Path('Kaplansky/SetTheoryAndMetricSpaces')
middle=[set(),{(0,1)},{(0,1),(0,2)},{(0,2),(1,2)},{(0,1),(0,2),(1,2)}]
def le(k,a,b):return a==b or a==0 or b==4 or (1<=a<=3 and 1<=b<=3 and (a-1,b-1) in middle[k])
def join(k,a,b):return next(c for c in range(5) if le(k,a,c) and le(k,b,c) and all(not(le(k,a,d) and le(k,b,d)) or le(k,c,d) for d in range(5)))
def meet(k,a,b):return next(c for c in range(5) if le(k,c,a) and le(k,c,b) and all(not(le(k,d,a) and le(k,d,b)) or le(k,d,c) for d in range(5)))
pairs=[(i,j) for i in range(1,4) for j in range(1,4) if i!=j]
def tup(t):return '('+', '.join('true' if (i-1,j-1) in t else 'false' for i,j in pairs)+')'
def rel(t,i,j):return i==j or (i,j) in t
def valid(t):return all(not(rel(t,i,j) and rel(t,j,i)) for i in range(3) for j in range(3) if i!=j) and all(not(rel(t,i,j) and rel(t,j,k)) or rel(t,i,k) for i,j,k in product(range(3),repeat=3))
s="""import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.Orders
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases

/-! Exercise 8: five lattices on five points, two nondistributive.
The operation tables and classification certificates are kernel checked. -/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem exercise_8 :
    ∃ Q : Fin 5 → Lattice (Fin 5),
      (∀ L : Lattice (Fin 5), ∃ k,
        Nonempty (@OrderIso (Fin 5) (Fin 5) L.toLE (Q k).toLE)) ∧
      (∀ i j, Nonempty (@OrderIso (Fin 5) (Fin 5) (Q i).toLE (Q j).toLE) → i = j) ∧
      (∀ k, (∀ a b c, (Q k).inf a ((Q k).sup b c) =
        (Q k).sup ((Q k).inf a b) ((Q k).inf a c)) ↔ k ≠ 0 ∧ k ≠ 1) := by
  let T := Bool × Bool × Bool × Bool × Bool × Bool
  let rel (t : T) (i j : Fin 5) : Prop := (match i.val, j.val with
    | 0, _ | _, 4 | 1, 1 | 2, 2 | 3, 3 => true
"""
for k,(i,j) in enumerate(pairs):
 proj='t'+'.2'*k+('.1' if k<5 else '')
 s+=f'    | {i}, {j} => {proj}\n'
s+="""    | _, _ => false) = true
  letI (t : T) (i j : Fin 5) : Decidable (rel t i j) :=
    inferInstanceAs (Decidable (_ = true))
  let valid (t : T) : Prop := (∀ i, rel t i i) ∧
    (∀ i j, rel t i j → rel t j i → i = j) ∧
    (∀ i j k, rel t i j → rel t j k → rel t i k)
  letI (t : T) : Decidable (valid t) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  let table (k : Fin 5) : T := match k.val with
"""
for k,t in enumerate(middle):s+=f'    | {k if k<4 else "_"} => {tup(t)}\n'
s+="""  let perm (a b c d e : Fin 5) (i : Fin 5) : Fin 5 := match i.val with
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | _ => e
  have hv : ∀ k, valid (table k) := by decide
"""
for name,op in [('sup',join),('inf',meet)]:
 s+=f'  let {name} (k a b : Fin 5) : Fin 5 := match k.val, a.val, b.val with\n'
 for k,a,b in product(range(5),repeat=3):s+=f'    | {k}, {a}, {b} => {op(k,a,b)}\n'
 s+='    | _, _, _ => 0\n'
s+="""  have laws : ∀ k,
      (∀ a b, rel (table k) a (sup k a b)) ∧
      (∀ a b, rel (table k) b (sup k a b)) ∧
      (∀ a b c, rel (table k) a c → rel (table k) b c → rel (table k) (sup k a b) c) ∧
      (∀ a b, rel (table k) (inf k a b) a) ∧
      (∀ a b, rel (table k) (inf k a b) b) ∧
      (∀ a b c, rel (table k) c a → rel (table k) c b → rel (table k) c (inf k a b)) := by decide
  let Q (k : Fin 5) : Lattice (Fin 5) := {
    le := rel (table k)
    lt := fun a b => rel (table k) a b ∧ ¬ rel (table k) b a
    lt_iff_le_not_ge := fun _ _ => Iff.rfl
    le_refl := (hv k).1
    le_antisymm := (hv k).2.1
    le_trans := (hv k).2.2
    sup := sup k
    inf := inf k
    le_sup_left := (laws k).1
    le_sup_right := (laws k).2.1
    sup_le := (laws k).2.2.1
    inf_le_left := (laws k).2.2.2.1
    inf_le_right := (laws k).2.2.2.2.1
    le_inf := fun a b c => (laws k).2.2.2.2.2 b c a }
  let witness (t : T) : Fin 5 × Fin 5 × Fin 5 × Fin 5 := match t with
"""
for mask in range(64):
 t={(i-1,j-1) for k,(i,j) in enumerate(pairs) if mask&(1<<k)}
 if valid(t):
  k,pm=next((k,pm) for k,tt in enumerate(middle) for pm in permutations(range(3)) if all(rel(t,pm[i],pm[j])==rel(tt,i,j) for i,j in product(range(3),repeat=2)))
  s+=f'    | {tup(t)} => ({k}, {pm[0]+1}, {pm[1]+1}, {pm[2]+1})\n'
s+="""    | _ => (0, 1, 2, 3)
  have certificate : ∀ t : T, let w := witness t; let f := perm 0 w.2.1 w.2.2.1 w.2.2.2 4
      valid t → Function.Bijective f ∧ (∀ a b, rel t (f a) (f b) ↔ rel (table w.1) a b) := by decide
  have distinct : ∀ i j a b c d e,
      Function.Injective (perm a b c d e) →
      (∀ x y, rel (table j) (perm a b c d e x) (perm a b c d e y) ↔ rel (table i) x y) → i = j := by decide
  have enumerate : ∀ b t : Fin 5, b ≠ t → ∃ x y z,
      Function.Bijective (perm b x y z t) := by decide
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro L
    classical
    obtain ⟨⟨t, htBound⟩, b, hbBound⟩ :=
      @nonemptyFiniteSubsetHasBounds (Fin 5) L Set.univ Set.finite_univ ⟨0, Set.mem_univ _⟩
    have hne : b ≠ t := by
      intro h
      have heq (a : Fin 5) : a = b :=
        L.le_antisymm a b (h.symm ▸ htBound.1 (Set.mem_univ a)) (hbBound.1 (Set.mem_univ a))
      exact (by decide : (0 : Fin 5) ≠ 1) ((heq 0).trans (heq 1).symm)
    obtain ⟨x, y, z, he⟩ := enumerate b t hne
    let e : Equiv.Perm (Fin 5) := Equiv.ofBijective (perm b x y z t) he
    have hb (i) : L.le (e 0) (e i) := hbBound.1 (Set.mem_univ _)
    have ht (i) : L.le (e i) (e 4) := htBound.1 (Set.mem_univ _)
    have hlo (i) : L.le (e i) (e 0) → i = 0 := fun h => e.injective (L.le_antisymm _ _ h (hb i))
    have hup (i) : L.le (e 4) (e i) → i = 4 := fun h => e.injective (L.le_antisymm _ _ (ht i) h)
"""
s+='    let t : T := ('+', '.join(f'decide (L.le (e {i}) (e {j}))' for i,j in pairs)+')\n'
s+="""    have hrel : ∀ a b, rel t a b ↔ L.le (e a) (e b) := by
      intro a b
      fin_cases a <;> fin_cases b
      · exact iff_of_true rfl (hb 0)
      · exact iff_of_true rfl (hb 1)
      · exact iff_of_true rfl (hb 2)
      · exact iff_of_true rfl (hb 3)
      · exact iff_of_true rfl (hb 4)
      · exact iff_of_false Bool.false_ne_true (fun h => (by decide : (1 : Fin 5) ≠ 0) (hlo 1 h))
      · exact iff_of_true rfl (L.le_refl (e 1))
      · exact decide_eq_true_iff
      · exact decide_eq_true_iff
      · exact iff_of_true rfl (ht 1)
      · exact iff_of_false Bool.false_ne_true (fun h => (by decide : (2 : Fin 5) ≠ 0) (hlo 2 h))
      · exact decide_eq_true_iff
      · exact iff_of_true rfl (L.le_refl (e 2))
      · exact decide_eq_true_iff
      · exact iff_of_true rfl (ht 2)
      · exact iff_of_false Bool.false_ne_true (fun h => (by decide : (3 : Fin 5) ≠ 0) (hlo 3 h))
      · exact decide_eq_true_iff
      · exact decide_eq_true_iff
      · exact iff_of_true rfl (L.le_refl (e 3))
      · exact iff_of_true rfl (ht 3)
      · exact iff_of_false Bool.false_ne_true (fun h => (by decide : (4 : Fin 5) ≠ 0) (hlo 4 h))
      · exact iff_of_false Bool.false_ne_true (fun h => (by decide : (1 : Fin 5) ≠ 4) (hup 1 h))
      · exact iff_of_false Bool.false_ne_true (fun h => (by decide : (2 : Fin 5) ≠ 4) (hup 2 h))
      · exact iff_of_false Bool.false_ne_true (fun h => (by decide : (3 : Fin 5) ≠ 4) (hup 3 h))
      · exact iff_of_true rfl (ht 4)
    have hvalid : valid t := ⟨fun a => (hrel a a).mpr (L.le_refl _),
      fun a b hab hba => e.injective (L.le_antisymm _ _ ((hrel a b).mp hab) ((hrel b a).mp hba)),
      fun a b c hab hbc => (hrel a c).mpr (L.le_trans _ _ _ ((hrel a b).mp hab) ((hrel b c).mp hbc))⟩
    let w := witness t
    let f := perm 0 w.2.1 w.2.2.1 w.2.2.2 4
    have hc := certificate t hvalid
    let g : @OrderIso (Fin 5) (Fin 5) (Q w.1).toLE L.toLE := {
      toEquiv := (Equiv.ofBijective f hc.1).trans e
      map_rel_iff' := fun {a b} => (hrel (f a) (f b)).symm.trans (hc.2 a b) }
    exact ⟨w.1, ⟨@OrderIso.symm (Fin 5) (Fin 5) (Q w.1).toLE L.toLE g⟩⟩
  · intro i j ⟨e⟩
    have he : perm (e 0) (e 1) (e 2) (e 3) (e 4) = e := by
      funext a
      fin_cases a <;> rfl
    apply distinct i j (e 0) (e 1) (e 2) (e 3) (e 4)
    · rw [he]; exact e.toEquiv.injective
    · rw [he]; exact fun _ _ => e.map_rel_iff
  · change ∀ k, (∀ a b c, inf k a (sup k b c) = sup k (inf k a b) (inf k a c)) ↔ k ≠ 0 ∧ k ≠ 1
    decide
abbrev FiveElementLatticeClassification := @exercise_8

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
"""
(root/'Section1_3/FiveLattices.lean').write_text(s,encoding='utf-8')
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="1250" height="340" viewBox="0 0 1250 340">','<rect width="1250" height="340" fill="white"/>','<g font-family="sans-serif" fill="#172b4d">','<text x="20" y="30" font-size="22">Five-element lattices — Section 1.3, Exercise 8</text>','<text x="20" y="55" font-size="15">All five are lattices. Exactly #0 (M3) and #1 (N5) fail distributivity. Indices match the representatives in exercise_8.</text>']
names=['M3 — nondistributive','N5 — nondistributive','Distributive','Distributive','Chain — distributive']
for k in range(5):
 edges=[(a,b) for a in range(5) for b in range(5) if a!=b and le(k,a,b) and not any(c not in (a,b) and le(k,a,c) and le(k,c,b) for c in range(5))]
 ranks=[0]*5
 for _ in range(5):ranks=[max([ranks[j]+1 for j in range(5) if j!=i and le(k,j,i)]+[0]) for i in range(5)]
 ox=k*250
 pos={}
 for level in range(max(ranks)+1):
  nodes=[i for i in range(5) if ranks[i]==level]
  for j,i in enumerate(nodes):pos[i]=(ox+125+(j-(len(nodes)-1)/2)*60,290-level*40)
 # Place N5's isolated middle element beside the longer chain.
 if k==1:pos={0:(ox+125,290),1:(ox+85,250),2:(ox+85,210),3:(ox+165,230),4:(ox+125,170)}
 svg.append(f'<rect x="{ox+8}" y="80" width="234" height="245" rx="10" fill="'+('#fff0e5' if k<2 else '#e6f3ed')+'"/>')
 svg.append(f'<text x="{ox+20}" y="108" font-size="15">#{k} {names[k]}</text>')
 for a,b in edges:
  x1,y1=pos[a];x2,y2=pos[b];svg.append(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="#315a80" stroke-width="2"/>')
 for i,(x,y) in pos.items():
  svg.append(f'<circle cx="{x}" cy="{y}" r="6" fill="white" stroke="#172b4d" stroke-width="2"/>')
  svg.append(f'<text x="{x+10}" y="{y+5}" font-size="13">{i}</text>')
svg.append('</g></svg>')
(root/'figures/FiveLattices.svg').write_text('\n'.join(svg)+'\n',encoding='utf-8')
