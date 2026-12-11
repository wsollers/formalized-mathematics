from pathlib import Path
from itertools import permutations, product
import json

root = Path('Kaplansky/SetTheoryAndMetricSpaces')
pairs = [(i,j) for i in range(4) for j in range(4) if i != j]
perms = list(permutations(range(4)))
def rel(t,i,j): return i == j or bool(t & (1 << pairs.index((i,j))))
def valid(t):
 return all(not (rel(t,i,j) and rel(t,j,i)) for i,j in pairs) and all(not(rel(t,i,j) and rel(t,j,k)) or rel(t,i,k) for i in range(4) for j in range(4) for k in range(4))
def reindex(t,p): return sum(1<<k for k,(i,j) in enumerate(pairs) if rel(t,p[i],p[j]))
reps=sorted({min(reindex(t,p) for p in perms) for t in range(4096) if valid(t)})
assert len(reps)==16
print(reps)
def lattice(t):
 return all(any(rel(t,a,c) and rel(t,b,c) and all(not(rel(t,a,d) and rel(t,b,d)) or rel(t,c,d) for d in range(4)) for c in range(4)) and any(rel(t,c,a) and rel(t,c,b) and all(not(rel(t,d,a) and rel(t,d,b)) or rel(t,d,c) for d in range(4)) for c in range(4)) for a in range(4) for b in range(4))
print('lattices', [k for k,t in enumerate(reps) if lattice(t)])
def proj(i): return 't'+'.2'*i+('.1' if i<11 else '')
def tup(t): return '('+', '.join('true' if t&(1<<i) else 'false' for i in range(12))+')'
s = """import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.Orders
import Mathlib.Tactic.FinCases

/-! Exercise 7: sixteen four-point orders, exactly two of which are lattices.
The finite tables and witnesses below are checked by Lean's kernel. -/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem exercise_7 :
    ∃ Q : Fin 16 → PartialOrder (Fin 4),
      (∀ P : PartialOrder (Fin 4), ∃ k,
        Nonempty (@OrderIso (Fin 4) (Fin 4) P.toLE (Q k).toLE)) ∧
      (∀ i j, Nonempty (@OrderIso (Fin 4) (Fin 4) (Q i).toLE (Q j).toLE) → i = j) ∧
      (∀ k, ((∀ a b, ∃ u, @IsLUB (Fin 4) (Q k).toLE {a, b} u) ∧
        (∀ a b, ∃ l, @IsGLB (Fin 4) (Q k).toLE {a, b} l)) ↔ k = 13 ∨ k = 15) := by
"""
s += '  let T := ' + ' × '.join(['Bool']*12) + '\n'
s += "  let rel (t : T) (i j : Fin 4) : Prop := (match i.val, j.val with\n"
s += "    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => true\n"
s += ''.join(f'    | {i}, {j} => {proj(k)}\n' for k,(i,j) in enumerate(pairs))
s += """    | _, _ => false) = true
  letI (t : T) (i j : Fin 4) : Decidable (rel t i j) :=
    inferInstanceAs (Decidable (_ = true))
  let valid (t : T) : Prop :=
    (∀ i, rel t i i) ∧ (∀ i j, rel t i j → rel t j i → i = j) ∧
      (∀ i j k, rel t i j → rel t j k → rel t i k)
  letI (t : T) : Decidable (valid t) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  let table (k : Fin 16) : T := match k.val with
"""
s += ''.join(f'    | {k if k<15 else "_"} => {tup(t)}\n' for k,t in enumerate(reps))
s += """  let perm (x y z w : Fin 4) (i : Fin 4) : Fin 4 := match i.val with
    | 0 => x
    | 1 => y
    | 2 => z
    | _ => w
  have hv : ∀ k, valid (table k) := by decide
  let Q (k : Fin 16) : PartialOrder (Fin 4) := {
    le := rel (table k)
    lt := fun a b => rel (table k) a b ∧ ¬ rel (table k) b a
    lt_iff_le_not_ge := fun _ _ => Iff.rfl
    le_refl := (hv k).1
    le_antisymm := (hv k).2.1
    le_trans := (hv k).2.2 }
  let witness (t : T) : Fin 16 × Fin 4 × Fin 4 × Fin 4 × Fin 4 := match t with
"""
for t in range(4096):
 if valid(t):
  q,pm=next((q,pm) for q,r in enumerate(reps) for pm in perms if reindex(t,pm)==r)
  s += f'    | {tup(t)} => ({q}, {pm[0]}, {pm[1]}, {pm[2]}, {pm[3]})\n'
s += """    | _ => (0, 0, 1, 2, 3)
  have certificate : ∀ t : T,
      let w := witness t
      let f := perm w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
      valid t → Function.Bijective f ∧
        (∀ i j, rel t (f i) (f j) ↔ rel (table w.1) i j) := by decide
  have distinct : ∀ i j : Fin 16, ∀ x y z w : Fin 4,
      Function.Injective (perm x y z w) →
      (∀ a b, rel (table j) (perm x y z w a) (perm x y z w b) ↔ rel (table i) a b) →
      i = j := by decide
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro P
    classical
"""
s += '    let t : T := (' + ', '.join(f'decide (P.le {i} {j})' for i,j in pairs) + ')\n'
s += """    have ht : ∀ a b, rel t a b ↔ P.le a b := by
      intro a b
      fin_cases a <;> fin_cases b <;>
        first | exact decide_eq_true_iff | exact iff_of_true rfl (P.le_refl _)
    have hvalid : valid t := ⟨fun a => (ht a a).mpr (P.le_refl a),
      fun a b hab hba => P.le_antisymm a b ((ht a b).mp hab) ((ht b a).mp hba),
      fun a b c hab hbc => (ht a c).mpr (P.le_trans a b c ((ht a b).mp hab) ((ht b c).mp hbc))⟩
    let w := witness t
    let f := perm w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
    have hc := certificate t hvalid
    let e : @OrderIso (Fin 4) (Fin 4) (Q w.1).toLE P.toLE := {
      toEquiv := Equiv.ofBijective f hc.1
      map_rel_iff' := fun {a b} => (ht (f a) (f b)).symm.trans (hc.2 a b) }
    exact ⟨w.1, ⟨@OrderIso.symm (Fin 4) (Fin 4) (Q w.1).toLE P.toLE e⟩⟩
  · intro i j ⟨e⟩
    have he : perm (e 0) (e 1) (e 2) (e 3) = e := by
      funext a
      fin_cases a <;> rfl
    apply distinct i j (e 0) (e 1) (e 2) (e 3)
    · rw [he]; exact e.toEquiv.injective
    · rw [he]; exact fun _ _ => e.map_rel_iff
  · simp only [IsLUB, IsGLB, IsLeast, IsGreatest, upperBounds, lowerBounds, Set.mem_setOf_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    change ∀ k, ((∀ a b, ∃ u, (rel (table k) a u ∧ rel (table k) b u) ∧
      ∀ v, (rel (table k) a v ∧ rel (table k) b v) → rel (table k) u v) ∧
      (∀ a b, ∃ l, (rel (table k) l a ∧ rel (table k) l b) ∧
      ∀ v, (rel (table k) v a ∧ rel (table k) v b) → rel (table k) v l)) ↔ k = 13 ∨ k = 15
    decide
abbrev FourElementPosetClassification := @exercise_7

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
"""
(root/'Section1_3/FourOrders.lean').write_text(s,encoding='utf-8')
(root/'tools/four_order_data.json').write_text(json.dumps({'off_diagonal_pairs':pairs,'representative_masks':reps,'lattice_indices':[k for k,t in enumerate(reps) if lattice(t)]},indent=2)+'\n',encoding='utf-8')

# Draw Hasse edges only: lower elements are lower on the page.
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="1040" height="980" viewBox="0 0 1040 980">', '<rect width="1040" height="980" fill="white"/>', '<g font-family="sans-serif" fill="#172b4d">', '<text x="24" y="30" font-size="22">Four-element partial orders — Section 1.3, Exercise 7</text>', '<text x="24" y="53" font-size="14">Indices match the representatives in exercise_7. Exactly #13 (diamond) and #15 (chain) are lattices.</text>']
for idx,t in enumerate(reps):
 ox=(idx%4)*260; oy=75+(idx//4)*220
 ranks=[0]*4
 for _ in range(4):
  ranks=[max([ranks[j]+1 for j in range(4) if j!=i and rel(t,j,i)]+[0]) for i in range(4)]
 edges=[(a,b) for a,b in pairs if rel(t,a,b) and not any(c!=a and c!=b and rel(t,a,c) and rel(t,c,b) for c in range(4))]
 levels=[[i for i in range(4) if ranks[i]==level] for level in range(max(ranks)+1)]
 def layout(order):
  return {i:(ox+130+(j-(len(nodes)-1)/2)*52,oy+170-level*42) for level,nodes in enumerate(order) for j,i in enumerate(nodes)}
 def score(pos):
  def cross(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
  crossings=sum(cross(pos[a],pos[b],pos[c])*cross(pos[a],pos[b],pos[d])<0 and cross(pos[c],pos[d],pos[a])*cross(pos[c],pos[d],pos[b])<0 for e,(a,b) in enumerate(edges) for c,d in edges[e+1:] if len({a,b,c,d})==4)
  return 100000*crossings+sum((pos[a][0]-pos[b][0])**2 for a,b in edges)
 pos=min((layout(order) for order in product(*(list(permutations(ns)) for ns in levels))), key=score)
 islat=lattice(t)
 color='#dff3e8' if islat else '#f4f6fa'
 svg.append(f'<rect x="{ox+8}" y="{oy}" width="244" height="210" rx="10" fill="{color}"/>')
 svg.append(f'<text x="{ox+22}" y="{oy+24}" font-size="17">#{idx}'+(' — lattice' if islat else '')+'</text>')
 for a,b in pairs:
  if rel(t,a,b) and not any(c!=a and c!=b and rel(t,a,c) and rel(t,c,b) for c in range(4)):
   x1,y1=pos[a];x2,y2=pos[b]
   svg.append(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="#315a80" stroke-width="2"/>')
 for i,(x,y) in pos.items():
  svg.append(f'<circle cx="{x}" cy="{y}" r="6" fill="white" stroke="#172b4d" stroke-width="2"/>')
  svg.append(f'<text x="{x+9}" y="{y+5}" font-size="13">{i}</text>')
svg.append('</g></svg>')
(root/'figures/FourOrders.svg').write_text('\n'.join(svg)+'\n',encoding='utf-8')
