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
s='''import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.AntichainDecomposition

/-! Exercise 7, printed 13 (PDF 27). Sixteen four-element order types.
Generated representative tables are certified by kernel-checked finite proofs.
The companion SVG shows their Hasse diagrams with the same indices.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u

abbrev FourTable := '''+' × '.join(['Bool']*12)+'''

def fourRelation (t : FourTable) (i j : Fin 4) : Prop :=
  (match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => true
'''
s+=''.join(f'  | {i}, {j} => {proj(k)}\n' for k,(i,j) in enumerate(pairs))
s+='''  | _, _ => false) = true

instance fourRelationDecidable (t : FourTable) (i j : Fin 4) :
    Decidable (fourRelation t i j) := inferInstanceAs (Decidable (_ = true))

def fourTableValid (t : FourTable) : Prop :=
  (∀ i, fourRelation t i i) ∧
  (∀ i j, fourRelation t i j → fourRelation t j i → i = j) ∧
  (∀ i j k, fourRelation t i j → fourRelation t j k → fourRelation t i k)

instance fourTableValidDecidable (t : FourTable) : Decidable (fourTableValid t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def fourCanonicalTable (k : Fin 16) : FourTable :=
  match k.val with
'''
s+=''.join(f'  | {k if k<15 else "_"} => {tup(t)}\n' for k,t in enumerate(reps))
s+='''
def fourMap (x y z w : Fin 4) (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => x
  | 1 => y
  | 2 => z
  | _ => w

theorem fourCanonicalValid : ∀ k, fourTableValid (fourCanonicalTable k) := by decide

def fourCanonicalOrder (k : Fin 16) : PartialOrderData (Fin 4) where
  le := fourRelation (fourCanonicalTable k)
  refl := (fourCanonicalValid k).1
  antisymm := (fourCanonicalValid k).2.1 _ _
  trans := (fourCanonicalValid k).2.2 _ _ _

theorem fourTableClassification : ∀ a b c d e f g h i j k l : Bool,
    fourTableValid (a,b,c,d,e,f,g,h,i,j,k,l) →
    ∃ q : Fin 16, ∃ x y z w : Fin 4,
      (∀ i j, fourMap x y z w i = fourMap x y z w j → i = j) ∧
      (∀ j, ∃ i, fourMap x y z w i = j) ∧
      (∀ i j, fourRelation (a,b,c,d,e,f,g,h,i,j,k,l) (fourMap x y z w i) (fourMap x y z w j) ↔
        fourRelation (fourCanonicalTable q) i j) := by decide

theorem fourTableDistinct : ∀ k l : Fin 16, ∀ x y z w : Fin 4,
    (∀ i j, fourMap x y z w i = fourMap x y z w j → i = j) →
    (∀ i j, fourRelation (fourCanonicalTable l) (fourMap x y z w i) (fourMap x y z w j) ↔
      fourRelation (fourCanonicalTable k) i j) → k = l := by decide

'''
# Avoid shadowing the Boolean variables i,j in the relation table.
s=s.replace('(∀ i j, fourRelation (a,b,c,d,e,f,g,h,i,j,k,l) (fourMap x y z w i) (fourMap x y z w j) ↔\n        fourRelation (fourCanonicalTable q) i j)', '(∀ u v, fourRelation (a,b,c,d,e,f,g,h,i,j,k,l) (fourMap x y z w u) (fourMap x y z w v) ↔\n        fourRelation (fourCanonicalTable q) u v)')
# Supply witnesses so the kernel verifies them instead of searching for them.
start=s.index('theorem fourTableClassification')
end=s.index('theorem fourTableDistinct',start)
w='def fourTableWitness (t : FourTable) : Fin 16 × Fin 4 × Fin 4 × Fin 4 × Fin 4 :=\n  match t with\n'
for t in range(4096):
 if valid(t):
  q,p=next((q,p) for q,r in enumerate(reps) for p in perms if reindex(t,p)==r)
  w+=f'  | {tup(t)} => ({q}, {p[0]}, {p[1]}, {p[2]}, {p[3]})\n'
w+='  | _ => (0, 0, 1, 2, 3)\n\n'
w+='''theorem fourTableCertificate : ∀ a b c d e f g h i j k l : Bool,
    let t : FourTable := (a,b,c,d,e,f,g,h,i,j,k,l)
    let w := fourTableWitness t
    let f := fourMap w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
    fourTableValid t →
      (∀ i j, f i = f j → i = j) ∧
      (∀ j, ∃ i, f i = j) ∧
      (∀ i j, fourRelation t (f i) (f j) ↔ fourRelation (fourCanonicalTable w.1) i j) := by decide

theorem fourTableClassification (a b c d e f g h i j k l : Bool)
    (hv : fourTableValid (a,b,c,d,e,f,g,h,i,j,k,l)) :
    ∃ q : Fin 16, ∃ x y z w : Fin 4,
      (∀ i j, fourMap x y z w i = fourMap x y z w j → i = j) ∧
      (∀ j, ∃ i, fourMap x y z w i = j) ∧
      (∀ u v, fourRelation (a,b,c,d,e,f,g,h,i,j,k,l) (fourMap x y z w u) (fourMap x y z w v) ↔
        fourRelation (fourCanonicalTable q) u v) := by
  let w := fourTableWitness (a,b,c,d,e,f,g,h,i,j,k,l)
  exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2,
    fourTableCertificate a b c d e f g h i j k l hv⟩

'''
s=s[:start]+w+s[end:]
s+='end Kaplansky.SetTheoryAndMetricSpaces.Section1_3\n'
target=root/'Section1_3/FourOrders.lean'
marker='-- Hand-written transport proofs follow the generated finite certificates.'
if target.exists() and marker in target.read_text(encoding='utf-8'):
 tail=target.read_text(encoding='utf-8').split(marker,1)[1]
 s=s[:s.rindex('end Kaplansky')]+marker+tail
target.write_text(s,encoding='utf-8')
(root/'tools/four_order_data.json').write_text(json.dumps({'off_diagonal_pairs':pairs,'representative_masks':reps,'lattice_indices':[k for k,t in enumerate(reps) if lattice(t)]},indent=2)+'\n',encoding='utf-8')

# Draw Hasse edges only: lower elements are lower on the page.
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="1040" height="980" viewBox="0 0 1040 980">', '<rect width="1040" height="980" fill="white"/>', '<g font-family="sans-serif" fill="#172b4d">', '<text x="24" y="30" font-size="22">Four-element partial orders — Section 1.3, Exercise 7</text>', '<text x="24" y="53" font-size="14">Indices match fourCanonicalOrder. Exactly #13 (diamond) and #15 (chain) are lattices.</text>']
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
(root/'Section1_3/FourOrders.svg').write_text('\n'.join(svg)+'\n',encoding='utf-8')
