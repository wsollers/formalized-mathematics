from pathlib import Path
from itertools import permutations, product
root=Path('Kaplansky/SetTheoryAndMetricSpaces')
middle=[set(),{(0,1)},{(0,1),(0,2)},{(0,2),(1,2)},{(0,1),(0,2),(1,2)}]
def le(k,a,b):return a==b or a==0 or b==4 or (1<=a<=3 and 1<=b<=3 and (a-1,b-1) in middle[k])
def join(k,a,b):return next(c for c in range(5) if le(k,a,c) and le(k,b,c) and all(not(le(k,a,d) and le(k,b,d)) or le(k,c,d) for d in range(5)))
def meet(k,a,b):return next(c for c in range(5) if le(k,c,a) and le(k,c,b) and all(not(le(k,d,a) and le(k,d,b)) or le(k,d,c) for d in range(5)))
s='''import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.FiveLattices

/-! Generated operation tables for Exercise 8; all laws are kernel-checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u

'''
for name,op in [('fiveJoin',join),('fiveMeet',meet)]:
 s+=f'def {name} (k a b : Fin 5) : Fin 5 :=\n  match k.val, a.val, b.val with\n'
 for k,a,b in product(range(5),repeat=3):s+=f'  | {k}, {a}, {b} => {op(k,a,b)}\n'
 s+='  | _, _, _ => 0\n\n'
s+='''theorem fiveOperationLaws : ∀ k : Fin 5,
    (∀ a b, (fiveCanonicalOrder k).le a (fiveJoin k a b)) ∧
    (∀ a b, (fiveCanonicalOrder k).le b (fiveJoin k a b)) ∧
    (∀ a b c, (fiveCanonicalOrder k).le a c → (fiveCanonicalOrder k).le b c →
      (fiveCanonicalOrder k).le (fiveJoin k a b) c) ∧
    (∀ a b, (fiveCanonicalOrder k).le (fiveMeet k a b) a) ∧
    (∀ a b, (fiveCanonicalOrder k).le (fiveMeet k a b) b) ∧
    (∀ a b c, (fiveCanonicalOrder k).le c a → (fiveCanonicalOrder k).le c b →
      (fiveCanonicalOrder k).le c (fiveMeet k a b)) := by
  unfold fiveCanonicalOrder
  decide

def fiveCanonicalOperations (k : Fin 5) : LatticeOperations (fiveCanonicalOrder k) where
  join := fiveJoin k
  meet := fiveMeet k
  le_join_left := (fiveOperationLaws k).1
  le_join_right := (fiveOperationLaws k).2.1
  join_le := (fiveOperationLaws k).2.2.1
  meet_le_left := (fiveOperationLaws k).2.2.2.1
  meet_le_right := (fiveOperationLaws k).2.2.2.2.1
  le_meet := (fiveOperationLaws k).2.2.2.2.2

theorem fiveDistributivity : ∀ k : Fin 5,
    distributiveLattice (fiveCanonicalOperations k) ↔ k ≠ 0 ∧ k ≠ 1 := by
  unfold distributiveLattice
  dsimp only [fiveCanonicalOperations]
  decide

'''
marker='-- Hand-written source theorem follows the generated tables.'
target=root/'Section1_3/FiveLatticeTables.lean'
if target.exists() and marker in target.read_text(encoding='utf-8'):
 s+=marker+target.read_text(encoding='utf-8').split(marker,1)[1]
else:s+='end Kaplansky.SetTheoryAndMetricSpaces.Section1_3\n'
target.write_text(s,encoding='utf-8')
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="1250" height="340" viewBox="0 0 1250 340">','<rect width="1250" height="340" fill="white"/>','<g font-family="sans-serif" fill="#172b4d">','<text x="20" y="30" font-size="22">Five-element lattices — Section 1.3, Exercise 8</text>','<text x="20" y="55" font-size="15">All five are lattices. Exactly #0 (M3) and #1 (N5) fail distributivity. Indices match fiveCanonicalOrder.</text>']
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
(root/'Section1_3/FiveLattices.svg').write_text('\n'.join(svg)+'\n',encoding='utf-8')
