import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Reversal
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Residues

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Set Filter Complex Chapter03 Chapter04
open scoped Real
open scoped Topology

def corner (x y : ℝ) : ℂ := ⟨x,y⟩
def rectangle (a b : ℝ) (f : ℂ → ℂ) :=
  side (corner a (-b)) (corner a b) f + side (corner a b) (corner (-a) b) f +
    side (corner (-a) b) (corner (-a) (-b)) f + side (corner (-a) (-b)) (corner a (-b)) f

def inside (a b : ℝ) (z : ℂ) := |z.re| < a ∧ |z.im| < b
def outside (a b : ℝ) (z : ℂ) := a < |z.re| ∨ b < |z.im|
def rim (a b : ℝ) := {z : ℂ | |z.re| ≤ a ∧ |z.im| ≤ b ∧ (|z.re| = a ∨ |z.im| = b)}

variable {a b : ℝ} {x y z : ℂ}

lemma awayRim (h : inside a b z ∨ outside a b z) : z ∉ rim a b := by
  rintro ⟨u,v,w⟩
  rcases h with h|h
  · exact w.elim h.1.ne h.2.ne
  exact h.elim (not_lt.mpr u) (not_lt.mpr v)

private def straight (h : x ≠ y) : Track univ :=
  ⟨0,1,Edge x y,p060_l03 h,mapsTo_univ _ _⟩

private lemma link (h : x ≠ y) : Linked univ x y [(1,straight h)] := by
  simpa [straight,Edge,definition_3_1_12] using Linked.single (straight h)

private lemma eachRim (u : 0 < a) (v : 0 < b) :
    MapsTo (Edge (corner a (-b)) (corner a b)) (Icc 0 1) (rim a b) ∧
    MapsTo (Edge (corner a b) (corner (-a) b)) (Icc 0 1) (rim a b) ∧
    MapsTo (Edge (corner (-a) b) (corner (-a) (-b))) (Icc 0 1) (rim a b) ∧
    MapsTo (Edge (corner (-a) (-b)) (corner a (-b))) (Icc 0 1) (rim a b) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro t ht <;>
    simp only [Edge,definition_3_1_12,corner,rim,mem_setOf_eq,add_re,add_im,sub_re,
      sub_im,mul_re,mul_im,ofReal_re,ofReal_im,one_re,one_im] <;>
    ring_nf <;> simp [abs_of_pos u,abs_of_pos v] <;>
    rw [abs_le] <;> constructor <;> nlinarith [ht.1,ht.2]

lemma rectangleChain (u : 0 < a) (v : 0 < b) :
    ∃ A : List (ℤ × Track univ), Cycle A ∧ trace A ⊆ rim a b ∧
      ∀ f, Along A f = rectangle a b f := by
  have h₁ : corner a (-b) ≠ corner a b :=
    fun h => (neg_lt_self v).ne (congrArg im h)
  have h₂ : corner a b ≠ corner (-a) b :=
    fun h => (neg_lt_self u).ne (congrArg re h.symm)
  have h₃ : corner (-a) b ≠ corner (-a) (-b) :=
    fun h => (neg_lt_self v).ne (congrArg im h.symm)
  have h₄ : corner (-a) (-b) ≠ corner a (-b) :=
    fun h => (neg_lt_self u).ne (congrArg re h)
  obtain ⟨p,l,r,e⟩ := p059_l45 (((link h₁).append (link h₂)).append
    ((link h₃).append (link h₄)))
  let A : List (ℤ × Track univ) :=
    [(1,straight h₁),(1,straight h₂),(1,straight h₃),(1,straight h₄)]
  have w : p.closed := l.trans r.symm
  refine ⟨A,⟨[(1,p)],e,by simp [w]⟩,?_,fun f => ?_⟩
  · intro z hz
    obtain ⟨q,hq,t,ht,rfl⟩ := mem_iUnion₂.mp hz
    simp only [A,List.mem_cons,List.not_mem_nil,or_false] at hq
    obtain ⟨a,b,c,d⟩ := eachRim u v
    rcases hq with rfl|rfl|rfl|rfl
    · exact a ht
    · exact b ht
    · exact c ht
    · exact d ht
  simp [A,Along,p058_l90,Track.run,straight,rectangle,side,add_assoc]

private lemma edgeLog (h : x ≠ y) (q : ℂ) (v : q ≠ 0)
    (s : ∀ t ∈ Icc (0:ℝ) 1, q*(Edge x y t-z) ∈ slitPlane) :
    side x y (poleAt z) = log (q*(y-z)) - log (q*(x-z)) := by
  have p := p060_l03 h
  have n : z ∉ Edge x y '' Icc 0 1 := by
    rintro ⟨t,ht,rfl⟩
    exact slitPlane_ne_zero (s t ht) (by simp)
  let L := fun t => log (q*(Edge x y t-z)) - log q
  have j : follows (Edge x y) z 0 1 L := by
    refine ⟨((continuousOn_const.mul ((p052_l28 p).sub continuousOn_const)).clog
      (fun t ht => s t ht)).sub continuousOn_const,fun t ht => ?_⟩
    unfold L
    rw [exp_sub,exp_log (slitPlane_ne_zero (s t ht)),exp_log v]
    field_simp
  rw [side,p095_l03 p n j]
  simp [L,Edge,definition_3_1_12]

private lemma edgeCoord (x y : ℂ) (t : ℝ) :
    (Edge x y t).re = (1-t)*x.re+t*y.re ∧ (Edge x y t).im = (1-t)*x.im+t*y.im := by
  simp [Edge,definition_3_1_12]

lemma outerPole (u : 0 < a) (v : 0 < b) (h : outside a b z) :
    rectangle a b (poleAt z) = 0 := by
  have aux : ∃ q : ℂ, q ≠ 0 ∧ ∀ x ∈ rim a b, q*(x-z) ∈ slitPlane := by
    rcases h with l|l
    · rcases lt_abs.mp l with p|p
      · exact ⟨-1,by simp,fun x hx => Or.inl (by
          simp; linarith [(abs_le.mp hx.1).2])⟩
      exact ⟨1,one_ne_zero,fun x hx => Or.inl (by
        simp; linarith [(abs_le.mp hx.1).1])⟩
    refine ⟨1,one_ne_zero,fun x hx => Or.inr ?_⟩
    rw [one_mul,sub_im,sub_ne_zero]
    exact fun w => l.not_ge (w ▸ hx.2.1)
  obtain ⟨q,w,m⟩ := aux
  have i {x y : ℂ} (j : MapsTo (Edge x y) (Icc 0 1) (rim a b)) (d : x ≠ y) :
      side x y (poleAt z) = log (q*(y-z)) - log (q*(x-z)) :=
    edgeLog d q w (fun _ ht => m _ (j ht))
  obtain ⟨d₁,d₂,d₃,d₄⟩ := eachRim u v
  rw [rectangle,i d₁ (fun e => (neg_lt_self v).ne (congrArg im e)),
    i d₂ (fun e => (neg_lt_self u).ne (congrArg re e.symm)),
    i d₃ (fun e => (neg_lt_self v).ne (congrArg im e.symm)),
    i d₄ (fun e => (neg_lt_self u).ne (congrArg re e))]
  ring

lemma innerPole (u : 0 < a) (v : 0 < b) (h : inside a b z) :
    rectangle a b (poleAt z) = τ := by
  obtain ⟨l,r⟩ := abs_lt.mp h.1
  obtain ⟨d,t⟩ := abs_lt.mp h.2
  have i : corner a (-b) ≠ corner a b := fun e => (neg_lt_self v).ne (congrArg im e)
  have j : corner a b ≠ corner (-a) b := fun e => (neg_lt_self u).ne (congrArg re e.symm)
  have k : corner (-a) b ≠ corner (-a) (-b) := fun e => (neg_lt_self v).ne (congrArg im e.symm)
  have m : corner (-a) (-b) ≠ corner a (-b) := fun e => (neg_lt_self u).ne (congrArg re e)
  have P : 0 < (corner (-a) b - z).im := sub_pos.mpr t
  have Q : (corner (-a) (-b) - z).im < 0 := sub_neg.mpr d
  rw [rectangle,edgeLog i 1 one_ne_zero (fun x _ => Or.inl (by
      rw [one_mul,sub_re,(edgeCoord _ _ _).1]; simp [corner]; linarith)),
    edgeLog j 1 one_ne_zero (fun x _ => Or.inr (by
      rw [one_mul,sub_im,(edgeCoord _ _ _).2]; simp [corner]; linarith)),
    edgeLog k (-1) (by simp) (fun x _ => Or.inl (by
      rw [neg_one_mul,neg_re,sub_re,(edgeCoord _ _ _).1]; simp [corner]; linarith)),
    edgeLog m 1 one_ne_zero (fun x _ => Or.inr (by
      rw [one_mul,sub_im,(edgeCoord _ _ _).2]; simp [corner]; linarith))]
  simp only [one_mul,neg_one_mul,Complex.log,norm_neg,arg_neg_eq_arg_sub_pi_of_im_pos P,
    arg_neg_eq_arg_add_pi_of_im_neg Q,ofReal_add,ofReal_sub,τ]
  ring

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
