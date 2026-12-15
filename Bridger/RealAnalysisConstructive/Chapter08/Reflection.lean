import Bridger.RealAnalysisConstructive.Chapter08.Multipliers

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Set Filter Topology Real Chapter04 Chapter05

-- Split at every interior singularity and every witness separating two
-- improper ends. A remaining panel needs at most one one-sided limit.
private def Piece (f : ℝ → ℝ) (a b v : ℝ) :=
  (a = b ∧ v = 0) ∨ (a < b ∧
    ((Chapter05.LocalUC f (Ioc a b) ∧ Starts f a b v) ∨
     (Chapter05.LocalUC f (Ico a b) ∧ Ends f a b v)))

private inductive Chain (f : ℝ → ℝ) : ℝ → ℝ → ℝ → Prop
  | one {a b v} : Piece f a b v → Chain f a b v
  | join {a c b u v} : Chain f a c u → Chain f c b v → Chain f a b (u+v)

variable {f g : ℝ → ℝ} {a b c u v : ℝ}

private lemma closedLimits (o : a < b) (h : UC f (Icc a b)) :
    Starts f a b (area f a b) ∧ Ends f a b (area f a b) := by
  have k := ucCont (p193_l32 ordConnected_Icc h (left_mem_Icc.mpr o.le) (Subset.refl _))
  constructor
  · have i : Icc a b ∈ 𝓝[>] a := mem_of_superset (Ioc_mem_nhdsGT o) Ioc_subset_Icc_self
    have t : Tendsto (area f a) (𝓝[>] a) (𝓝 (area f a a)) :=
      (k a ⟨le_rfl,o.le⟩).tendsto.mono_left (nhdsWithin_le_of_mem i)
    rw [areaSelf] at t
    have w := t.const_sub (area f a b)
    rw [sub_zero] at w
    apply w.congr'
    filter_upwards [i] with x j
    exact corollary_5_2_3 ordConnected_Icc h (left_mem_Icc.mpr o.le) j (right_mem_Icc.mpr o.le)
  exact (k b ⟨o.le,le_rfl⟩).tendsto.mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT o) Ico_subset_Icc_self))

private lemma Piece.split (h : Piece f a b v) (p : a < c) (q : c < b) :
    ∃ x y, Chapter05.LocalUC f (Ioc a c) ∧ Starts f a c x ∧
      Chapter05.LocalUC f (Ico c b) ∧ Ends f c b y ∧ v = x+y := by
  rcases h with ⟨e,_⟩|⟨o,⟨k,t⟩|⟨k,t⟩⟩
  · linarith
  · have i : c ∈ Ioc a b := ⟨p,q.le⟩
    have j : b ∈ Ioc a b := ⟨o,le_rfl⟩
    refine ⟨v-area f c b,area f c b,localRestrict k (fun _ m => ⟨m.1,m.2.trans q.le⟩),?_,
      localRestrict k (fun _ m => ⟨p.trans_le m.1,m.2.le⟩),(closedLimits q (k i j)).2,by ring⟩
    apply (t.sub_const (area f c b)).congr'
    filter_upwards [Ioc_mem_nhdsGT p] with x m
    linarith [localCut ordConnected_Ioc k (show x ∈ Ioc a b from ⟨m.1,m.2.trans q.le⟩) j i]
  have i : c ∈ Ico a b := ⟨p.le,q⟩
  have j : a ∈ Ico a b := ⟨le_rfl,o⟩
  refine ⟨area f a c,v-area f a c,localRestrict k (fun _ m => ⟨m.1.le,m.2.trans_lt q⟩),
    (closedLimits p (k j i)).1,localRestrict k (fun _ m => ⟨p.le.trans m.1,m.2⟩),?_,by ring⟩
  apply (t.sub_const (area f a c)).congr'
  filter_upwards [Ico_mem_nhdsLT q] with x m
  linarith [localCut ordConnected_Ico k j (show x ∈ Ico a b from ⟨p.le.trans m.1,m.2⟩) i]

private lemma Piece.order (h : Piece f a b v) : a ≤ b :=
  h.elim (fun t => t.1.le) (fun t => t.1.le)

private lemma Piece.cut (h : Piece f a b v) (i : c ∈ Icc a b) :
    ∃ x y, Piece f a c x ∧ Piece f c b y ∧ v = x+y := by
  rcases i.1.eq_or_lt with rfl|p
  · exact ⟨0,v,.inl ⟨rfl,rfl⟩,h,(zero_add _).symm⟩
  rcases i.2.eq_or_lt with rfl|q
  · exact ⟨v,0,h,.inl ⟨rfl,rfl⟩,(add_zero _).symm⟩
  obtain ⟨x,y,k,l,m,n,e⟩ := h.split p q
  exact ⟨x,y,.inr ⟨p,.inl ⟨k,l⟩⟩,.inr ⟨q,.inr ⟨m,n⟩⟩,e⟩

private lemma Piece.unique (h : Piece f a b u) (k : Piece f a b v) : u = v := by
  rcases h.order.eq_or_lt with e|o
  · have z {w} (r : Piece f a b w) : w = 0 := r.elim And.right (fun i => (i.1.ne e).elim)
    exact (z h).trans (z k).symm
  obtain ⟨c,p,q⟩ := exists_between o
  obtain ⟨x,y,_,s,_,t,rfl⟩ := h.split p q
  obtain ⟨X,Y,_,S,_,T,rfl⟩ := k.split p q
  exact congrArg₂ (· + ·) (tendsto_nhds_unique s S) (tendsto_nhds_unique t T)

private lemma Chain.order (h : Chain f a b v) : a ≤ b := by
  induction h with
  | one t => exact t.order
  | join _ _ l r => exact l.trans r

private lemma Chain.cut (h : Chain f a b v) (i : c ∈ Icc a b) :
    ∃ x y, Chain f a c x ∧ Chain f c b y ∧ v = x+y := by
  induction h with
  | one t =>
    obtain ⟨x,y,l,r,e⟩ := t.cut i
    exact ⟨x,y,.one l,.one r,e⟩
  | @join a m b u v l r L R =>
    rcases le_total c m with j|j
    · obtain ⟨x,y,k,h,e⟩ := L ⟨i.1,j⟩
      exact ⟨x,y+v,k,.join h r,by rw [e,add_assoc]⟩
    obtain ⟨x,y,k,h,e⟩ := R ⟨j,i.2⟩
    exact ⟨u+x,y,.join l k,h,by rw [e,add_assoc]⟩

private lemma Chain.agrees (h : Chain f a b u) (k : Piece f a b v) : u = v := by
  induction h generalizing v with
  | one t => exact t.unique k
  | join l r L R =>
    obtain ⟨x,y,p,q,e⟩ := k.cut ⟨l.order,r.order⟩
    rw [L p,R q,e]

private lemma Chain.unique (h : Chain f a b u) (k : Chain f a b v) : u = v := by
  induction h generalizing v with
  | one t => exact (k.agrees t).symm
  | join l r L R =>
    obtain ⟨x,y,p,q,e⟩ := k.cut ⟨l.order,r.order⟩
    rw [L p,R q,e]

private lemma asChain (o : a ≤ b) (h : CellValue f a b v) : Chain f a b v := by
  rcases h with ⟨k,rfl⟩|⟨p,k,l⟩|⟨p,k,l⟩|⟨c,p,q,k,l,x,y,s,t,rfl⟩|⟨k,c,i,x,y,s,t,rfl⟩
  · rcases o.eq_or_lt with rfl|p
    · exact .one (.inl ⟨rfl,areaSelf ..⟩)
    exact .one (.inr ⟨p,.inl ⟨localRestrict (localOfCont ordConnected_Icc (ucCont k))
      Ioc_subset_Icc_self,(closedLimits p k).1⟩⟩)
  · exact .one (.inr ⟨p,.inl ⟨k,l⟩⟩)
  · exact .one (.inr ⟨p,.inr ⟨k,l⟩⟩)
  · exact .join (.one (.inr ⟨p,.inr ⟨k,s⟩⟩)) (.one (.inr ⟨q,.inl ⟨l,t⟩⟩))
  exact .join (.one (.inr ⟨i.1,.inl ⟨localRestrict k (fun _ j => ⟨j.1,j.2.trans_lt i.2⟩),s⟩⟩))
    (.one (.inr ⟨i.2,.inr ⟨localRestrict k (fun _ j => ⟨i.1.trans_le j.1,j.2⟩),t⟩⟩))

private lemma fromPartition (h : RiemannValue f a b v) : Chain f a b v := by
  obtain ⟨n,p,W,o,k,rfl⟩ := h
  have t (j : ℕ) (i : j ≤ n) : Chain f a (p j) (∑ s ∈ Finset.range j, W s) := by
    induction j with
    | zero => exact .one (.inl ⟨o.1.symm,by simp⟩)
    | succ j ih =>
      rw [Finset.sum_range_succ]
      exact .join (ih (by omega)) (asChain (o.2.2 j i) (k j i))
  simpa only [o.2.1] using t n le_rfl

private lemma Chain.extend (h : Chain f a b v) (k : RiemannValue f c a u) :
    RiemannValue f c b (u+v) := by
  induction h generalizing u with
  | join _ _ L R => rw [← add_assoc]; exact R (L k)
  | @one a b v t =>
    rcases t with ⟨rfl,rfl⟩|⟨p,s⟩
    · rwa [add_zero]
    have z : CellValue f a b v := by
      rcases s with ⟨l,r⟩|⟨l,r⟩
      · exact .inr (.inl ⟨p,l,r⟩)
      exact .inr (.inr (.inl ⟨p,l,r⟩))
    obtain ⟨n,P,W,o,m,rfl⟩ := k
    let Q := fun j => if j ≤ n then P j else b
    let V := fun j => if j < n then W j else v
    refine ⟨n+1,Q,V,⟨by simpa [Q] using o.1,by simp [Q],?_⟩,?_,?_⟩
    · intro j i
      rcases (Nat.lt_succ_iff.mp i).eq_or_lt with rfl|l
      · simpa [Q,o.2.1] using p.le
      simpa [Q,l.le,show j+1 ≤ n from l] using o.2.2 j l
    · intro j i
      rcases (Nat.lt_succ_iff.mp i).eq_or_lt with rfl|l
      · simpa [Q,V,o.2.1] using z
      simpa [Q,V,l,l.le,show j+1 ≤ n from l] using m j l
    rw [Finset.sum_range_succ,show V n = v by simp [V]]
    exact congrArg (· + v) (Finset.sum_congr rfl fun j m => by simp [V,Finset.mem_range.mp m])

private lemma Chain.partition (h : Chain f a b v) : RiemannValue f a b v := by
  have e : RiemannValue f a a 0 := ⟨0,fun _ => a,fun _ => 0,
    ⟨rfl,rfl,by simp⟩,by simp,by simp⟩
  simpa using h.extend e

private lemma mirrorUC (h : UC f (Icc (-b) (-a))) (e : ∀ x ∈ Icc a b, g x = f (-x)) :
    UC g (Icc a b) :=
  contUC (((ucCont h).comp continuous_neg.continuousOn
    (fun _ i => ⟨neg_le_neg i.2,neg_le_neg i.1⟩)).congr (fun x i => (e x i).symm))

private lemma mirrorArea (o : a ≤ b) (h : UC f (Icc (-b) (-a)))
    (e : ∀ x ∈ Icc a b, g x = f (-x)) : area f (-b) (-a) = area g a b := by
  rw [areaEq (neg_le_neg o) (ucCont h),areaEq o (ucCont (mirrorUC h e)),
    ← intervalIntegral.integral_comp_neg]
  exact intervalIntegral.integral_congr (by rw [uIcc_of_le o]; exact fun x i => (e x i).symm)

private lemma Chain.mirror (h : Chain f a b v) (e : ∀ x ∈ Icc (-b) (-a), g x = f (-x)) :
    Chain g (-b) (-a) v := by
  induction h with
  | join l r L R =>
    rw [add_comm]
    exact .join (R fun _ i => e _ ⟨i.1,i.2.trans (neg_le_neg l.order)⟩)
      (L fun _ i => e _ ⟨(neg_le_neg r.order).trans i.1,i.2⟩)
  | @one a b v t =>
    rcases t with ⟨rfl,rfl⟩|⟨o,⟨k,s⟩|⟨k,s⟩⟩
    · exact .one (.inl ⟨rfl,rfl⟩)
    · have i {x : ℝ} (m : x ∈ Ico (-b) (-a)) : -x ∈ Ioc a b :=
        ⟨by linarith [m.2],by linarith [m.1]⟩
      refine .one (.inr ⟨neg_lt_neg o,.inr ⟨fun x l y r => mirrorUC (k (i r) (i l))
        (fun z j => e z ⟨l.1.trans j.1,j.2.trans r.2.le⟩),?_⟩⟩)
      apply (s.comp tendsto_neg_nhdsLT_neg).congr'
      filter_upwards [Ico_mem_nhdsLT (neg_lt_neg o)] with x m
      have u : UC f (Icc (-x) (- -b)) := by simpa using k (i m) ⟨o,le_rfl⟩
      simpa only [Function.comp_apply,neg_neg] using
        mirrorArea m.1 u (fun z j => e z ⟨j.1,j.2.trans m.2.le⟩)
    have i {x : ℝ} (m : x ∈ Ioc (-b) (-a)) : -x ∈ Ico a b :=
      ⟨by linarith [m.2],by linarith [m.1]⟩
    refine .one (.inr ⟨neg_lt_neg o,.inl ⟨fun x l y r => mirrorUC (k (i r) (i l))
      (fun z j => e z ⟨l.1.le.trans j.1,j.2.trans r.2⟩),?_⟩⟩)
    apply (s.comp tendsto_neg_nhdsGT_neg).congr'
    filter_upwards [Ioc_mem_nhdsGT (neg_lt_neg o)] with x m
    have u : UC f (Icc (- -a) (-x)) := by simpa using k ⟨le_rfl,o⟩ (i m)
    simpa only [Function.comp_apply,neg_neg] using
      mirrorArea m.2 u (fun z j => e z ⟨m.1.le.trans j.1,j.2⟩)

private lemma halfValues (h : RiemannValue f (-π) π v) :
    ∃ x, RiemannValue f 0 π x ∧
      ((∀ t ∈ Icc (0:ℝ) π, f (-t) = f t) → v = 2*x) ∧
      ((∀ t ∈ Icc (0:ℝ) π, f (-t) = -f t) → v = 0) := by
  obtain ⟨y,x,l,r,e⟩ := (fromPartition h).cut ⟨neg_nonpos.mpr pi_pos.le,pi_pos.le⟩
  refine ⟨x,r.partition,?_,?_⟩
  · intro p
    have w : Chain f 0 π y := by
      simpa only [neg_zero,neg_neg] using l.mirror (g := f) (by
        simp only [neg_zero,neg_neg]; exact fun t i => (p t i).symm)
    rw [e,w.unique r,two_mul]
  intro p
  have w : Chain (fun t => -f t) 0 π y := by
    simpa only [neg_zero,neg_neg] using l.mirror (g := fun t => -f t) (by
      simp only [neg_zero,neg_neg]; exact fun t i => (p t i).symm)
  rw [e,w.unique (fromPartition (negWitness r.partition)),neg_add_cancel]

theorem lemma_8_3_11_cells (h : RiemannValue f (-π) π v) (n : ℕ) :
    ∃ a b x y, RiemannValue (fun t => f t*C n t) (-π) π a ∧
      RiemannValue (fun t => f t*S n t) (-π) π b ∧
      RiemannValue (fun t => f t*C n t) 0 π x ∧
      RiemannValue (fun t => f t*S n t) 0 π y ∧
      ((∀ t ∈ Icc (0:ℝ) π, f (-t) = f t) → a/π = 2/π*x ∧ b/π = 0) ∧
      ((∀ t ∈ Icc (0:ℝ) π, f (-t) = -f t) → a/π = 0 ∧ b/π = 2/π*y) := by
  obtain ⟨a,b,c,s,_⟩ := definition_8_2_10_cells h n
  obtain ⟨x,X,l,r⟩ := halfValues c
  obtain ⟨y,Y,m,k⟩ := halfValues s
  refine ⟨a,b,x,y,c,s,X,Y,?_,?_⟩
  · intro e
    rw [l (fun t i => by simp [C,e t i,mul_neg]),k (fun t i => by simp [S,e t i,mul_neg])]
    constructor <;> ring
  intro e
  rw [r (fun t i => by simp [C,e t i,mul_neg]),m (fun t i => by simp [S,e t i,mul_neg])]
  constructor <;> ring

abbrev ImproperParityFormulas := @lemma_8_3_11_cells

end
end Bridger.RealAnalysisConstructive.Chapter08
