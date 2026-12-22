import Laures.ABasicCourseInTopology.Chapter07.Subdivision

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter06 CategoryTheory Set
open scoped unitInterval
variable {X D : Type*} [TopologicalSpace X] [Groupoid D] {U V : Set X} {B : X → D}

namespace LocalData
variable (L : LocalData U V B)

lemma const_trace (p : C(I,X)) (x : X) (e : ∀ t, p t = x) {a b : I} (ab : a ≤ b) :
    HEq (L.trace p ab) (𝟙 (B x)) := by
  have h : Small U V (Path.refl x) :=
    (L.cover.mem x).imp (fun u _ => u) (fun v _ => v)
  have k : Small U V (piece p a b) := by simpa [Small,piece_eq,e] using L.cover.mem x
  rw [L.trace_short ab k,← L.read_const x h]
  exact L.read_heq k h fun _ => e _

lemma trace_self (p : C(I,X)) (a : I) : L.trace p (le_refl a) = 𝟙 (B (p a)) := by
  have h : Small U V (Path.refl (p a)) :=
    (L.cover.mem _).imp (fun u _ => u) (fun v _ => v)
  have k : Small U V (piece p a a) := by simpa [piece] using h
  rw [L.trace_short _ k,← L.read_const _ h]
  exact eq_of_heq (L.read_heq k h (by simp [piece]))

def row (H : C(I × I,X)) (a : I) : C(I,X) := ⟨fun b => H (a,b),by fun_prop⟩
def col (H : C(I × I,X)) (b : I) : C(I,X) := ⟨fun a => H (a,b),by fun_prop⟩

def Commutes (H : C(I × I,X)) {a b c d : I} (ab : a ≤ b) (cd : c ≤ d) :=
  L.trace (row H a) cd ≫ L.trace (col H d) ab =
    L.trace (col H c) ab ≫ L.trace (row H b) cd

private def clip (a b t : I) := max a (min t b)
private lemma clip_mem {a b : I} (h : a ≤ b) (t : I) : clip a b t ∈ Icc a b :=
  ⟨le_max_left _ _,max_le h (min_le_right _ _)⟩
private lemma clip_at {a b t : I} (h : t ∈ Icc a b) : clip a b t = t := by
  unfold clip
  rw [min_eq_left h.2,max_eq_right h.1]

lemma rectangle (H : C(I × I,X)) {a b c d : I} (ab : a ≤ b) (cd : c ≤ d)
    (s : MapsTo H (Icc a b ×ˢ Icc c d) U ∨ MapsTo H (Icc a b ×ˢ Icc c d) V) :
    L.Commutes H ab cd := by
  let f : C(I × I,X) :=
    ⟨fun t => H (clip a b t.1,clip c d t.2),by unfold clip; fun_prop⟩
  have small : Small U V f := s.imp
    (fun u t => u ⟨clip_mem ab t.1,clip_mem cd t.2⟩)
    (fun v t => v ⟨clip_mem ab t.1,clip_mem cd t.2⟩)
  obtain ⟨F,e,k⟩ := L.sameChart f small
  have obj (i j : I) (hi : i ∈ Icc a b) (hj : j ∈ Icc c d) : B (H (i,j)) = F.obj ⟨(i,j)⟩ := by
    rw [← e]; change _ = B (H (clip a b i,clip c d j)); rw [clip_at hi,clip_at hj]
  let r (i : I) : Path (i,c) (i,d) := (Path.refl i).prod (Path.id.subpath c d)
  let v (j : I) : Path (a,j) (b,j) := (Path.id.subpath a b).prod (Path.refl j)
  have hr (i : I) (hi : i ∈ Icc a b) : HEq (L.trace (row H i) cd)
      (F.map (⟦r i⟧ : FundamentalGroupoid.mk (i,c) ⟶ FundamentalGroupoid.mk (i,d))) := by
    have hs := piece_small (p := row H i) cd (U := U) (V := V)
      (s.imp (fun u _ h => u ⟨hi,h⟩) (fun u _ h => u ⟨hi,h⟩))
    rw [L.trace_short _ hs]
    apply k _ _ hs
    intro t
    change H (i,Icc.convexComb c d t) = H (clip a b i,clip c d (Icc.convexComb c d t))
    rw [clip_at hi,clip_at ⟨Icc.le_convexComb cd t,Icc.convexComb_le cd t⟩]
  have hv (j : I) (hj : j ∈ Icc c d) : HEq (L.trace (col H j) ab)
      (F.map (⟦v j⟧ : FundamentalGroupoid.mk (a,j) ⟶ FundamentalGroupoid.mk (b,j))) := by
    have hs := piece_small (p := col H j) ab (U := U) (V := V)
      (s.imp (fun u _ h => u ⟨h,hj⟩) (fun u _ h => u ⟨h,hj⟩))
    rw [L.trace_short _ hs]
    apply k _ _ hs
    intro t
    change H (Icc.convexComb a b t,j) = H (clip a b (Icc.convexComb a b t),clip c d j)
    rw [clip_at hj,clip_at ⟨Icc.le_convexComb ab t,Icc.convexComb_le ab t⟩]
  have ha : a ∈ Icc a b := ⟨le_rfl,ab⟩
  have hb : b ∈ Icc a b := ⟨ab,le_rfl⟩
  have hc : c ∈ Icc c d := ⟨le_rfl,cd⟩
  have hd : d ∈ Icc c d := ⟨cd,le_rfl⟩
  have l := compose_heq (obj _ _ ha hc) (obj _ _ ha hd) (obj _ _ hb hd) (hr a ha) (hv d hd)
  have t := compose_heq (obj _ _ ha hc) (obj _ _ hb hc) (obj _ _ hb hd) (hv c hc) (hr b hb)
  rw [← F.map_comp] at l t
  have h : ((r a).trans (v d)).Homotopic ((v c).trans (r b)) := by
    letI : ContractibleSpace I :=
      (convex_Icc _ _).contractibleSpace ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩
    exact SimplyConnectedSpace.paths_homotopic _ _
  let horizontal (i : I) : FundamentalGroupoid.mk (i,c) ⟶ FundamentalGroupoid.mk (i,d) := ⟦r i⟧
  let vertical (j : I) : FundamentalGroupoid.mk (a,j) ⟶ FundamentalGroupoid.mk (b,j) := ⟦v j⟧
  have eq : horizontal a ≫ vertical d = vertical c ≫ horizontal b :=
    Path.Homotopic.Quotient.eq.mpr h
  change HEq _ (F.map (horizontal a ≫ vertical d)) at l
  rw [eq] at l
  exact eq_of_heq (l.trans t.symm)

lemma grid (H : C(I × I,X)) : L.Commutes H zero_le_one zero_le_one := by
  obtain ⟨t,z,m,e,s⟩ := figure_7_7 L.cover H
  have along (n : ℕ) :
      L.Commutes H (m (Nat.le_succ n)) zero_le_one := by
    let A := m (Nat.le_succ n)
    have h (k : ℕ) : L.Commutes H A (show t 0 ≤ t k from m (Nat.zero_le _)) := by
      induction k with
      | zero => unfold Commutes; erw [L.trace_self,L.trace_self,Category.id_comp,Category.comp_id]
      | succ k ih =>
        have cell := L.rectangle H A (m (Nat.le_succ k)) (s n k)
        unfold Commutes at *
        erw [L.trace_split _ (m (Nat.zero_le k)) (m (Nat.le_succ k)),
          L.trace_split (row H (t (n+1))) (m (Nat.zero_le k)) (m (Nat.le_succ k)),
          Category.assoc,cell,← Category.assoc,ih,Category.assoc]
        rfl
    obtain ⟨N,hN⟩ := e
    simpa only [z,hN N le_rfl] using h N
  have h (k : ℕ) : L.Commutes H (show t 0 ≤ t k from m (Nat.zero_le _)) zero_le_one := by
    induction k with
    | zero => unfold Commutes; erw [L.trace_self,L.trace_self,Category.id_comp,Category.comp_id]
    | succ k ih =>
      have cell := along k
      unfold Commutes at *
      erw [L.trace_split (col H 1) (m (Nat.zero_le k)) (m (Nat.le_succ k)),
        L.trace_split (col H 0) (m (Nat.zero_le k)) (m (Nat.le_succ k)),
        ← Category.assoc,ih,Category.assoc,cell,Category.assoc]
      rfl
  obtain ⟨N,hN⟩ := e
  simpa only [z,hN N le_rfl] using h N

def send {x y : X} (p : Path x y) : B x ⟶ B y :=
  eqToHom (congrArg B p.source.symm) ≫ L.trace p.toContinuousMap zero_le_one ≫
    eqToHom (congrArg B p.target)

lemma send_heq {x y : X} (p : Path x y) :
    HEq (L.send p) (L.trace p.toContinuousMap zero_le_one) :=
  (conj_eqToHom_iff_heq' _ _ (congrArg B p.source.symm) (congrArg B p.target)).mp rfl

lemma send_short {x y : X} (p : Path x y) (h : Small U V p) : L.send p = L.read p h := by
  have k : Small U V (piece p.toContinuousMap 0 1) := h.comp (Icc.convexComb 0 1)
  have e := L.send_heq p
  rw [L.trace_short _ k] at e
  exact eq_of_heq (e.trans (L.read_heq k h (fun t => congrArg p (Icc.convexComb_zero_one t))))

theorem p148_l32 {x y : X} {p q : Path x y} (h : p.Homotopic q) : L.send p = L.send q := by
  obtain ⟨H⟩ := h
  let T := H.toHomotopy.toContinuousMap
  have e := L.grid T
  unfold Commutes at e
  have left : HEq (L.trace (row T 0) zero_le_one) (L.send p) := by
    rw [show row T 0 = p.toContinuousMap from ContinuousMap.ext H.toHomotopy.apply_zero]
    exact (L.send_heq p).symm
  have right : HEq (L.trace (row T 1) zero_le_one) (L.send q) := by
    rw [show row T 1 = q.toContinuousMap from ContinuousMap.ext H.toHomotopy.apply_one]
    exact (L.send_heq q).symm
  have j := compose_heq (congrArg B (H.source 0)) (congrArg B (H.target 0))
    (congrArg B (H.target 1)) left (L.const_trace (col T 1) y H.target zero_le_one)
  have k := compose_heq (congrArg B (H.source 0)) (congrArg B (H.source 1))
    (congrArg B (H.target 1)) (L.const_trace (col T 0) x H.source zero_le_one) right
  simpa using eq_of_heq (j.symm.trans ((heq_of_eq e).trans k))

lemma clock (p q : C(I,X)) (r : I → I) (m : Monotone r)
    (aff : ∀ i j t, r (Icc.convexComb i j t) = Icc.convexComb (r i) (r j) t)
    (e : ∀ t, p t = q (r t)) {i j : I} (ij : i ≤ j) :
    HEq (L.trace p ij) (L.trace q (m ij)) := by
  let P (a b : I) := ∀ h : a ≤ b, HEq (L.trace p h) (L.trace q (m h))
  suffices P i j from this ij
  apply interval_induction L.cover p P _ _ ij
  · intro a b c ab bc l t _
    rw [L.trace_split _ ab bc,L.trace_split _ (m ab) (m bc)]
    exact compose_heq (congrArg B (e a)) (congrArg B (e b)) (congrArg B (e c)) (l ab) (t bc)
  · intro a b ab s _
    have h (t : I) : piece p a b t = piece q (r a) (r b) t := by
      rw [piece_eq,piece_eq,e,aff]
    have s' : Small U V (piece q (r a) (r b)) := by
      simpa only [Small,← h] using s
    rw [L.trace_short ab s,L.trace_short (m ab) s']
    exact L.read_heq _ _ h

private lemma traceEndpoints (p : C(I,X)) {a b c d : I} (ab : a ≤ b) (cd : c ≤ d)
    (start : a = c) (finish : b = d) : HEq (L.trace p ab) (L.trace p cd) := by
  subst c d
  rfl

lemma send_trans {x y z : X} (p : Path x y) (q : Path y z) :
    L.send (p.trans q) = L.send p ≫ L.send q := by
  let r := p.trans q
  let c : I := ⟨1/2,by norm_num,by norm_num⟩
  have mid : r c = y := by
    have h := (figure_6_1 ⟨(p.toContinuousMap,q.toContinuousMap),p.target.trans q.source.symm⟩ 1).1
    rw [show early 1 = c from Subtype.ext (by norm_num [early,c])] at h
    exact h.trans p.target
  have earlyMonotone : Monotone early := by
    intro i j h
    change i.val / 2 ≤ j.val / 2
    exact div_le_div_of_nonneg_right h (by norm_num)
  have lateMonotone : Monotone late := by
    intro i j h
    change (i.val+1)/2 ≤ (j.val+1)/2
    exact div_le_div_of_nonneg_right (add_le_add_left (show i.val ≤ j.val from h) 1) (by norm_num)
  have earlyTrace := L.clock p.toContinuousMap r.toContinuousMap early earlyMonotone
    (by intro i j t; apply Subtype.ext; simp [early,Icc.coe_convexComb]; ring)
    (fun t => (figure_6_1 ⟨(p.toContinuousMap,q.toContinuousMap),p.target.trans q.source.symm⟩ t).1.symm)
    zero_le_one
  have lateTrace := L.clock q.toContinuousMap r.toContinuousMap late lateMonotone
    (by intro i j t; apply Subtype.ext; simp [late,Icc.coe_convexComb]; ring)
    (fun t => (figure_6_1 ⟨(p.toContinuousMap,q.toContinuousMap),p.target.trans q.source.symm⟩ t).2.symm)
    zero_le_one
  have firstHalf := earlyTrace.trans (L.traceEndpoints r.toContinuousMap (earlyMonotone zero_le_one)
    (show (0 : I) ≤ c from c.property.1)
    (show early 0 = 0 from Subtype.ext (by norm_num [early]))
    (show early 1 = c from Subtype.ext (by norm_num [early,c])))
  have secondHalf := lateTrace.trans (L.traceEndpoints r.toContinuousMap (lateMonotone zero_le_one)
    (show c ≤ 1 from c.property.2)
    (show late 0 = c from Subtype.ext (by norm_num [late,c]))
    (show late 1 = 1 from Subtype.ext (by norm_num [late])))
  have joinedTrace := L.send_heq r
  rw [L.trace_split _ (show (0 : I) ≤ c from c.property.1) (show c ≤ 1 from c.property.2)] at joinedTrace
  exact eq_of_heq (joinedTrace.trans (compose_heq (congrArg B r.source.symm) (congrArg B mid.symm)
    (congrArg B r.target.symm) ((L.send_heq p).trans firstHalf) ((L.send_heq q).trans secondHalf)).symm)

def p149_l04 : PathGroupoid X ⥤ D where
  obj x := B x.as
  map := Quotient.lift L.send (fun _ _ h => L.p148_l32 h)
  map_id a := by
    have h : Small U V (Path.refl a.as) := (L.cover.mem _).imp (fun e _ => e) (fun e _ => e)
    exact (L.send_short _ h).trans (L.read_const _ h)
  map_comp := by rintro _ _ _ ⟨p⟩ ⟨q⟩; exact L.send_trans p q

end LocalData
abbrev GridHomotopyInvariance := @LocalData.p148_l32
abbrev SubdivisionFunctor := @LocalData.p149_l04
end Laures.ABasicCourseInTopology.Chapter07
