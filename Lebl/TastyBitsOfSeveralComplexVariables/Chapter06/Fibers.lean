import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Sheets
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Order.SuccPred.Archimedean

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Filter Set Polynomial
open scoped Topology
variable {n : ℕ} {U : Set (Space n)} {D : Set ℂ} {F : Space n × ℂ → ℂ}

structure FiberPolynomial (F : Space n × ℂ → ℂ) (D : Set ℂ) (x : Space n) (P : ℂ[X]) : Prop where
  monic : P.Monic
  roots : ∀ w, w ∈ P.roots ↔ w ∈ D ∧ F (x,w) = 0
  order : ∀ w ∈ P.roots, analyticOrderAt (fun t => F (x,t)) w = (P.rootMultiplicity w : ℕ∞)

lemma FiberPolynomial.unique {x : Space n} {P Q : ℂ[X]} (p : FiberPolynomial F D x P)
    (q : FiberPolynomial F D x Q) : P = Q := by
  classical
  apply exercise_6_2_6 p.monic q.monic
  refine Multiset.ext.mpr fun w => ?_
  by_cases h : w ∈ P.roots
  · have i := (q.roots w).mpr ((p.roots w).mp h)
    rw [count_roots,count_roots]
    exact Nat.cast_injective (R := ℕ∞) ((p.order w h).symm.trans (q.order w i))
  have i := mt ((p.roots w).mpr ∘ (q.roots w).mp) h
  rw [Multiset.count_eq_zero_of_notMem h,Multiset.count_eq_zero_of_notMem i]

private lemma product_coeff {ι : Type} (Q : ι → Space n → ℂ[X]) {x : Space n}
    (d : ∀ i j, DifferentiableAt ℂ (fun y => (Q i y).coeff j) x)
    (s : Finset ι) (j : ℕ) :
    DifferentiableAt ℂ (fun y => (∏ i ∈ s, Q i y).coeff j) x := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
  | @insert i s e ih =>
    simp only [Finset.prod_insert e,coeff_mul]
    exact DifferentiableAt.fun_sum fun p _ => (d i p.1).mul (ih p.2)

-- Multiplication takes place only after the translated factors have been
-- returned to the same vertical coordinate.
private lemma local_polynomial (o : Chapter00.Domain U) (d : Chapter00.Domain D)
    (b : Bornology.IsBounded D) (h : DifferentiableOn ℂ F (U ×ˢ D))
    (e : ∀ x ∈ U, ∀ t ∈ frontier D, (x,t) ∉ closure (fiberZeros U D F))
    {p} (m : p ∈ U) :
    ∃ (P : Space n → ℂ[X]) (k : ℕ), ∀ᶠ x in 𝓝 p, FiberPolynomial F D x (P x) ∧
      (P x).natDegree = k ∧ ∀ j, DifferentiableAt ℂ (fun y => (P y).coeff j) x := by
  classical
  let Z := p176_l46 D (fun t => F (p,t))
  have fin : Z.Finite := p178_l14 b d h e m
  letI := fin.fintype
  obtain ⟨W,w,s⟩ := fin.t2_separation
  choose T k v op center sub pos poly _ using fun i : Z =>
    root_tube o.1 d.1 h m fin i.property ((w i).2.mem_nhds (w i).1)
  choose Q a using poly
  have conf := p178_l16_confinement b h e m (isOpen_iUnion op)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,center ⟨z,hz⟩⟩)
  refine ⟨fun x => ∏ i, Q i x,∑ i, k i,?_⟩
  filter_upwards [o.1.mem_nhds m,conf,eventually_all.mpr a] with x hx t q
  let P := ∏ i, Q i x
  have mon : P.Monic := monic_prod_of_monic _ _ fun i _ => (q i).1
  have prod : P.roots = Finset.univ.val.bind (fun i => (Q i x).roots) :=
    roots_prod (fun i => Q i x) _ mon.ne_zero
  have roots (z) : z ∈ P.roots ↔ z ∈ D ∧ F (x,z) = 0 := by
    rw [prod,Multiset.mem_bind]
    constructor
    · rintro ⟨i,_,l⟩
      obtain ⟨u,f⟩ := ((q i).2.2.2.1 z).mp l
      exact ⟨(sub i u).2,f⟩
    · intro hz
      obtain ⟨i,l⟩ := mem_iUnion.mp (t hx hz)
      exact ⟨i,Finset.mem_univ i,((q i).2.2.2.1 z).mpr ⟨l,hz.2⟩⟩
  refine ⟨⟨mon,roots,?_⟩,?_,product_coeff Q (fun i => (q i).2.2.1) _⟩
  · intro z l
    change z ∈ P.roots at l
    rw [prod] at l
    obtain ⟨i,_,u⟩ := Multiset.mem_bind.mp l
    have zi := ((q i).2.2.2.1 z).mp u
    change _ = (P.rootMultiplicity z : ℕ∞)
    rw [← count_roots,prod,Multiset.count_bind]
    change _ = ((∑ j, (Q j x).roots.count z : ℕ) : ℕ∞)
    rw [Finset.sum_eq_single i, count_roots]
    · exact (q i).2.2.2.2 _ zi.1
    · intro j _ ne
      refine Multiset.count_eq_zero_of_notMem fun r => ?_
      have zt := ((q j).2.2.2.1 z).mp r
      exact disjoint_left.mp (s j.property i.property (fun t => ne (Subtype.ext t)))
        (sub j zt.1).1 (sub i zi.1).1
    · simp
  · rw [natDegree_prod_of_monic _ _ (fun i _ => (q i).1)]
    exact Finset.sum_congr rfl fun i _ => (q i).2.1

theorem p178_l36 (o : Chapter00.Domain U) (d : Chapter00.Domain D)
    (b : Bornology.IsBounded D) (h : DifferentiableOn ℂ F (U ×ˢ D))
    (e : ∀ x ∈ U, ∀ t ∈ frontier D, (x,t) ∉ closure (fiberZeros U D F)) :
    ∃ (P : Space n → ℂ[X]) (k : ℕ), (∀ i, DifferentiableOn ℂ (fun x => (P x).coeff i) U) ∧
      ∀ x ∈ U, FiberPolynomial F D x (P x) ∧ (P x).roots.card = k := by
  classical
  have witness (x) : ∃ Q, x ∈ U → FiberPolynomial F D x Q := by
    by_cases u : x ∈ U
    · obtain ⟨P,_,a⟩ := local_polynomial o d b h e u
      exact ⟨P x,fun _ => a.self_of_nhds.1⟩
    exact ⟨1,fun t => (u t).elim⟩
  choose P r using witness
  have reg (x) (u : x ∈ U) : ContinuousAt (fun y => (P y).natDegree) x ∧
      ∀ i, DifferentiableAt ℂ (fun y => (P y).coeff i) x := by
    obtain ⟨Q,k,a⟩ := local_polynomial o d b h e u
    have eq : P =ᶠ[𝓝 x] Q := ((o.1.eventually_mem u).and a).mono fun y v =>
      (r y v.1).unique v.2.1
    constructor
    · exact (continuousAt_const (y := k)).congr ((eq.and a).mono fun _ t =>
        (t.2.2.1.symm.trans (congrArg natDegree t.1.symm)))
    exact fun i => (a.self_of_nhds.2.2 i).congr_of_eventuallyEq
      (eq.mono fun y t => congrArg (fun f : ℂ[X] => f.coeff i) t)
  obtain ⟨p,m⟩ := o.2.nonempty
  refine ⟨P,(P p).natDegree,fun i x u => ((reg x u).2 i).differentiableWithinAt,fun x u =>
    ⟨r x u,?_⟩⟩
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots]
  exact o.2.isPreconnected.constant (f := fun y => (P y).natDegree)
    (fun y v => (reg y v).1.continuousWithinAt) u m
abbrev ConstantTotalFiberMultiplicity := @p178_l36

theorem p179_l03 (o : Chapter00.Domain U) (d : Chapter00.Domain D)
    (b : Bornology.IsBounded D) (h : DifferentiableOn ℂ F (U ×ˢ D))
    (e : ∀ x ∈ U, ∀ t ∈ frontier D, (x,t) ∉ closure (fiberZeros U D F)) :
    ∃ m : ℕ, (∀ x ∈ U, (p176_l46 D (fun t => F (x,t))).ncard ≤ m) ∧
      (let A := {x ∈ U | (p176_l46 D (fun t => F (x,t))).ncard = m}
       A.Nonempty ∧ IsOpen A) := by
  classical
  obtain ⟨P,k,_,r⟩ := p178_l36 o d b h e
  let c (x) := (p176_l46 D (fun t => F (x,t))).ncard
  have l : BddAbove (c '' U) := by
    refine ⟨k,?_⟩
    rintro _ ⟨x,u,rfl⟩
    have eq : p176_l46 D (fun t => F (x,t)) = ↑(P x).roots.toFinset := by
      ext z
      rw [Finset.mem_coe,Multiset.mem_toFinset,(r x u).1.roots]
      rfl
    unfold c
    rw [eq,ncard_coe_finset,← (r x u).2]
    exact Multiset.toFinset_card_le _
  obtain ⟨m,⟨x,u,a⟩,v⟩ := l.exists_isGreatest_of_nonempty (o.2.nonempty.image c)
  have max (y) (t : y ∈ U) : c y ≤ m := v ⟨y,t,rfl⟩
  refine ⟨m,max,⟨x,u,a⟩,?_⟩
  have eq : {x ∈ U | c x = m} = {x ∈ U | m ≤ c x} := by
    ext y
    exact ⟨fun i => ⟨i.1,i.2.ge⟩,fun i => ⟨i.1,(max _ i.1).antisymm i.2⟩⟩
  change IsOpen {x ∈ U | c x = m}
  rw [eq]
  exact p179_l03_open o.1 d.1 h (fun _ u => p178_l14 b d h e u) m
abbrev MaximumGeometricCount := @p179_l03

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
