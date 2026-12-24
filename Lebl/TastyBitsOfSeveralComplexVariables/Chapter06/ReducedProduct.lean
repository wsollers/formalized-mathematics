import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.ComponentRecovery

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 SheetSelection ComponentRecovery Polynomial Metric
open scoped Topology
variable {n k m : ℕ} {U : Set (Space n)} {D : Set ℂ} {Y : Set (Space (n+1))}
    {P Q : Space n → ℂ[X]} {Δ : Space n → ℂ}

namespace ReducedProduct

lemma coefficients (h : WeierstrassPolynomial U m P) (i : ℕ) :
    DifferentiableOn ℂ (fun x => (P x).coeff i) U := by
  rcases lt_trichotomy i m with small | rfl | large
  · exact h.2.2.2.2 _ small
  · refine (differentiableOn_const (1 : ℂ)).congr fun x hx => ?_
    obtain ⟨mon,deg⟩ := h.2.2.1 x hx
    rw [← deg,coeff_natDegree,mon.leadingCoeff]
  · refine (differentiableOn_const (0 : ℂ)).congr fun x hx => ?_
    exact coeff_eq_zero_of_natDegree_lt (by rw [(h.2.2.1 x hx).2]; exact large)

lemma multiply (p : WeierstrassPolynomial U m P) (q : WeierstrassPolynomial U k Q) :
    WeierstrassPolynomial U (m+k) (fun x => P x * Q x) := by
  refine ⟨p.1,p.2.1,?_,by simp only [p.2.2.2.1,q.2.2.2.1,pow_add],?_⟩
  · intro x hx
    obtain ⟨a,b⟩ := p.2.2.1 x hx
    obtain ⟨c,d⟩ := q.2.2.1 x hx
    exact ⟨a.mul c,by rw [natDegree_mul a.ne_zero c.ne_zero,b,d]⟩
  · intro i _
    simp only [coeff_mul]
    exact DifferentiableOn.fun_sum fun j _ => (coefficients p j.1).mul (coefficients q j.2)

lemma product {r : ℕ} {degree : Fin r → ℕ} {R : Fin r → Space n → ℂ[X]}
    (u : IsOpen U) (origin : (0 : Space n) ∈ U)
    (h : ∀ i, WeierstrassPolynomial U (degree i) (R i)) (s : Finset (Fin r)) :
    WeierstrassPolynomial U (∑ i ∈ s, degree i) (fun x => ∏ i ∈ s, R i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.prod_empty]
    exact ⟨u,origin,fun _ _ => ⟨monic_one,natDegree_one⟩,by simp,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    exact multiply (h i) ih

lemma simple {r : ℕ} (R : Fin r → ℂ[X]) (mon : ∀ i, (R i).Monic)
    (distinct : ∀ i, (R i).roots.Nodup)
    (disjoint : ∀ i j t, (R i).eval t = 0 → (R j).eval t = 0 → i = j)
    (s : Finset (Fin r)) : (∏ i ∈ s, R i).roots.Nodup := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have nz : ∏ j ∈ s, R j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (mon j).ne_zero
    rw [Finset.prod_insert hi,roots_mul (mul_ne_zero (mon i).ne_zero nz),Multiset.nodup_add]
    refine ⟨distinct i,ih,Multiset.disjoint_left.mpr ?_⟩
    intro t a b
    have e : (∏ j ∈ s, R j).eval t = 0 := isRoot_of_mem_roots b
    rw [eval_prod,Finset.prod_eq_zero_iff] at e
    obtain ⟨j,hj,root⟩ := e
    exact hi ((disjoint i j t (isRoot_of_mem_roots a) root).symm ▸ hj)


lemma reduced (u : Chapter00.Domain U) (d : Chapter00.Domain D)
    (bounded : Bornology.IsBounded D) (poly : WeierstrassPolynomial U m P)
    (variety : Subvariety (tube U D) Y) (pure : p186_l44 Y n)
    (cut : ∀ z ∈ Y, (P (base z)).eval (z 0) = 0)
    (discr : p178_l09 U D (fun z => (P z.1).eval z.2) k Δ) :
    ∃ l Q, WeierstrassPolynomial U l Q ∧
      (∀ x ∈ regularSet U Δ, (Q x).roots.Nodup) ∧
      ∀ z ∈ tube U D, (Q (base z)).eval (z 0) = 0 ↔ z ∈ Y := by
  obtain ⟨_,r,_,S,R,degree,inj,cover,factors,_,zero⟩ :=
    p188_l54 u d bounded poly variety pure cut discr
  have dist (i) := (factors i).2.1
  refine ⟨_,_,product u.1 poly.2.1 dist Finset.univ,?_,?_⟩
  · intro x hx
    refine simple (fun i => R i x) (fun i => ((dist i).2.2.1 x hx.1).1)
      (fun i => ((factors i).2.2.1 x hx).1) ?_ _
    intro i j t hi hj
    let z := (Fin.cons t x : Space (n+1))
    let H := Y ∩ tube (regularSet U Δ) D
    have equality (l) (root : (R l x).eval t = 0) : S l = connectedComponentIn H z := by
      have mem : z ∈ S l := (((factors l).2.2.1 x hx).2 t).mp root
      obtain ⟨p,_,eq⟩ := cover.subset (mem_range_self l)
      rw [← eq] at mem ⊢
      exact connectedComponentIn_eq mem
    exact inj ((equality i hi).trans (equality j hj).symm)
  · intro z hz
    simpa only [eval_prod] using (zero z hz)

lemma remainder {A R : ℂ[X]} (degree : A.natDegree = k)
    (nodup : A.roots.Nodup) (low : R.degree < k) (zero : ∀ t ∈ A.roots, R.eval t = 0) :
    R = 0 := by
  by_contra ne
  let s : Finset ℂ := ⟨A.roots,nodup⟩
  have sub : s.val ⊆ R.roots := fun t ht => (mem_roots ne).mpr (zero _ ht)
  have bound := Polynomial.card_le_degree_of_subset_roots (Z := s) sub
  have card : s.card = k := (IsAlgClosed.splits A).natDegree_eq_card_roots.symm.trans degree
  rw [card] at bound
  exact low.not_ge ((WithBot.coe_le_coe.mpr bound).trans_eq (degree_eq_natDegree ne).symm)


/-- A low-degree remainder vanishes on each simple fiber and then
everywhere nearby by continuity of each coefficient. -/
lemma divide {G : Space n × ℂ → ℂ} {B : Set (Space n)}
    (poly : WeierstrassPolynomial U k P) (dense : U ⊆ closure B)
    (simpleRoots : ∀ x ∈ B, (P x).roots.Nodup)
    (hol : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ G z)
    (zero : ∀ᶠ z : Space n × ℂ in 𝓝 0, (P z.1).eval z.2 = 0 → G z = 0) :
    ∃ H, (∀ᶠ z in 𝓝 0, DifferentiableAt ℂ H z) ∧
      ∀ᶠ z : Space n × ℂ in 𝓝 0, G z = (P z.1).eval z.2 * H z := by
  obtain ⟨V,H,R,v,origin,_,diff,low,coeff,eq⟩ := theorem_6_2_5 poly hol
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp ((v.1.eventually_mem origin).and zero)
  have good (x : Space n) (hx : x ∈ ball 0 r) (t : ℂ) (ht : t ∈ ball 0 r) :=
    sub (show (x,t) ∈ ball (0 : Space n × ℂ) r by rw [mem_ball,Prod.dist_eq]; exact max_lt hx ht)
  let W := ball (0:Space n) r ∩ U ∩ interior {x | ∀ t ∈ (P x).roots, t ∈ ball (0:ℂ) r}
  have opened : IsOpen W := (isOpen_ball.inter poly.1).inter isOpen_interior
  have start : (0 : Space n) ∈ W :=
    ⟨⟨mem_ball_self pos,poly.2.1⟩,mem_interior_iff_mem_nhds.mpr (p170_l18 poly pos)⟩
  have vanishes (x) (hx : x ∈ W) (reg : x ∈ B) : R x = 0 := by
    have mon := poly.2.2.1 x hx.1.2
    apply remainder mon.2 (simpleRoots x reg) (low _ hx.1.2)
    intro t root
    have fixed := good x hx.1.1 t (interior_subset hx.2 t root)
    have atRoot : (P x).eval t = 0 := isRoot_of_mem_roots root
    have e : G (x,t) = H (x,t) * (P x).eval t + (R x).eval t := eq _ fixed.1
    simpa [atRoot] using e.symm.trans (fixed.2 atRoot)
  have all (x) (hx : x ∈ W) : R x = 0 := by
    ext i
    rw [coeff_zero]
    have c : ContinuousAt (fun y => (R y).coeff i) x :=
      ((coeff i).continuousOn.continuousAt (v.1.mem_nhds
        (good x hx.1.1 0 (mem_ball_self pos)).1)).comp (f := fun y => (y,(0:ℂ)))
          (continuousAt_id.prodMk_nhds continuousAt_const)
    by_contra nonzero
    obtain ⟨y,⟨hy,ne⟩,reg⟩ := mem_closure_iff_nhds.mp (dense hx.1.2) _
      ((opened.eventually_mem hx).and (c.eventually_ne nonzero))
    exact ne (by simp [vanishes y hy reg])
  refine ⟨H,(v.1.eventually_mem origin).mono fun _ a => diff.differentiableAt (v.1.mem_nhds a),?_⟩
  filter_upwards [v.1.mem_nhds origin,continuous_fst.continuousAt.eventually
    (opened.eventually_mem start)] with z hz hx
  rw [eq _ hz,all _ hx,eval_zero,add_zero,mul_comm]
end ReducedProduct


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
