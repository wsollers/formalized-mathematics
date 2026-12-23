import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.PreparedFactors
import Mathlib.RingTheory.Polynomial.UniqueFactorization

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Filter Set Chapter01 Polynomial Function
open scoped Topology
variable {k n : ℕ}

open Preparation
namespace Factoriality

/-- A monic divisor specializes to a monic divisor of a pure power.
Its degree is preserved by specialization. -/
lemma factor {P Q : (BaseRing n)[X]} (dist : DistinguishedGerm k P)
    (monic : Q.Monic) (divides : Q ∣ P) : DistinguishedGerm Q.natDegree Q := by
  have spec : Q.map (atPoint 0) ∣ (X : ℂ[X])^k := by
    rw [← dist.2.2]
    exact Polynomial.map_dvd (atPoint 0) divides
  obtain ⟨i,_,assoc⟩ := (dvd_prime_pow prime_X k).mp spec
  have eq := eq_of_monic_of_associated (monic.map (atPoint 0)) (monic_X_pow i) assoc
  have deg := congrArg natDegree eq
  rw [monic.natDegree_map,natDegree_X_pow] at deg
  exact ⟨monic,rfl,by rw [deg,eq]⟩

lemma polynomialIrreducible {P : (BaseRing n)[X]} (dist : DistinguishedGerm k P)
    (irr : Irreducible (evaluate n P)) : Irreducible P := by
  letI := exercise_6_1_3_a (0 : Space n)
  apply (irreducible_of_monic dist.1 (fun eq => irr.not_isUnit (eq ▸ by simp))).mpr
  intro Q R q r prod
  have left := factor dist q (prod ▸ dvd_mul_right Q R)
  have right := factor dist r (prod ▸ dvd_mul_left R Q)
  rcases irr.isUnit_or_isUnit (show evaluate n P = evaluate n Q * evaluate n R by
    rw [← prod,map_mul]) with unit | unit
  · exact Or.inl (q.eq_one_of_isUnit (by by_contra h; exact notUnit left h unit))
  · exact Or.inr (r.eq_one_of_isUnit (by by_contra h; exact notUnit right h unit))

/-- Make the restriction to the vertical axis nonzero by choosing
a good direction for the principal ideal. -/
lemma direction {g : CylinderRing n} (nz : g ≠ 0) :
    ∃ L : CylinderRing n ≃+* CylinderRing n, restriction n (L g) ≠ 0 := by
  letI := (exercise_6_4_6 0).1
  by_cases unit : IsUnit g
  · exact ⟨RingEquiv.refl _,(unit.map (restriction n)).ne_zero⟩
  obtain ⟨a,f,mem,regular⟩ := good_tilt (Ideal.span {g})
    (mt Ideal.span_singleton_eq_bot.mp nz) (mt Ideal.span_singleton_eq_top.mp unit)
  obtain ⟨h,eq⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp mem)
  have prod : f = tiltedPull a g * tiltedPull a h := by
    simpa using congrArg (tiltedPull a) eq
  refine ⟨tiltedPull a,fun bad => regular ?_⟩
  rw [prod,map_mul,bad,zero_mul]

/-- Split into monic factors, preserving the distinguished condition
at every split. Termination follows from the two positive degrees. -/
lemma existence {P : (BaseRing n)[X]} (dist : DistinguishedGerm k P) :
    ∃ s : Multiset (CylinderRing n), (∀ x ∈ s, Irreducible x) ∧ s.prod = evaluate n P := by
  letI := exercise_6_1_3_a (0 : Space n)
  induction k using Nat.strong_induction_on generalizing P with
  | h k ih =>
    by_cases one : P = 1
    · exact ⟨0,by simp,by simp [one]⟩
    by_cases irr : Irreducible P
    · exact ⟨{evaluate n P},by simpa using exercise_6_4_7 dist irr,by simp⟩
    rw [irreducible_of_monic dist.1 one] at irr
    push Not at irr
    obtain ⟨Q,R,q,r,eq,nq,nr⟩ := irr
    have deg := q.natDegree_mul r
    rw [eq,dist.2.1] at deg
    have pq := mt q.natDegree_eq_zero.mp nq
    have pr := mt r.natDegree_eq_zero.mp nr
    obtain ⟨s,hs,es⟩ := ih Q.natDegree (by omega) (factor dist q (eq ▸ dvd_mul_right Q R))
    obtain ⟨t,ht,et⟩ := ih R.natDegree (by omega) (factor dist r (eq ▸ dvd_mul_left R Q))
    refine ⟨s+t,fun x hx => (Multiset.mem_add.mp hx).elim (hs x) (ht x),?_⟩
    rw [Multiset.prod_add,es,et,← map_mul,eq]

/-- Use one linear coordinate change for the whole factorization.
Since the product has finite vertical order, every factor does too. -/
lemma compare (L : CylinderRing n ≃+* CylinderRing n)
    (s : Multiset (CylinderRing n)) (irr : ∀ x ∈ s, Irreducible x)
    (reg : restriction n (L s.prod) ≠ 0) :
    ∃ (k : ℕ) (polys : Multiset (BaseRing n)[X]),
      DistinguishedGerm k polys.prod ∧ (∀ Q ∈ polys, Irreducible Q) ∧
      Associated (L s.prod) (evaluate n polys.prod) ∧
      Multiset.Rel Associated s (polys.map (fun Q => L.symm (evaluate n Q))) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨0,0,?_,by simp,by simp,by simp⟩
    simp [DistinguishedGerm,definition_6_2_2_germ]
  | @cons x s ih =>
    rw [Multiset.prod_cons,map_mul,map_mul] at reg
    obtain ⟨i,Q,d,assoc⟩ := prepare (L x) (left_ne_zero_of_mul reg)
    obtain ⟨j,tail,t,all,prod,rel⟩ := ih
      (fun y hy => irr y (Multiset.mem_cons_of_mem hy)) (right_ne_zero_of_mul reg)
    have head := polynomialIrreducible d (assoc.irreducible
      ((MulEquiv.irreducible_iff L).mpr (irr x (Multiset.mem_cons_self _ _))))
    refine ⟨i+j,Q ::ₘ tail,?_,?_,?_,?_⟩
    · rw [Multiset.prod_cons]
      exact product d t
    · intro P hp
      rcases Multiset.mem_cons.mp hp with rfl | mem
      · exact head
      · exact all P mem
    · rw [Multiset.prod_cons,Multiset.prod_cons,map_mul,map_mul]
      exact assoc.mul_mul prod
    · rw [Multiset.map_cons]
      exact .cons (by simpa using assoc.map L.symm) rel

lemma unique [IsDomain (BaseRing n)] [UniqueFactorizationMonoid (BaseRing n)]
    (s t : Multiset (CylinderRing n))
    (hs : ∀ x ∈ s, Irreducible x) (ht : ∀ x ∈ t, Irreducible x)
    (assoc : Associated s.prod t.prod) : Multiset.Rel Associated s t := by
  letI := domain n
  have nz : s.prod ≠ 0 := by
    intro zero
    exact (hs 0 (Multiset.prod_eq_zero_iff.mp zero)).ne_zero rfl
  obtain ⟨L,reg⟩ := direction nz
  have reg' : restriction n (L t.prod) ≠ 0 := by
    obtain ⟨u,eq⟩ := assoc.symm.dvd
    intro bad
    apply reg
    rw [eq,map_mul,map_mul,bad,zero_mul]
  obtain ⟨_,P,p,ip,ap,rp⟩ := compare L s hs reg
  obtain ⟨_,Q,q,iq,aq,rq⟩ := compare L t ht reg'
  have same := ap.symm.trans ((assoc.map L).trans aq)
  have polynomials := associated_of_dvd_dvd (reflect p Q.prod same.dvd)
    (reflect q P.prod same.symm.dvd)
  have matchFactors := UniqueFactorizationMonoid.factors_unique ip iq polynomials
  have middle : Multiset.Rel Associated (P.map (fun A => L.symm (evaluate n A)))
      (Q.map (fun B => L.symm (evaluate n B))) := by
    rw [Multiset.rel_map_left,Multiset.rel_map_right]
    exact matchFactors.mono fun _ _ _ _ h => (h.map (evaluate n)).map L.symm
  have back : Multiset.Rel Associated (Q.map (fun B => L.symm (evaluate n B))) t :=
    Multiset.rel_flip.mp (rq.mono fun _ _ _ _ h => h.symm)
  exact Multiset.Rel.trans _ (Multiset.Rel.trans _ rp middle) back

lemma cylinder [IsDomain (BaseRing n)] [UniqueFactorizationMonoid (BaseRing n)] :
    UniqueFactorizationMonoid (CylinderRing n) := by
  letI := domain n
  apply UniqueFactorizationMonoid.of_existsUnique_irreducible_factors _ unique
  intro g ng
  obtain ⟨L,reg⟩ := direction ng
  obtain ⟨k,P,d,assoc⟩ := prepare (L g) reg
  obtain ⟨s,hs,prod⟩ := existence d
  refine ⟨s.map L.symm,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    exact (MulEquiv.irreducible_iff L.symm).mpr (hs y hy)
  · rw [← map_multiset_prod,prod]
    simpa using assoc.symm.map L.symm

lemma atOrigin (n : ℕ) : UniqueFactorizationMonoid (BaseRing n) := by
  induction n with
  | zero =>
    let C : ℂ →+* BaseRing 0 :=
      { toFun := fun a => germ 0 (fun _ => a) (Eventually.of_forall fun _ => differentiableAt_const _)
        map_zero' := Subtype.ext rfl
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl }
    have inj : Injective C := fun a b h => congrArg (atPoint 0) h
    have sur : Surjective C := by
      intro a
      obtain ⟨f,d,rfl⟩ := represent a
      exact ⟨f 0,Subtype.ext (show (fun _ => f 0) =ᶠ[𝓝 (0 : Space 0)] f from
        Eventually.of_forall fun x => congrArg f (Subsingleton.elim 0 x)).germ_eq⟩
    exact (RingEquiv.ofBijective C ⟨inj,sur⟩).toMulEquiv.uniqueFactorizationMonoid inferInstance
  | succ n ih =>
    letI := exercise_6_1_3_a (0 : Space n)
    letI := ih
    exact (flatten n).toMulEquiv.uniqueFactorizationMonoid cylinder

end Factoriality

/-- Translate to the origin and induct on the number of variables.
The induction step compares the two prepared factorizations in the
polynomial ring over the smaller local ring. -/
theorem theorem_6_4_2 (p : Space n) : IsDomain (O p) ∧ UniqueFactorizationMonoid (O p) := by
  let L : BaseRing n ≃+* O p := exercise_6_4_3 (fun x => x-p) (fun x => x+p)
    (by simpa using (show Continuous (fun x : Space n => x-p) by fun_prop).tendsto p)
    (by simpa using (show Continuous (fun x : Space n => x+p) by fun_prop).tendsto 0)
    (Eventually.of_forall fun _ => by fun_prop) (Eventually.of_forall fun _ => by fun_prop)
    (Eventually.of_forall fun _ => add_sub_cancel_right _ _)
    (Eventually.of_forall fun _ => sub_add_cancel _ _)
  exact ⟨exercise_6_1_3_a p,L.toMulEquiv.uniqueFactorizationMonoid (Factoriality.atOrigin n)⟩

abbrev HolomorphicLocalRingFactorial := @theorem_6_4_2

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
