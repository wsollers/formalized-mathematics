import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.ConnectedSheets
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.ReducedProduct

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 SheetSelection ComponentRecovery Polynomial Metric
open scoped Topology
variable {n k m : ℕ} {U : Set (Space n)} {D : Set ℂ} {Y : Set (Space (n+1))}
    {P : Space n → ℂ[X]} {Δ : Space n → ℂ}

namespace SheetMultiplicity

def multiplicity (P : Space n → ℂ[X]) (z : Space (n+1)) :=
  (P (base z)).rootMultiplicity (z 0)

/-- A root tube contains a holomorphic unit times a fixed power
of the displacement from its unique sheet. -/
lemma constantNear (poly : WeierstrassPolynomial U m P) (d : IsOpen D)
    (discr : p178_l09 U D (fun z => (P z.1).eval z.2) k Δ) {p : Space (n+1)}
    (hp : p ∈ tube (regularSet U Δ) D) (root : (P (base p)).eval (p 0) = 0) :
    ∃ j : ℕ, 0 < j ∧ ∀ᶠ z in 𝓝 p, (P (base z)).eval (z 0) = 0 → multiplicity P z = j := by
  let B := regularSet U Δ
  have op := (discr.1.continuousOn.isOpen_inter_preimage poly.1
    (isClosed_singleton (x := (0:ℂ))).isOpen_compl)
  have diff := (weier_diff poly D).mono (Set.prod_mono (show B ⊆ U from inter_subset_left) Subset.rfl)
  obtain ⟨V,T,α,l,g,v,a,_,_,roots,data⟩ := exercise_6_3_2 (m := k) op d diff hp.1
    (fun x hx => ⟨(discr.2.2 x hx.1).1,(discr.2.2 x hx.1).2.1 hx.2⟩)
  obtain ⟨i,e⟩ := (roots _ a).subset (show p 0 ∈ p176_l46 D
    (fun t => (P (base p)).eval t) from ⟨hp.2,root⟩)
  obtain ⟨opened,_,inside,_,pos,formula⟩ := data i
  refine ⟨l i,pos,?_⟩
  have inTube : p ∈ tube V (T i) := ⟨a,e ▸ inside a⟩
  filter_upwards [(openTube v.1 opened).mem_nhds inTube,
    base.continuous.continuousAt.preimage_mem_nhds (poly.1.mem_nhds hp.1.1)] with z hz inU
  intro zero
  obtain ⟨_,unit,eq⟩ := formula _ hz.1 _ hz.2
  have label : z 0 = α i (base z) :=
    sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (eq.symm.trans zero)).resolve_left unit))
  let G := fun t => g i (base z,t)
  have hol : DifferentiableOn ℂ G (T i) := fun t ht =>
    ((formula _ hz.1 t ht).1.comp t
      (show DifferentiableAt ℂ (fun w => (base z,w)) t by fun_prop)).differentiableWithinAt
  have order : analyticOrderAt (fun t => (P (base z)).eval t) (z 0) = l i := by
    apply ((P (base z)).differentiable.analyticAt _).analyticOrderAt_eq_natCast.mpr
    refine ⟨G,hol.analyticAt (opened.mem_nhds hz.2),unit,?_⟩
    filter_upwards [opened.mem_nhds hz.2] with t ht
    simpa [G,smul_eq_mul,mul_comm,label] using (formula _ hz.1 _ ht).2.2
  rw [p171_l30 _ (poly.2.2.1 _ inU).1.ne_zero] at order
  exact_mod_cast order


lemma component (poly : WeierstrassPolynomial U m P) (d : IsOpen D)
    (discr : p178_l09 U D (fun z => (P z.1).eval z.2) k Δ)
    {S : Set (Space (n+1))} (connected : IsConnected S)
    (inside : S ⊆ tube (regularSet U Δ) D)
    (zero : ∀ z ∈ S, (P (base z)).eval (z 0) = 0) :
    ∃ j : ℕ, 0 < j ∧ ∀ z ∈ S, multiplicity P z = j := by
  have cont : ContinuousOn (multiplicity P) S := by
    intro p hp
    obtain ⟨l,_,near⟩ := constantNear poly d discr (inside hp) (zero p hp)
    have localEq : multiplicity P =ᶠ[𝓝[S] p] (fun _ => l) := by
      filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z good hz
      exact good (zero z hz)
    exact continuousWithinAt_const.congr_of_eventuallyEq localEq (near.self_of_nhds (zero p hp))
  obtain ⟨p,hp⟩ := connected.nonempty
  obtain ⟨l,pos,near⟩ := constantNear poly d discr (inside hp) (zero p hp)
  exact ⟨l,pos,fun z hz => (connected.isPreconnected.constant cont hz hp).trans
    (near.self_of_nhds (zero p hp))⟩

/-- Compare root multisets on a fiber. Exactly one component
contributes at each root, with its constant sheet multiplicity. -/
lemma weighted {r : ℕ} {A : ℂ[X]} (mon : A.Monic)
    (R : Fin r → ℂ[X]) (j : Fin r → ℕ)
    (monic : ∀ i, (R i).Monic) (simple : ∀ i, (R i).roots.Nodup)
    (unique : ∀ t i l, (R i).eval t = 0 → (R l).eval t = 0 → i = l)
    (cover : ∀ t, A.eval t = 0 ↔ ∃ i, (R i).eval t = 0)
    (mult : ∀ t i, (R i).eval t = 0 → A.rootMultiplicity t = j i) :
    A = ∏ i, R i ^ j i := by
  classical
  have allMonic : (∏ i, R i ^ j i).Monic :=
    monic_prod_of_monic _ _ fun i _ => (monic i).pow _
  apply exercise_6_2_6 mon allMonic
  ext t
  rw [count_roots,roots_prod _ _ allMonic.ne_zero,Multiset.count_bind]
  change A.rootMultiplicity t = ∑ i, (R i ^ j i).roots.count t
  simp only [roots_pow,Multiset.count_nsmul]
  have miss (i) (h : (R i).eval t ≠ 0) : (R i).roots.count t = 0 :=
    Multiset.count_eq_zero.mpr (fun mem => h (isRoot_of_mem_roots mem))
  by_cases root : A.eval t = 0
  · obtain ⟨i,hi⟩ := (cover t).mp root
    rw [Finset.sum_eq_single i,mult t i hi,
      Multiset.count_eq_one_of_mem (simple i) ((mem_roots (monic i).ne_zero).mpr hi),mul_one]
    · intro l _ ne
      rw [miss l (fun hl => ne (unique _ l i hl hi)),mul_zero]
    · simp
  · have none (i) := miss i (fun hi => root ((cover t).mpr ⟨i,hi⟩))
    rw [← count_roots,Multiset.count_eq_zero.mpr (fun mem => root (isRoot_of_mem_roots mem))]
    simp [none]


def locus (U : Set (Space n)) (D : Set ℂ) (P : Space n → ℂ[X]) :=
  {z ∈ tube U D | (P (base z)).eval (z 0) = 0}

lemma regularLocus (u : Chapter00.Domain U) (d : Chapter00.Domain D)
    (poly : WeierstrassPolynomial U m P) : Hypervariety (tube U D) (locus U D P) := by
  let f := fun z : Space (n+1) => (P (base z)).eval (z 0)
  have diff : DifferentiableOn ℂ f (tube U D) :=
    (weier_diff poly D).comp
      (base.differentiable.prodMk (differentiable_apply 0)).differentiableOn fun _ h => h
  obtain ⟨analytic,_,_,parts⟩ := theorem_6_5_9 (cylinder u d) diff
  refine ⟨analytic,?_⟩
  change locus U D P = ∅ ∨ ((locus U D P).Nonempty ∧ p186_l44 (locus U D P) n) ∨
    locus U D P = tube U D at parts
  rcases parts with empty | ⟨_,dim⟩ | all
  · rintro z ⟨_,h⟩
    exact (Set.notMem_empty z (empty.subset h.1)).elim
  · exact dim
  · exfalso
    obtain ⟨x,hx⟩ := u.2.nonempty
    obtain ⟨w,hw⟩ := d.2.nonempty
    have mon := (poly.2.2.1 x hx).1
    apply infinite_of_mem_nhds w (d.1.mem_nhds hw)
    apply (P x).roots.toFinset.finite_toSet.subset
    intro t ht
    let z := SheetSelection.graph (fun _ => t) x
    have hz : z ∈ locus U D P := all.symm.subset ⟨by simpa [z] using hx,ht⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots mon.ne_zero).mpr (by simpa [IsRoot,z] using hz.2))

lemma factorConnected {S : Set (Space (n+1))} {Q : Space n → ℂ[X]}
    (u : Chapter00.Domain U) (d : Chapter00.Domain D)
    (poly : WeierstrassPolynomial U m P)
    (discr : p178_l09 U D (fun z => (P z.1).eval z.2) k Δ)
    (piece : S ∈ pieces (locus U D P ∩ tube (regularSet U Δ) D))
    (part : ∀ z ∈ tube U D, (Q (base z)).eval (z 0) = 0 ↔ z ∈ closure S) :
    IsConnected (Reg (locus U D Q)) := by
  obtain ⟨analytic,pure⟩ := regularLocus u d poly
  obtain ⟨p,hp,eq⟩ := piece
  have conn : IsConnected S := eq ▸ isConnected_connectedComponentIn_iff.mpr hp
  have inside : S ⊆ locus U D P :=
    eq.symm.subset.trans ((connectedComponentIn_subset _ _).trans inter_subset_left)
  have dense : locus U D Q ⊆ closure S := fun z hz => (part z hz.1).mp hz.2
  have sub : S ⊆ locus U D Q := fun z hz => ⟨(inside hz).1,
    (part z (inside hz).1).mpr (subset_closure hz)⟩
  have included : locus U D Q ⊆ locus U D P :=
    fun _ h => p183_l15 analytic ⟨h.1,closure_mono inside (dense h)⟩
  have regular := (p188_l23 analytic pure u d.1 Subset.rfl (weier_diff poly D)
    (fun _ _ hz => hz.2) discr hp).1
  have op := openTube (p041_l37 u (of_joint u.1 discr.1) discr.2.1).1 d.1
  exact (ConnectedSheets.connectedClosure conn
    (fun _ hz => ConnectedSheets.localComponent op (eq.symm.subset hz)
      (regular (eq.symm.subset hz)) (eq.subset.trans sub) included) dense).2


lemma factorization (u : Chapter00.Domain U) (d : Chapter00.Domain D)
    (bounded : Bornology.IsBounded D) (poly : WeierstrassPolynomial U m P)
    (confined : ∀ x ∈ U, ∀ t ∈ (P x).roots, t ∈ D)
    (discr : p178_l09 U D (fun z => (P z.1).eval z.2) k Δ) :
    ∃ r : ℕ, ∃ (R : Fin r → Space n → ℂ[X]) (degree j : Fin r → ℕ),
      (∀ i, 0 < degree i ∧ 0 < j i ∧ WeierstrassPolynomial U (degree i) (R i) ∧
        IsConnected (Reg (locus U D (R i))) ∧
        ∀ x ∈ regularSet U Δ, (R i x).roots.Nodup) ∧
      ∀ x ∈ U, P x = ∏ i, R i x ^ j i := by
  classical
  obtain ⟨analytic,pure⟩ := regularLocus u d poly
  obtain ⟨_,r,_,S,R,degree,inj,all,factors,_,_⟩ := p188_l54 u d bounded poly
    analytic pure (fun _ hz => hz.2) discr
  let B := regularSet U Δ
  let H := locus U D P ∩ tube B D
  have piece (i) : S i ∈ pieces H := all.subset (mem_range_self i)
  have inside (i) : S i ⊆ H := by
    obtain ⟨p,_,e⟩ := piece i
    exact e.symm.subset.trans (connectedComponentIn_subset H p)
  have present (i) {z} (hz : z ∈ S i) : S i = connectedComponentIn H z := by
    obtain ⟨p,_,e⟩ := piece i
    exact e.symm.trans (connectedComponentIn_eq (e.symm.subset hz))
  have conn (i) : IsConnected (S i) := by
    obtain ⟨p,hp,e⟩ := piece i
    exact e ▸ isConnected_connectedComponentIn_iff.mpr hp
  choose j pos mult using fun i => component poly d.1 discr (conn i)
    (fun _ h => (inside i h).2) (fun _ h => (inside i h).1.2)
  have dist (i) := (factors i).2.1
  refine ⟨r,R,degree,j,fun i => ⟨(factors i).1,pos i,dist i,
    factorConnected u d poly discr (piece i) (factors i).2.2.2,
    fun _ hx => ((factors i).2.2.1 _ hx).1⟩,?_⟩
  have generic (x) (hx : x ∈ B) : P x = ∏ i, R i x ^ j i := by
    have mon := (poly.2.2.1 x hx.1).1
    let point := fun t : ℂ => (Fin.cons t x : Space (n+1))
    have proj (t) : base (point t) = x := project (fun _ => t) x
    have root (i t) : (R i x).eval t = 0 ↔ point t ∈ S i := ((factors i).2.2.1 _ hx).2 t
    refine weighted mon (fun i => R i x) j (fun i => ((dist i).2.2.1 _ hx.1).1)
      (fun i => ((factors i).2.2.1 _ hx).1) ?_ ?_ ?_
    · intro t i l a b
      exact inj ((present i ((root i t).mp a)).trans (present l ((root l t).mp b)).symm)
    · intro t
      constructor
      · intro zero
        have inD := confined x hx.1 t ((mem_roots mon.ne_zero).mpr zero)
        have mem : point t ∈ H :=
          ⟨⟨⟨(proj t).symm ▸ hx.1,inD⟩,by rw [proj]; exact zero⟩,⟨(proj t).symm ▸ hx,inD⟩⟩
        obtain ⟨i,e⟩ := all.symm.subset (show connectedComponentIn H (point t) ∈ pieces H from
          mem_image_of_mem _ mem)
        exact ⟨i,(root i t).mpr (e.symm.subset (mem_connectedComponentIn mem))⟩
      · rintro ⟨i,a⟩
        have zero := (inside i ((root i t).mp a)).1.2
        rw [proj] at zero
        exact zero
    · intro t i a
      have count := mult i _ ((root i t).mp a)
      rw [multiplicity,proj] at count
      exact count
  intro x hx
  apply Polynomial.funext
  intro t
  rw [eval_prod]
  have cont {l} {Q : Space n → ℂ[X]} (q : WeierstrassPolynomial U l Q) :
      ContinuousAt (fun y => (Q y).eval t) x :=
    ((weier_diff q univ).continuousOn.continuousAt ((u.1.prod isOpen_univ).mem_nhds
      (show (x,t) ∈ U ×ˢ univ from ⟨hx,trivial⟩))).comp (f := fun y => (y,t))
        (continuousAt_id.prodMk_nhds continuousAt_const)
  have rhs : ContinuousAt (fun y => ∏ i, (R i y ^ j i).eval t) x := by
    simp only [eval_pow]
    suffices all : ∀ s : Finset (Fin r), ContinuousAt
        (fun y => ∏ i ∈ s, (R i y).eval t ^ j i) x from all Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact continuousAt_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((cont (dist i)).pow _).mul ih
  by_contra ne
  have dense := (p041_l37 u (of_joint u.1 discr.1) discr.2.1).2
  obtain ⟨y,bad,hy⟩ := mem_closure_iff_nhds.mp (dense hx) _
    (((cont poly).prodMk_nhds rhs).eventually (isClosed_diagonal.isOpen_compl.eventually_mem ne))
  exact bad (by rw [generic y hy,eval_prod]; rfl)


end SheetMultiplicity

/-- Exercise 6.6.2. The unit case has no factors. For positive
vertical order the exponents come from the connected sheets of the
prepared polynomial off its geometric discriminant. -/
theorem exercise_6_6_2 {f : Space n × ℂ → ℂ}
    (hol : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ f z)
    (order : analyticOrderAt (fun w => f (0,w)) 0 = m) :
    ∃ (U : Set (Space n)) (D : Set ℂ) (B : Set (Space n)) (v : Space n × ℂ → ℂ)
      (r : ℕ) (R : Fin r → Space n → ℂ[X]) (degree j : Fin r → ℕ),
      Chapter00.Domain U ∧ Chapter00.Domain D ∧ 0 ∈ U ∧ 0 ∈ D ∧
      IsOpen B ∧ B ⊆ U ∧ U ⊆ closure B ∧ DifferentiableOn ℂ v (U ×ˢ D) ∧
      (∀ i, 0 < degree i ∧ 0 < j i ∧ WeierstrassPolynomial U (degree i) (R i) ∧
        IsConnected (Reg (SheetMultiplicity.locus U D (R i))) ∧
        ∀ x ∈ B, (R i x).roots.Nodup ∧ (R i x).roots.toFinset.card = degree i) ∧
      ∀ z ∈ U ×ˢ D, v z ≠ 0 ∧ f z = v z * ∏ i, (R i z.1).eval z.2 ^ j i := by
  obtain ⟨s,a,P,v,sp,ap,poly,confined,dv,e⟩ := theorem_6_2_3 hol order
  let U := ball (0:Space n) s
  let D := ball (0:ℂ) a
  have u : Chapter00.Domain U := ⟨isOpen_ball,isConnected_ball sp⟩
  have d : Chapter00.Domain D := ⟨isOpen_ball,isConnected_ball ap⟩
  let F := fun z : Space n × ℂ => (P z.1).eval z.2
  have face : ∀ x ∈ U, ∀ t ∈ frontier D, (x,t) ∉ closure (fiberZeros U D F) := by
    intro x hx t ht
    have off : F (x,t) ≠ 0 := by
      intro zero
      have inside := confined x hx t ((mem_roots (poly.2.2.1 _ hx).1.ne_zero).mpr zero)
      exact (mem_ball.mp inside).ne (mem_sphere.mp (frontier_ball_subset_sphere ht))
    have cont : ContinuousAt F (x,t) := (weier_diff poly univ).continuousOn.continuousAt
      ((u.1.prod isOpen_univ).mem_nhds ⟨hx,trivial⟩)
    exact fun mem => (mem_closure_iff_frequently.mp mem)
      ((cont.eventually_ne off).mono fun _ ne h => ne h.2)
  obtain ⟨k,_,discr⟩ := theorem_6_3_3_corrected u d isBounded_ball (weier_diff poly D) face
  obtain ⟨r,R,degree,j,parts,product⟩ :=
    SheetMultiplicity.factorization u d isBounded_ball poly confined discr
  obtain ⟨op,dense⟩ := p041_l37 u (of_joint u.1 discr.1) discr.2.1
  refine ⟨U,D,_,v,r,R,degree,j,u,d,mem_ball_self sp,mem_ball_self ap,op,
    inter_subset_left,dense,dv,?_,?_⟩
  · intro i
    obtain ⟨pos,exp,dist,conn,nodup⟩ := parts i
    refine ⟨pos,exp,dist,conn,fun x hx => ⟨nodup x hx,?_⟩⟩
    rw [Multiset.toFinset_card_of_nodup (nodup x hx),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,(dist.2.2.1 x hx.1).2]
  · intro z hz
    exact ⟨(e z hz).1,by rw [(e z hz).2,product _ hz.1,eval_prod]; simp only [eval_pow]⟩
abbrev WeierstrassComponentPowers := @exercise_6_6_2


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
