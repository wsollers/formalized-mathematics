import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.ComponentFactor
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.PatchAgreement

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 SheetSelection Polynomial
open scoped Topology
variable {n k m : ℕ} {U : Set (Space n)} {D : Set ℂ} {Y : Set (Space (n+1))}
    {P : Space n → ℂ[X]} {Δ : Space n → ℂ}

namespace ComponentRecovery

lemma cylinder (u : Chapter00.Domain U) (d : Chapter00.Domain D) :
    Chapter00.Domain (tube U D) := by
  refine ⟨openTube u.1 d.1,?_⟩
  have h := (u.2.prod d.2).image _ ComponentFactor.combine_continuous.continuousOn
  convert! h using 1
  ext z
  constructor
  · intro hz
    exact ⟨(base z,z 0),hz,ComponentFactor.join_base z⟩
  · rintro ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    exact ⟨by simpa only [show base (Fin.cons t x) = x from project (fun _ => t) x] using hx,ht⟩

lemma exceptional (u : Chapter00.Domain U) (d : Chapter00.Domain D)
    (g : DifferentiableOn ℂ Δ U) (ne : ¬ EqOn Δ 0 U)
    (hit : ∃ z ∈ tube U D, Δ (base z) = 0) :
    let Z := {z ∈ tube U D | Δ (base z) = 0}
    Subvariety (tube U D) Z ∧ p186_l39 Z n := by
  intro Z
  have hol : DifferentiableOn ℂ (Δ ∘ base) (tube U D) :=
    g.comp base.differentiable.differentiableOn (fun _ h => h.1)
  obtain ⟨variety,_,dense,parts⟩ := theorem_6_5_9 (cylinder u d) hol
  obtain ⟨p,hp,zero⟩ := hit
  obtain ⟨q,reg⟩ := closure_nonempty_iff.mp (show (closure (Reg Z)).Nonempty from
    ⟨p,dense ⟨hp,zero⟩⟩)
  refine ⟨variety,?_⟩
  rcases parts with empty | ⟨_,pure⟩ | all
  · exact (Set.notMem_empty p (empty ▸ (show p ∈ Z from ⟨hp,zero⟩))).elim
  · refine ⟨⟨q,pure q reg⟩,?_⟩
    rintro j ⟨z,h⟩
    exact (exercise_6_5_6 h (pure z ⟨_,h⟩)).le
  · apply False.elim
    apply ne
    intro x hx
    let z := SheetSelection.graph (fun _ : Space n => p 0) x
    have mem : z ∈ Z := all.symm.subset (show z ∈ tube U D from ⟨by simpa [z] using hx,hp.2⟩)
    simpa [z] using mem.2


/-- An open piece of the regular locus lying over the discriminant
would agree with its cylinder near some point. Varying the vertical
entry would then give infinitely many roots of a fixed monic polynomial. -/
lemma awayDense (u : Chapter00.Domain U) (d : Chapter00.Domain D)
    (g : DifferentiableOn ℂ Δ U) (ne : ¬ EqOn Δ 0 U)
    (poly : WeierstrassPolynomial U m P)
    (variety : Subvariety (tube U D) Y) (pure : p186_l44 Y n)
    (cut : ∀ z ∈ Y, (P (base z)).eval (z 0) = 0) :
    Y ⊆ closure (Y ∩ tube (regularSet U Δ) D) := by
  intro p hp
  apply _root_.mem_closure_iff.mpr
  intro W opened member
  by_contra empty
  let M := Reg Y ∩ W
  let Z := {z ∈ tube U D | Δ (base z) = 0}
  have sub : M ⊆ Z := by
    rintro z ⟨⟨k,h⟩,hz⟩
    have t := variety.2.1 h.1
    exact ⟨t,Classical.byContradiction fun nz => empty ⟨z,hz,h.1,⟨t.1,nz⟩,t.2⟩⟩
  obtain ⟨q,hq,reg⟩ := _root_.mem_closure_iff.mp
    (regular_accumulates (variety.2.2 _ (variety.2.1 hp)) hp) _ opened member
  have qM : q ∈ M := ⟨reg,hq⟩
  have manifold : p185_l12 M n := by
    intro z hz
    have chart := pure z hz.1
    apply graph_germ _ chart
    filter_upwards [p185_l17 chart,opened.mem_nhds hz.2] with w nearby inW
    apply propext
    constructor
    · exact fun hw => ⟨⟨n,nearby hw⟩,inW⟩
    · rintro ⟨⟨_,c⟩,_⟩
      exact c.1
  obtain ⟨analytic,dim⟩ := exceptional u d g ne ⟨q,sub qM⟩
  obtain ⟨O,_,dense,agree⟩ := exercise_6_6_4 analytic dim sub manifold
  obtain ⟨z,zm⟩ := closure_nonempty_iff.mp (show (closure (M ∩ O)).Nonempty from ⟨q,dense qM⟩)
  have rz : z ∈ Reg Z := Eq.mp (agree z zm).self_of_nhds zm.1
  obtain ⟨l,chart⟩ := rz
  let line := fun t : ℂ => (Fin.cons t (base z) : Space (n+1))
  have lim : Tendsto line (𝓝 (z 0)) (𝓝 z) := by
    have cont : Continuous line :=
      ComponentFactor.combine_continuous.comp (continuous_const.prodMk continuous_id)
    simpa only [show line (z 0) = z from ComponentFactor.join_base z] using
      cont.continuousAt (x := z 0) |>.tendsto
  have fixed (t : ℂ) : base (line t) = base z := project (fun _ => t) _
  have mon := (poly.2.2.1 _ (sub zm.1).1.1).1
  have infinitelyMany : (↑(P (base z)).roots.toFinset : Set ℂ) ∈ 𝓝 (z 0) := by
    filter_upwards [lim.eventually (agree z zm),lim.eventually (p185_l17 chart),
      d.1.mem_nhds (sub zm.1).1.2] with t eq near inD
    have inZ : line t ∈ Z := ⟨⟨(fixed t).symm ▸ (sub zm.1).1.1,inD⟩,by
      rw [fixed]; exact (sub zm.1).2⟩
    have inM : line t ∈ M := Eq.mpr eq (show line t ∈ Reg Z from ⟨l,near inZ⟩)
    obtain ⟨_,h⟩ := inM.1
    have root := cut _ h.1
    rw [fixed] at root
    exact Multiset.mem_toFinset.mpr ((mem_roots mon.ne_zero).mpr root)
  exact (infinite_of_mem_nhds _ infinitelyMany) (Finset.finite_toSet _)


def pieces (H : Set (Space (n+1))) := connectedComponentIn H '' H

lemma cover (H : Set (Space (n+1))) : H = ⋃ i : pieces H, i.val := by
  ext z
  constructor
  · intro hz
    exact mem_iUnion.mpr ⟨⟨_,mem_image_of_mem _ hz⟩,mem_connectedComponentIn hz⟩
  · intro hz
    obtain ⟨⟨S,p,hp,rfl⟩,m⟩ := mem_iUnion.mp hz
    exact connectedComponentIn_subset _ _ m

lemma countPieces {H : Set (Space (n+1))} {x : Space n} (hx : x ∈ U)
    (poly : WeierstrassPolynomial U m P)
    (cut : ∀ z ∈ H, (P (base z)).eval (z 0) = 0)
    (hit : ∀ S ∈ pieces H, (values S x).Nonempty) :
    (pieces H).Finite ∧ (pieces H).ncard ≤ m := by
  classical
  let roots := (P x).roots.toFinset
  let point := fun t : ℂ => (Fin.cons t x : Space (n+1))
  let component := fun t => connectedComponentIn H (point t)
  obtain ⟨monic,degree⟩ := poly.2.2.1 x hx
  have sub : pieces H ⊆ component '' (roots : Set ℂ) := by
    rintro S hS
    obtain ⟨t,ht⟩ := hit S hS
    obtain ⟨p,_,rfl⟩ := hS
    have mem : point t ∈ connectedComponentIn H p := ht
    have root := cut (point t) (connectedComponentIn_subset _ _ mem)
    rw [show base (point t) = x from project (fun _ => t) x] at root
    exact ⟨t,Multiset.mem_toFinset.mpr ((mem_roots monic.ne_zero).mpr root),
      (connectedComponentIn_eq mem).symm⟩
  have finite := roots.finite_toSet.image component
  refine ⟨finite.subset sub,(ncard_le_ncard sub finite).trans ?_⟩
  apply (ncard_image_le (s := (roots : Set ℂ)) (f := component) roots.finite_toSet).trans
  rw [ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq degree)

end ComponentRecovery
open ComponentRecovery


/-- The finite product in Theorem 6.6.1. Components are indexed
without repetition, and the product defines the entire hypersurface
in the adapted cylinder, including the exceptional fibers. -/
theorem p188_l54 (u : Chapter00.Domain U) (d : Chapter00.Domain D)
    (bounded : Bornology.IsBounded D) (poly : WeierstrassPolynomial U m P)
    (variety : Subvariety (tube U D) Y) (pure : p186_l44 Y n)
    (cut : ∀ z ∈ Y, (P (base z)).eval (z 0) = 0)
    (discr : p178_l09 U D (fun z => (P z.1).eval z.2) k Δ) :
    let B := regularSet U Δ
    let H := Y ∩ tube B D
    Y ⊆ closure H ∧ ∃ r ≤ m, ∃ (S : Fin r → Set (Space (n+1)))
      (Q : Fin r → Space n → ℂ[X]) (degree : Fin r → ℕ),
      Function.Injective S ∧ range S = pieces H ∧
      (∀ i, 0 < degree i ∧ WeierstrassPolynomial U (degree i) (Q i) ∧
        (∀ x ∈ B, (Q i x).roots.Nodup ∧
          ∀ t : ℂ, (Q i x).eval t = 0 ↔ (Fin.cons t x : Space (n+1)) ∈ S i) ∧
        ∀ z ∈ tube U D, (Q i (base z)).eval (z 0) = 0 ↔ z ∈ closure (S i)) ∧
      DifferentiableOn ℂ (fun z => ∏ i, (Q i (base z)).eval (z 0)) (tube U D) ∧
      ∀ z ∈ tube U D, (∏ i, (Q i (base z)).eval (z 0)) = 0 ↔ z ∈ Y := by
  classical
  intro B H
  have dense := awayDense u d discr.1 discr.2.1 poly variety pure cut
  have order (S) (mem : S ∈ pieces H) :
      ∃ l, 0 < l ∧ ComponentFactor.orders S B l := by
    obtain ⟨p,member,rfl⟩ := mem
    obtain ⟨_,l,⟨pos,ord⟩,_⟩ := p188_l23 variety pure u d.1 Subset.rfl (weier_diff poly D)
      (fun z _ hz => cut z hz) discr member
    exact ⟨l,pos,fun x hx => (ord x hx).2⟩
  have nonempty : B.Nonempty := by
    by_contra e
    exact discr.2.1 fun x hx => Classical.byContradiction fun nz => e ⟨x,hx,nz⟩
  obtain ⟨x,hx⟩ := nonempty
  have hit (S) (mem : S ∈ pieces H) : (values S x).Nonempty := by
    obtain ⟨l,pos,ord⟩ := order S mem
    obtain ⟨a,_,e⟩ := ComponentFactor.orderAt ord hx
    rw [e]
    exact ⟨_,mem_range_self (⟨0,pos⟩ : Fin l)⟩
  obtain ⟨finite,bound⟩ := countPieces hx.1 poly (fun z hz => cut z hz.1) hit
  letI := finite.fintype
  let r := (pieces H).ncard
  let e : Fin r ≃ pieces H := (Fintype.equivFinOfCardEq (fintypeCard_eq_ncard _)).symm
  let S (i : Fin r) := (e i).val
  have inside (i) : S i ⊆ H := by
    obtain ⟨p,_,eq⟩ := (e i).property
    exact eq.symm.subset.trans (connectedComponentIn_subset H p)
  have rangeS : range S = pieces H := by
    refine Subset.antisymm (range_subset_iff.mpr fun i => (e i).property) ?_
    intro A hA
    obtain ⟨j,hj⟩ := e.surjective ⟨A,hA⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  choose degree pos ord using fun i => order (S i) (e i).property
  choose Q dist simple part using fun i => p188_l32 u discr.1 discr.2.1 bounded poly
    (fun _ h => (inside i h).2) (fun z h => cut z (inside i h).1) (ord i)
  refine ⟨dense,r,bound,S,Q,degree,fun _ _ h => e.injective (Subtype.ext h),rangeS,
    fun i => ⟨pos i,dist i,fun y hy => ⟨(simple i y hy).1,(simple i y hy).2.2⟩,part i⟩,?_,?_⟩
  · suffices diff : ∀ s : Finset (Fin r), DifferentiableOn ℂ
        (fun z => ∏ i ∈ s, (Q i (base z)).eval (z 0)) (tube U D) from diff Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiableOn_const _
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      apply DifferentiableOn.mul _ ih
      exact (weier_diff (dist i) D).comp
        (base.differentiable.prodMk (differentiable_apply 0)).differentiableOn fun _ h => h
  · intro z hz
    rw [Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨i,_,zero⟩
      exact p183_l15 variety ⟨hz,closure_mono ((inside i).trans inter_subset_left)
        ((part i z hz).mp zero)⟩
    · intro member
      have union : H = ⋃ i, S i := by
        rw [cover H]
        symm
        apply iUnion_congr_of_surjective e e.surjective
        intro i
        rfl
      have mem := dense member
      change z ∈ closure H at mem
      rw [union,closure_iUnion_of_finite] at mem
      obtain ⟨i,hi⟩ := mem_iUnion.mp mem
      exact ⟨i,Finset.mem_univ i,(part i z hz).mpr hi⟩
abbrev FiniteComponentProduct := @p188_l54


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
