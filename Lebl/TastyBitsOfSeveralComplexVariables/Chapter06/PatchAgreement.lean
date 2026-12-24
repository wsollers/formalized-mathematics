import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.FlatCharts
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Discriminant
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.RegularLocus

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Metric Filter Chapter01
open scoped Topology

variable {n : ℕ} {U : Set (Space n)} {F : Space n × ℂ → ℂ} {R : ℝ}

-- A vertical slice on which the equation is nontrivial supplies a
-- zero-free circle. Shrink the base so that no zeros reach that face.
private lemma isolatedFace (o : IsOpen U) (pos : 0 < R)
    (hol : DifferentiableOn ℂ F (U ×ˢ ball 0 R)) {p : Space n} (hp : p ∈ U)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) (nonzero : F (p,z) ≠ 0) :
    ∃ (B : Set (Space n)) (r : ℝ), Chapter00.Domain B ∧ B ⊆ U ∧
      0 < r ∧ r < R ∧ ∀ x ∈ B, ∀ t ∈ frontier (ball (0 : ℂ) r),
        (x,t) ∉ closure (fiberZeros B (ball 0 r) F) := by
  let f (t : ℂ) := F (p,t)
  have d : DifferentiableOn ℂ f (ball 0 R) :=
    hol.comp (by fun_prop : DifferentiableOn ℂ (fun t : ℂ => (p,t)) _) fun _ ht => ⟨hp,ht⟩
  have a := d.analyticAt (ball_mem_nhds 0 pos)
  have isolated := a.eventually_eq_zero_or_eventually_ne_zero.resolve_left (by
    intro h
    exact nonzero (d.analyticOnNhd isOpen_ball |>.eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (isPreconnected_ball) (mem_ball_self pos) h hz))
  obtain ⟨s,sp,sub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp isolated)
  obtain ⟨r,rp,small⟩ := exists_between (lt_min pos sp)
  have cont (x) (hx : x ∈ U) (w : ℂ) (hw : w ∈ sphere (0 : ℂ) r) : ContinuousAt F (x,w) :=
    (hol.differentiableAt ((o.prod isOpen_ball).mem_nhds (x := (x,w))
      ⟨hx, (mem_sphere.mp hw).trans_lt (lt_min_iff.mp small).1⟩)).continuousAt
  have all : ∀ᶠ x in 𝓝 p, ∀ w ∈ sphere (0 : ℂ) r, F (x,w) ≠ 0 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro w hw
    apply (cont p hp w hw).eventually_ne
    apply sub ((mem_sphere.mp hw).trans_lt (lt_min_iff.mp small).2)
    exact ne_of_mem_sphere hw rp.ne'
  obtain ⟨δ,dp,base⟩ := Metric.mem_nhds_iff.mp ((o.eventually_mem hp).and all)
  refine ⟨ball p δ,r,⟨isOpen_ball,isConnected_ball dp⟩,fun x hx => (base hx).1,
    rp,(lt_min_iff.mp small).1,?_⟩
  intro x hx w hw
  have border := frontier_ball_subset_sphere hw
  have avoids := (cont x (base hx).1 w border).eventually_ne ((base hx).2 w border)
  exact fun h => (mem_closure_iff_frequently.mp h)
    (avoids.mono fun _ ne m => ne m.2)


-- On the complement of the discriminant each zero lies on just one
-- local sheet. The sheet through the zero section must be that section.
private lemma separateSection (o : IsOpen U) (pos : 0 < R)
    (hol : DifferentiableOn ℂ F (U ×ˢ ball 0 R))
    (sectionZero : ∀ x ∈ U, F (x,0) = 0) {p : Space n} (hp : p ∈ U)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) (nonzero : F (p,z) ≠ 0) :
    ∃ x ∈ U, ∀ᶠ y in 𝓝 (x,(0 : ℂ)), F y = 0 → y.2 = 0 := by
  obtain ⟨B,r,base,sub,rp,small,face⟩ := isolatedFace o pos hol hp hz nonzero
  have d := hol.mono (Set.prod_mono sub (ball_subset_ball small.le))
  obtain ⟨m,_,hΔ,notZero,count⟩ := theorem_6_3_3_corrected base
    ⟨isOpen_ball,isConnected_ball rp⟩ isBounded_ball d face
  obtain ⟨openBase,⟨x,hx⟩,_⟩ := (p178_l08 base hΔ notZero).1
  obtain ⟨V,T,α,k,v,domain,mem,inside,_,full,tubes⟩ :=
    exercise_6_3_2 openBase isOpen_ball (d.mono (Set.prod_mono (fun _ h => h.1) Subset.rfl))
      hx (m := m) fun a ha => ⟨(count a ha.1).1,(count a ha.1).2.1 ha.2⟩
  refine ⟨x,sub hx.1,?_⟩
  have includes : (0 : ℂ) ∈ p176_l46 (ball 0 r) (fun w => F (x,w)) :=
    ⟨mem_ball_self rp,sectionZero x (sub hx.1)⟩
  rw [full x mem] at includes
  obtain ⟨i,hit⟩ := includes
  obtain ⟨opened,_,maps,_,power,identity⟩ := tubes i
  have zeroIn : (0 : ℂ) ∈ T i := hit ▸ maps mem
  have unique (a) (ha : a ∈ V) (t) (ht : t ∈ T i) (h : F (a,t) = 0) :
      t = α i a := by
    obtain ⟨_,unit,formula⟩ := identity a ha t ht
    rw [formula] at h
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left unit))
  filter_upwards [(domain.1.prod opened).mem_nhds (x := (x,(0 : ℂ))) ⟨mem,zeroIn⟩] with y hy
  intro zero
  exact (unique _ hy.1 _ hy.2 zero).trans
    (unique _ hy.1 0 zeroIn (sectionZero _ (sub (inside hy.1).1))).symm


variable {M X V : Set (Space (n+1))} {p : Space (n+1)}

private lemma patchCoordinates (chart : GraphAt M p n) :
    ∃ (P : Space (n+1) → Space n × ℂ) (G : Space n × ℂ → Space (n+1)),
      P p = 0 ∧ G 0 = p ∧
      (∀ᶠ z in 𝓝 p, DifferentiableAt ℂ P z ∧ G (P z) = z ∧ (z ∈ M ↔ (P z).2 = 0)) ∧
      ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ G y ∧ P (G y) = y := by
  obtain ⟨A,B,_,center,left,right⟩ := exercise_6_5_8.mp chart
  let L : Space (n+1-n) ≃L[ℂ] ℂ :=
    (LinearEquiv.ofFinrankEq (R := ℂ) (Space (n+1-n)) ℂ (by simp [Space,p013_l04])).toContinuousLinearEquiv
  let E := (ContinuousLinearEquiv.refl ℂ (Space n)).prodCongr L
  have zero : B 0 = p := by rw [← center]; exact left.self_of_nhds.2.1
  refine ⟨E ∘ A,B ∘ E.symm,by simp [center],by simp [zero],?_,?_⟩
  · filter_upwards [left] with z hz
    refine ⟨E.differentiableAt.comp _ hz.1, by simp [hz.2.1], ?_⟩
    change z ∈ M ↔ L (A z).2 = 0
    rw [map_eq_zero_iff L L.injective, hz.2.2]
  · have near : Tendsto E.symm (𝓝 0) (𝓝 0) := by simpa using E.symm.continuous.tendsto 0
    filter_upwards [near.eventually right] with y hy
    exact ⟨hy.1.comp _ E.symm.differentiableAt,by simp [hy.2]⟩

private lemma agreementPoint (variety : Subvariety V X) (dimension : p186_l39 X n)
    (sub : M ⊆ X) (chart : GraphAt M p n) {W : Set (Space (n+1))} (near : W ∈ 𝓝 p) :
    ∃ q ∈ M ∩ W, M =ᶠ[𝓝 q] X := by
  obtain ⟨P,G,center,origin,left,right⟩ := patchCoordinates chart
  obtain ⟨O,S,op,hp,d,eqn⟩ := variety.2.2 p (variety.2.1 (sub chart.1))
  have forward : Tendsto P (𝓝 p) (𝓝 0) := by
    simpa only [center] using left.self_of_nhds.1.continuousAt.tendsto
  have back : Tendsto G (𝓝 0) (𝓝 p) := by
    simpa only [origin] using right.self_of_nhds.1.continuousAt.tendsto
  have good : ∀ᶠ y in 𝓝 (0 : Space n × ℂ), DifferentiableAt ℂ G y ∧ P (G y) = y ∧
      G y ∈ O ∧ G y ∈ W ∧ (G y ∈ M ↔ y.2 = 0) ∧ ContinuousAt P (G y) ∧
      (∀ᶠ z in 𝓝 (G y), G (P z) = z ∧ (z ∈ M ↔ (P z).2 = 0)) := by
    filter_upwards [right,back.eventually left.eventually_nhds,back near,
      back (op.mem_nhds hp)] with y hy l w o
    exact ⟨hy.1,hy.2,o,w,by rw [l.self_of_nhds.2.2,hy.2],l.self_of_nhds.1.continuousAt,
      l.mono fun _ h => h.2⟩
  obtain ⟨s,sp,box⟩ := Metric.mem_nhds_iff.mp good
  let B := ball (0 : Space n) s
  let D := ball (0 : ℂ) s
  have all (y) (hy : y ∈ B ×ˢ D) := box (show y ∈ ball (0 : Space n × ℂ) s from
    (show dist y 0 < s by rw [Prod.dist_eq]; exact max_lt hy.1 hy.2))
  obtain ⟨y,hy,out⟩ : ∃ y ∈ B ×ˢ D, G y ∉ X := by
    by_contra! covers
    have interior : X ∈ 𝓝 p := by
      filter_upwards [left,forward ((isOpen_ball.prod isOpen_ball).mem_nhds
        (show (0 : Space n × ℂ) ∈ B ×ˢ D from ⟨mem_ball_self sp,mem_ball_self sp⟩))]
        with z hz inside
      exact hz.2.1 ▸ covers (P z) inside
    exact Nat.not_succ_le_self n (dimension.2 ⟨p,interior_chart interior⟩)
  obtain ⟨f,hf,nonzero⟩ : ∃ f ∈ S, f (G y) ≠ 0 := by
    by_contra! vanish
    exact out ((eqn _ (all y hy).2.2.1).mpr vanish)
  have hol : DifferentiableOn ℂ (f ∘ G) (B ×ˢ D) :=
    (d f hf).comp (fun z hz => (all z hz).1.differentiableWithinAt) fun z hz =>
      (all z hz).2.2.1
  have zero (x) (hx : x ∈ B) : (f ∘ G) (x,0) = 0 := by
    have h := all (x,0) ⟨hx,mem_ball_self sp⟩
    exact (eqn _ h.2.2.1).mp (sub (h.2.2.2.2.1.mpr rfl)) f hf
  obtain ⟨x,hx,only⟩ := separateSection isOpen_ball sp hol zero hy.1 hy.2 nonzero
  obtain ⟨_,atBase,inO,inW,member,continuous,inv⟩ := all (x,0) ⟨hx,mem_ball_self sp⟩
  refine ⟨G (x,0),⟨member.mpr rfl,inW⟩,?_⟩
  rw [← atBase] at only
  filter_upwards [inv,continuous.eventually only,op.eventually_mem inO] with z hz isolated oz
  apply propext
  exact ⟨fun m => sub m,fun t => hz.2.mpr (isolated (by
    simp only [Function.comp_apply,hz.1]
    exact (eqn z oz).mp t f hf))⟩


/-- Exercise 6.6.4. The agreement holds on a relatively open dense
part of the patch, even if the variety has other components. -/
theorem exercise_6_6_4 (variety : Subvariety V X) (dimension : p186_l39 X n)
    (sub : M ⊆ X) (manifold : p185_l12 M n) :
    ∃ O : Set (Space (n+1)), IsOpen O ∧ M ⊆ closure (M ∩ O) ∧
      ∀ q ∈ M ∩ O, M =ᶠ[𝓝 q] Reg X := by
  let O := {q | M =ᶠ[𝓝 q] X}
  have op : IsOpen O := isOpen_iff_mem_nhds.mpr fun _ h =>
    Eventually.eventually_nhds h
  refine ⟨O,op,?_,?_⟩
  · intro p hp
    apply _root_.mem_closure_iff.mpr
    intro W opened member
    obtain ⟨q,⟨inM,inW⟩,agree⟩ :=
      agreementPoint variety dimension sub (manifold p hp) (opened.mem_nhds member)
    exact ⟨q,inW,inM,agree⟩
  · rintro q ⟨_,hq⟩
    filter_upwards [op.eventually_mem hq] with z hz
    apply propext
    constructor
    · intro m
      exact ⟨n,graph_germ hz (manifold z m)⟩
    · rintro ⟨_,regular⟩
      have e : M =ᶠ[𝓝 z] X := hz
      exact (show z ∈ M ↔ z ∈ X from Iff.of_eq e.self_of_nhds).mpr regular.1
abbrev DenseRegularAgreement := @exercise_6_6_4


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
