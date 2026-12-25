import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.ProjectedGerms

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01
open scoped Topology

namespace SimultaneousPreparation

variable {n k m : ℕ}

/-- Common bounds for the actual variety and the separately prepared
equations. Each point of X satisfies all the equations. A tuple of roots
may still require the other defining equations of X. -/
structure CylinderData (X : Set (Space n)) (p : Space n)
    (L : (Space k × Space m) ≃L[ℂ] Space n)
    (s r : ℝ) (d : Fin m → ℕ) (P : Fin m → Space k → Polynomial ℂ) : Prop where
  basePositive : 0 < s
  fiberPositive : 0 < r
  prepared : ∀ i, 0 < d i ∧ WeierstrassPolynomial (ball 0 s) (d i) (P i)
  rootsInside : ∀ x ∈ ball (0 : Space k) s, ∀ i, ∀ w ∈ (P i x).roots, w ∈ ball (0:ℂ) r
  equations : ∀ x ∈ ball (0 : Space k) s, ∀ t ∈ ball (0 : Space m) r,
    p + L (x,t) ∈ X → ∀ i, (P i x).eval (t i) = 0
  onto : ∀ x ∈ ball (0 : Space k) s, ∃ t ∈ ball (0 : Space m) r, p + L (x,t) ∈ X
  finite : ∀ x ∈ ball (0 : Space k) s, {t ∈ ball (0:Space m) r | p + L (x,t) ∈ X}.Finite
  central : ∀ t ∈ ball (0:Space m) r, p + L (0,t) ∈ X → t = 0

/-- Shrink the vertical ball first, then the base. The bound on all
roots is uniform over the base and the actual fibers are nonempty. -/
lemma commonBox {X : Set (Space n)} {p : Space n} (L : (Space k × Space m) ≃L[ℂ] Space n)
    (dense : p ∈ closure {q | GraphAt X q k})
    (a : EquationsAt 0 {z | p + L z ∈ X}) (center : p ∈ X)
    (iso : ∀ᶠ t in 𝓝 0, p + L (0,t) ∈ X → t = 0)
    {Q : Space k × Space m → Prop} (small : ∀ᶠ y in 𝓝 0, Q y) :
    ∃ s r d P, CylinderData X p L s r d P ∧
      ∀ y ∈ ball (0:Space k) s ×ˢ ball (0:Space m) r, Q y := by
  classical
  let Y := {z | p + L z ∈ X}
  have mem : 0 ∈ Y := by simpa [Y] using center
  obtain ⟨Z,eq,proj,lift⟩ := eliminate a mem iso
  choose V d P pos poly root using fun i : Fin m =>
    scalarPolynomial a mem iso (fun z => z i) (differentiable_apply i) rfl
  have vanish : ∀ᶠ z in 𝓝 0, p + L z ∈ X → ∀ i, (P i z.1).eval (z.2 i) = 0 :=
    (eventually_all.mpr root).mono fun _ h j i => h i j
  have full := fullBase dense L poly vanish eq proj
  obtain ⟨r,rp,box⟩ := Metric.mem_nhds_iff.mp (vanish.and
    (((continuous_snd.tendsto (0:Space k × Space m)).eventually iso).and small))
  have liftSmall := lift (fun z => z.2 ∈ ball 0 r)
    ((continuous_snd.tendsto (0:Space k × Space m)).eventually
      (isOpen_ball.eventually_mem (mem_ball_self rp)))
  have close := eventually_all.mpr fun i =>
    ((poly i).1.eventually_mem (poly i).2.1).and (p170_l18 (poly i) rp)
  obtain ⟨s,sp,sub⟩ := Metric.mem_nhds_iff.mp
    (close.and ((liftSmall.and (eventually_mem_set.mpr full)).and
      (isOpen_ball.eventually_mem (mem_ball_self (x := (0:Space k)) rp))))
  have inside (x) (hx : x ∈ ball (0:Space k) s) (t) (ht : t ∈ ball (0:Space m) r) :=
    box (show (x,t) ∈ ball (0:Space k × Space m) r by
      rw [mem_ball,Prod.dist_eq]; exact max_lt (sub hx).2.2 ht)
  refine ⟨s,r,d,P,?_,fun y i => (inside _ i.1 _ i.2).2.2⟩
  refine ⟨sp,rp,?_,fun x hx i => ((sub hx).1 i).2,
    fun x hx t ht => (inside x hx t ht).1,?_,?_,?_⟩
  · intro i
    have inc : ball (0:Space k) s ⊆ V i := fun _ j => ((sub j).1 i).1
    exact ⟨pos i,isOpen_ball,mem_ball_self sp,fun x j => (poly i).2.2.1 _ (inc j),
      (poly i).2.2.2.1,fun j u => ((poly i).2.2.2.2 j u).mono inc⟩
  · intro x hx
    obtain ⟨t,j,h⟩ := (sub hx).2.1.1 (sub hx).2.1.2
    exact ⟨t,h,j⟩
  · intro x hx
    have fin := Set.Finite.pi' (fun i => (P i x).roots.toFinset.finite_toSet)
    exact fin.subset fun t j i => Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots ((poly i).2.2.1 x ((sub hx).1 i).1).1.ne_zero).mpr
        ((inside x hx t j.1).1 j.2 i))
  exact fun t ht => (inside 0 (mem_ball_self sp) t ht).2.1

/-- The preimage of a dense subset of the base meets every open patch
of the variety. Choose a regular chart in that patch and use the open
subset in its projected image. -/
lemma denseLift {X : Set (Space n)} {p : Space n} {L : (Space k × Space m) ≃L[ℂ] Space n}
    {s r : ℝ} {d : Fin m → ℕ} {P : Fin m → Space k → Polynomial ℂ}
    (h : CylinderData X p L s r d P)
    (a : ∀ y ∈ ball (0:Space k) s ×ˢ ball (0:Space m) r, EquationsAt (p + L y) X)
    (pure : ∀ y ∈ ball (0:Space k) s ×ˢ ball (0:Space m) r,
      p + L y ∈ Reg X → GraphAt X (p + L y) k)
    {D : Set (Space k)} (dense : ball (0:Space k) s ⊆ closure D)
    {q : Space n} (member : q ∈ X)
    (inside : L.symm (q-p) ∈ ball (0:Space k) s ×ˢ ball (0:Space m) r) :
    q ∈ closure {z | GraphAt X z k ∧ L.symm (z-p) ∈
      (ball 0 s ∩ D) ×ˢ ball 0 r} := by
  let C := ball (0:Space k) s ×ˢ ball (0:Space m) r
  let B := fun z => L.symm (z-p)
  let G := fun y => p + L y
  have bc : Continuous B := by unfold B; fun_prop
  have gc : Continuous G := by unfold G; fun_prop
  have gb (z) : G (B z) = z := by simp [B,G,add_comm p]
  have bg (y) : B (G y) = y := by simp [B,G]
  have op : IsOpen C := isOpen_ball.prod isOpen_ball
  have eq : EquationsAt q X := by
    have t : EquationsAt (G (B q)) X := a _ inside
    rwa [gb] at t
  apply _root_.mem_closure_iff.mpr
  intro W opened atq
  obtain ⟨z,⟨zw,zc⟩,reg⟩ := mem_closure_iff_nhds.mp (regular_accumulates eq member) _
    ((opened.eventually_mem atq).and (bc.continuousAt.eventually (op.eventually_mem inside)))
  have chart : GraphAt X z k := by
    have t : G (B z) ∈ Reg X → GraphAt X (G (B z)) k := pure _ zc
    rw [gb] at t
    exact t reg
  let S := {x | ∃ y ∈ C, y.1 = x ∧ G y ∈ W ∧ GraphAt X (G y) k}
  have good : ∀ᶠ y in 𝓝 (B z), G y ∈ X → y.1 ∈ S ∧
      ∀ i, y.1 ∈ ball (0:Space k) s ∧ (P i y.1).eval (y.2 i) = 0 := by
    have l : Tendsto G (𝓝 (B z)) (𝓝 z) := by simpa only [gb] using gc.tendsto (B z)
    filter_upwards [op.eventually_mem zc,l.eventually ((opened.eventually_mem zw).and
      (p185_l17 chart))] with y inC hy
    intro v
    exact ⟨⟨y,inC,rfl,hy.1,hy.2 v⟩,fun i =>
      ⟨inC.1,h.equations _ inC.1 _ inC.2 v i⟩⟩
  obtain ⟨O,sub,u,⟨x,t⟩⟩ := chartImage (p := p) chart L
    (V := fun _ => ball 0 s) (fun i => (h.prepared i).2) good
  obtain ⟨y,mem,rfl,_⟩ := sub t
  obtain ⟨x,b,j⟩ := _root_.mem_closure_iff.mp (dense mem.1) O u t
  obtain ⟨v,inC,rfl,w,g⟩ := sub b
  refine ⟨G v,w,g,?_⟩
  change B (G v) ∈ _
  rw [bg]
  exact ⟨⟨inC.1,j⟩,inC.2⟩

end SimultaneousPreparation

open SimultaneousPreparation
variable {n k : ℕ}

/-- The simultaneous preparation step for the higher-codimension
claim before Corollary 6.6.3. All vertical coordinates satisfy monic
equations over the same base and the actual fibers are finite and
nonempty there. Regular points over any dense part of the base
are dense throughout this representative. -/
theorem p189_l31_preparation {X : Set (Space n)} {p : Space n} (h : PureGerm p X k)
    (m : p ∈ X) {W : Set (Space n)} (near : W ∈ 𝓝 p) :
    ∃ (L : (Space k × Space (n-k)) ≃L[ℂ] Space n), ∃ s r d P,
      CylinderData X p L s r d P ∧
      (∀ y ∈ ball (0:Space k) s ×ˢ ball (0:Space (n-k)) r, p + L y ∈ W ∧
        EquationsAt (p + L y) X ∧ (p + L y ∈ Reg X → GraphAt X (p + L y) k)) ∧
      ∀ D : Set (Space k), ball (0:Space k) s ⊆ closure D →
        ∀ q ∈ X, L.symm (q-p) ∈ ball 0 s ×ˢ ball 0 r →
          q ∈ closure {z | GraphAt X z k ∧ L.symm (z-p) ∈ (ball 0 s ∩ D) ×ˢ ball 0 r} := by
  obtain ⟨U,Z,u,analytic,same,pure⟩ := h
  have mem : p ∈ Z := (Iff.of_eq same.self_of_nhds).mpr m
  have dense : p ∈ closure {q | GraphAt X q k} := by
    apply mem_closure_iff_nhds.mpr
    intro W near
    obtain ⟨q,⟨i,j⟩,g⟩ := mem_closure_iff_nhds.mp
      (regular_accumulates (analytic.2.2 p u) mem) _ (inter_mem near same.eventually_nhds)
    exact ⟨q,i,graph_germ j (pure q g)⟩
  have le : k ≤ n := by
    obtain ⟨q,g⟩ := closure_nonempty_iff.mp
      (show (closure {q | GraphAt X q k}).Nonempty from ⟨p,dense⟩)
    exact dimension_bound g
  let T := Equiv.addLeft p
  have c : T 0 = p := add_zero _
  have d : Differentiable ℂ T := by change Differentiable ℂ (fun z => p+z);fun_prop
  have e : Differentiable ℂ T.symm := by change Differentiable ℂ (fun z => -p+z);fun_prop
  have data : EquationsAt 0 (T ⁻¹' Z) := SimultaneousPreparation.pull
    (by rw [c];exact analytic.2.2 p u) d
  have bound : VerticalPlane.BoundedBy (T ⁻¹' Z) k := by
    refine .of_forall fun z l chart => ?_
    have original : GraphAt Z (T z) l :=
      SingularDimension.transport (.of_forall fun x => ⟨d x,T.symm_apply_apply x⟩)
        (.of_forall fun x => ⟨e x,T.apply_symm_apply x⟩) chart
    exact chart_dimension_le original (pure _ ⟨l,original⟩)
  obtain ⟨L,iso⟩ := VerticalPlane.choose data (show T 0 ∈ Z by rwa [c]) le bound
  have a : EquationsAt p X := LocalElimination.changeSet (analytic.2.2 p u)
    (same.mono fun _ t => Iff.of_eq t)
  have prep : EquationsAt 0 {z | p + L z ∈ X} := SimultaneousPreparation.pull
    (f := fun z => p + L z) (by simpa using a) (by fun_prop)
  have lim : Tendsto (fun t => p + L (0,t)) (𝓝 0) (𝓝 p) := by
    simpa [Prod.mk_zero_zero] using
      (show Continuous (fun t => p + L (0,t)) by fun_prop).tendsto 0
  have isolated : ∀ᶠ t in 𝓝 0, p + L (0,t) ∈ X → t = 0 := by
    filter_upwards [iso,lim.eventually same] with t i j
    exact fun b => i (Eq.mpr j b)
  have full : Tendsto (fun y => p + L y) (𝓝 0) (𝓝 p) := by
    simpa using (show Continuous (fun y => p + L y) by fun_prop).tendsto 0
  have good : ∀ᶠ y in 𝓝 0, p + L y ∈ W ∧ EquationsAt (p + L y) X ∧
      (p + L y ∈ Reg X → GraphAt X (p + L y) k) := by
    filter_upwards [full near,full.eventually same.eventually_nhds,
      full.eventually (LocalElimination.around a)] with y w s h
    refine ⟨w,h,?_⟩
    rintro ⟨l,g⟩
    have agree : Z =ᶠ[𝓝 (p + L y)] X := s
    exact graph_germ agree (pure _ ⟨l,graph_germ agree.symm g⟩)
  obtain ⟨s,r,b,P,h,small⟩ := commonBox L dense prep m isolated good
  exact ⟨L,s,r,b,P,h,small,fun _ dense _ mem inside =>
    denseLift h (fun y m => (small y m).2.1) (fun y m => (small y m).2.2) dense mem inside⟩
abbrev SimultaneousFiniteProjection := @p189_l31_preparation

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
