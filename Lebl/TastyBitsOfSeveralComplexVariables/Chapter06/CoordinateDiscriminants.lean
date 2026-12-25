import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.RecenterDiscriminant

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 ProjectionFrame JointDiscriminant SheetSelection Metric
open scoped Topology
namespace CoordinateTests
variable {n : ℕ} {r : ℝ} {X : Set (Space (n+1))} {p : Space (n+1)} {M : Coordinates n}

def splitLinear : Space (n+1) ≃L[ℂ] Space n × ℂ :=
  (show Space (n+1) ≃ₗ[ℂ] Space n × ℂ from
    { AdaptedCylinder.split with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
    }).toContinuousLinearEquiv

def permute (i : Fin (n+1)) : Space (n+1) ≃L[ℂ] Space (n+1) :=
  (show Space (n+1) ≃ₗ[ℂ] Space (n+1) from
    { toFun := fun x j => x (Equiv.swap i 0 j)
      invFun := fun x j => x (Equiv.swap i 0 j)
      left_inv := by intro x;funext j;simp
      right_inv := by intro x;funext j;simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

/-- Swap coordinate i with coordinate zero and split off that coordinate.
All the cylinders use the same basis B. -/
def frameFor (B : Module.Basis (Fin (n+1)) ℂ (Space (n+1))) (i : Fin (n+1)) :
    Coordinates n :=
  (splitLinear.symm.trans (permute i)).trans B.equivFun.toContinuousLinearEquiv.symm

lemma frameVector (B : Module.Basis (Fin (n+1)) ℂ (Space (n+1))) (i : Fin (n+1)) :
    frameFor B i (0,1) = B i := by
  apply B.equivFun.injective
  change B.equivFun (B.equivFun.symm _) = _
  rw [B.equivFun.apply_symm_apply]
  funext j
  change (Fin.cons (1:ℂ) (0:Space n) : Space (n+1)) (Equiv.swap i 0 j) = _
  by_cases h : j = i
  · subst j; simp
  have ne : Equiv.swap i 0 j ≠ 0 := by
    intro e
    exact h ((Equiv.swap i 0).injective (by simpa using e))
  obtain ⟨k,e⟩ := Fin.exists_succ_eq_of_ne_zero ne
  rw [← e]
  simp [Ne.symm h]

variable {W : Set (Space (n+1))} {g : Space (n+1) → ℂ}

/-- Express the new coordinates using the intercept and the old
height. Changing the transverse coordinates translates each height
by an amount that depends linearly on the new base point. -/
lemma shift (M L : Coordinates n) (e : Space n) (direction : M (0,1) = L (-e,1)) :
    ∃ (A : Space n → Space (n+n)) (h : Space n → ℂ),
      Differentiable ℂ A ∧ Differentiable ℂ h ∧ h 0 = 0 ∧
      ∀ x t, offset e (L.symm (M (x,t))) = A x ∧
        L.symm (M (x,t)) = (point (A x) (t - h x),t - h x) := by
  let u := fun x => L.symm (M (x,0))
  let A := fun x => offset e (u x)
  let h := fun x => -(u x).2
  have du : Differentiable ℂ u := by unfold u;fun_prop
  refine ⟨A,h,by unfold A offset axis;fun_prop,du.snd.neg,by simp [h,u,Prod.mk_zero_zero],?_⟩
  intro x t
  have line : L.symm (M (x,t)) = u x + t • (-e,1) := by
    rw [show (x,t) = (x,(0:ℂ)) + t • ((0:Space n),(1:ℂ)) by simp,
      map_add,map_smul,direction,map_add,map_smul,L.symm_apply_apply]
  rw [line]
  constructor
  · simp [A,offset,add_smul,add_assoc,add_comm,add_left_comm]
  apply Prod.ext
  · simp [A,offset,h,add_smul,sub_eq_add_neg]
  · simp [h,add_comm]

/-- The center is the only root on its fiber, the entire vertical
boundary is free of roots, and the same local generator f is used
throughout the coordinate cylinder. -/
def CoordinateDisc (p : Space (n+1)) (X : Set (Space (n+1))) (M : Coordinates n)
    (f : Space (n+1) → ℂ) (a r : ℝ) (δ : Space n → ℂ) :=
  0 < a ∧ 0 < r ∧
  (∀ x ∈ ball (0:Space n) a, ∀ t ∈ closedBall (0:ℂ) r,
    DifferentiableAt ℂ f (affine p M (x,t)) ∧
      (affine p M (x,t) ∈ X ↔ f (affine p M (x,t)) = 0)) ∧
  (∀ x ∈ ball (0:Space n) a, ∀ t ∈ sphere (0:ℂ) r, f (affine p M (x,t)) ≠ 0) ∧
  (∀ t ∈ ball (0:ℂ) r, f (affine p M (0,t)) = 0 → t = 0) ∧
  ∃ k, 0 < k ∧ p178_l09 (ball 0 a) (ball 0 r) (f ∘ affine p M) k δ

/-- The roots in the new cylinder can be counted using either the
old polynomial or the chosen generator of the vanishing ideal. -/
lemma changeHeight {Ω : Set (Space (n+1))} (ambient : Ω ∈ 𝓝 p)
    {f : Space (n+1) → ℂ} (df : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (same : X =ᶠ[𝓝 p] {z | f z = 0}) (member : p ∈ X) (near : W ∈ 𝓝 p)
    (old : ProjectionAlong p W X g (M (0,1))) :
    ∃ a r δ, CoordinateDisc p X M f a r δ ∧
      MapsTo (affine p M) (ball 0 a ×ˢ closedBall 0 r) Ω ∧
      ∀ᶠ z in 𝓝 p, g z ≠ 0 → δ (coords p M z).1 ≠ 0 := by
  obtain ⟨L,e,B,k,P,s,R,Δ,dir,sp,rp,poly,disc,cut,hit⟩ := old
  obtain ⟨A,h,ca,ch,zero,line⟩ := shift M L e dir
  have axisAt (z) :
      offset e (coords p L z) = A (coords p M z).1 := by
    obtain ⟨x,t,eq⟩ : ∃ x t, z = affine p M (x,t) :=
      ⟨_,_,(fromCoords p M z).symm⟩
    rw [eq,toCoords]
    simpa [coords,affine] using (line x t).1
  have hp := (hit p (mem_of_mem_nhds near)).1
  rw [axisAt] at hp
  have center : A 0 ∈ ball 0 s := by simpa [coords] using hp
  have hol : DifferentiableOn ℂ (sample P) (ball 0 s ×ˢ ball 0 R) :=
    fun z j => (diff poly z (cut _ j.1 _ j.2).1).differentiableWithinAt
  have lim : Tendsto (affine p M) (𝓝 0) (𝓝 p) := by
    simpa [affine] using (show Continuous (affine p M) by unfold affine;fun_prop).tendsto 0
  obtain ⟨ε,pos,small⟩ := Metric.mem_nhds_iff.mp (lim.eventually ((df.and same).and (eventually_mem_set.mpr ambient)))
  obtain ⟨a,r,l,δ,ap,positive,baseSmall,vertSmall,valid,_,off,new,detect,isolate⟩ :=
    prepare pos isOpen_ball rp hol disc ca ch center zero
  have info (x) (j : x ∈ ball 0 a) (t) (b : t ∈ closedBall 0 r) :=
    small (show (x,t) ∈ ball (0:Space n × ℂ) ε by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨(mem_ball.mp j).trans baseSmall,(mem_closedBall.mp b).trans_lt vertSmall⟩)
  have roots (x) (j : x ∈ ball 0 a) (t) (b : t ∈ closedBall 0 r) :
      f (affine p M (x,t)) = 0 ↔ recenter (sample P) A h (x,t) = 0 := by
    refine (iff_of_eq (info _ j _ b).1.2).symm.trans ?_
    have model := (cut _ (valid x j).1 _ ((valid x j).2 t b)).2
    rw [← (line x t).2] at model
    simp only [affine,L.apply_symm_apply] at model
    exact model
  have disc' : p178_l09 (ball 0 a) (ball 0 r) (f ∘ affine p M) l δ := by
    refine ⟨new.1,new.2.1,?_⟩
    intro x j
    have eq : p176_l46 (ball 0 r) (fun t => (f ∘ affine p M) (x,t)) =
        p176_l46 (ball 0 r) (fun t => recenter (sample P) A h (x,t)) := by
      ext t
      exact and_congr_right fun b => roots x j t (ball_subset_closedBall b)
    simp only [eq]
    exact new.2.2 x j
  have lp : 0 < l := by
    obtain ⟨fin,yes,no⟩ := disc'.2.2 0 (mem_ball_self ap)
    have inside : 0 ∈ p176_l46 (ball 0 r) (fun t => (f ∘ affine p M) (0,t)) :=
      ⟨mem_ball_self positive,by simpa [affine,Prod.mk_zero_zero] using
        (show f p = 0 from Eq.mp same.self_of_nhds member)⟩
    exact ((ncard_pos fin).mpr ⟨_,inside⟩).trans_le
      ((eq_or_ne (δ 0) 0).elim (fun e => (no e).le) (fun e => (yes e).le))
  refine ⟨a,r,δ,⟨ap,positive,fun x j t b =>
    ⟨(info x j t b).1.1,iff_of_eq (info x j t b).1.2⟩,?_,?_,l,lp,disc'⟩,
    fun z m => (info _ m.1 _ m.2).2,?_⟩
  · exact fun x j t b u => off x j t b ((roots x j t (sphere_subset_closedBall b)).mp u)
  · exact fun t b u => isolate t b ((roots _ (mem_ball_self ap) _ (ball_subset_closedBall b)).mp u)
  have atZero : (coords p M p).1 ∈ ball 0 a := by simpa [coords] using
    (mem_ball_self (x := (0:Space n)) ap)
  filter_upwards [near,(diffCoords p M).continuous.fst.continuousAt.eventually
    (isOpen_ball.eventually_mem atZero)] with z j b
  rw [(hit z j).2.2,axisAt]
  exact detect _ b

lemma frameHeight (B : Module.Basis (Fin (n+1)) ℂ (Space (n+1))) (i : Fin (n+1))
    (z : Space (n+1)) :
    (coords p (frameFor B i) z).2 = B.equivFun (z-p) i := by
  change B.equivFun (z-p) (Equiv.swap i 0 0) = _
  simp

lemma frameBase (B : Module.Basis (Fin (n+1)) ℂ (Space (n+1))) (i : Fin (n+1))
    (z : Space (n+1)) (j : Fin n) :
    (coords p (frameFor B i) z).1 j = B.equivFun (z-p) (Equiv.swap i 0 j.succ) := rfl

lemma regular {f : Space (n+1) → ℂ} {δ : Space n → ℂ} {a : ℝ}
    (data : CoordinateDisc p X M f a r δ) {z} (mem : z ∈ X)
    (i : coords p M z ∈ ball 0 a ×ˢ ball 0 r) (nz : δ (coords p M z).1 ≠ 0) :
    GraphAt X z n := by
  obtain ⟨_,_,eqn,_,_,k,_,disc⟩ := data
  have da : Differentiable ℂ (affine p M) := by unfold affine;fun_prop
  have hol : DifferentiableOn ℂ (f ∘ affine p M) (ball 0 a ×ˢ ball 0 r) := fun y b =>
    (((eqn _ b.1 _ (ball_subset_closedBall b.2)).1).comp y (da y)).differentiableWithinAt
  exact graph isOpen_ball isOpen_ball hol disc
    (fun x j t b => (eqn x j t (ball_subset_closedBall b)).2) mem i nz

end CoordinateTests
open CoordinateTests

/-- A correction to the universal assertion on p. 192. There is one
linear frame for which the coordinate discriminants suffice on X.
Each coordinate has its own preparation radii, as required by the
counterexample to simultaneous face avoidance on p. 191. -/
theorem p192_l25_coordinate {n : ℕ} {U X : Set (Space (n+1))} {p : Space (n+1)}
    (analytic : Subvariety U X) (pure : PureDimension X n) (member : p ∈ X) :
    ∃ (f : Space (n+1) → ℂ) (d : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z),
      VanishingIdeal p X = Ideal.span {germ p f d} ∧
      ∃ (B : Module.Basis (Fin (n+1)) ℂ (Space (n+1))) (a r : Fin (n+1) → ℝ)
        (δ : Fin (n+1) → Space n → ℂ) (V : Set (Space (n+1))),
        IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
        (∀ i, CoordinateDisc p X (frameFor B i) f (a i) (r i) (δ i)) ∧
        (∀ i, MapsTo (affine p (frameFor B i)) (ball 0 (a i) ×ˢ closedBall 0 (r i)) U) ∧
        (∀ z ∈ V, ∀ i, coords p (frameFor B i) z ∈ ball 0 (a i) ×ˢ ball 0 (r i)) ∧
        ∀ z ∈ V, z ∈ Sing X ↔ z ∈ X ∧ ∀ i, δ i (coords p (frameFor B i) z).1 = 0 := by
  have hp := analytic.2.1 member
  obtain ⟨f,df,same,ideal⟩ := theorem_6_6_1
    (show PureGerm p X n from ⟨U,X,hp,analytic,EventuallyEq.rfl,pure⟩)
  obtain ⟨B,G,W,o,j,sub,data,cut⟩ := p192_l25_frame analytic pure member
  have old (i) : ProjectionAlong p W X (G i) (frameFor B i (0,1)) := by
    rw [frameVector]
    exact (data i).2
  choose a r δ disc inside detect using fun i =>
    changeHeight (analytic.1.mem_nhds hp) df same member (o.mem_nhds j) (old i)
  have near (i) : ∀ᶠ z in 𝓝 p, coords p (frameFor B i) z ∈ ball 0 (a i) ×ˢ ball 0 (r i) := by
    have pos := (disc i).1
    have positive := (disc i).2.1
    apply (diffCoords p _).continuous.continuousAt.eventually
    apply (isOpen_ball.prod isOpen_ball).eventually_mem
    rw [coords,sub_self,map_zero]
    exact ⟨mem_ball_self pos,mem_ball_self positive⟩
  obtain ⟨V,inc,openV,b⟩ := _root_.mem_nhds_iff.mp
    ((o.eventually_mem j).and (eventually_all.mpr fun i => (near i).and (detect i)))
  refine ⟨f,df,ideal,B,a,r,δ,V,openV,b,fun _ m => sub (inc m).1,disc,inside,
    fun _ m i => ((inc m).2 i).1,?_⟩
  intro z m
  constructor
  · intro singular
    refine ⟨singular.1,?_⟩
    intro i
    by_contra nz
    exact singular.2 ⟨n,CoordinateTests.regular (disc i) singular.1 ((inc m).2 i).1 nz⟩
  rintro ⟨mem,zeros⟩
  refine (cut z (inc m).1).mpr ⟨mem,?_⟩
  intro i
  exact Classical.byContradiction fun nz => ((inc m).2 i).2 nz (zeros i)

abbrev CoordinateDiscriminantsDetectSingularities := @p192_l25_coordinate
end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
