import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.ComponentRecovery
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Directions

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 SheetSelection Polynomial Metric
open scoped Topology
variable {n k m : ℕ} {U : Set (Space n)} {D : Set ℂ} {Y : Set (Space (n+1))}
    {P : Space n → ℂ[X]} {V : Set (Space (n+1))} {p : Space (n+1)}

namespace AdaptedCylinder

lemma equationAtBoundary (analytic : EquationsAt p Y) (boundary : Y ∉ 𝓝 p) :
    ∃ f : Space (n+1) → ℂ, (∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z ∧ (z ∈ Y → f z = 0)) ∧
      ¬ f =ᶠ[𝓝 p] 0 := by
  obtain ⟨W,F,o,a,d,e⟩ := analytic
  by_contra none
  have all (f) (hf : f ∈ F) : f =ᶠ[𝓝 p] 0 := by
    by_contra ne
    apply none
    refine ⟨f,?_,ne⟩
    filter_upwards [o.eventually_mem a] with z hz
    exact ⟨(d _ hf).differentiableAt (o.mem_nhds hz),fun h => (e _ hz).mp h f hf⟩
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds a)
  have inside : Y ∈ 𝓝 p := by
    filter_upwards [ball_mem_nhds p rp] with z hz
    refine (e _ (sub hz)).mpr fun f hf => ?_
    exact p025_l23 ⟨isOpen_ball,isConnected_ball rp⟩
      (of_joint isOpen_ball ((d f hf).mono sub)) (of_joint isOpen_ball (differentiableOn_const 0))
      (mem_ball_self rp) (all f hf) hz
  exact boundary inside

lemma equation (analytic : EquationsAt p Y) (pure : p186_l44 Y n) :
    ∃ f : Space (n+1) → ℂ, (∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z ∧ (z ∈ Y → f z = 0)) ∧
      ¬ f =ᶠ[𝓝 p] 0 := by
  apply equationAtBoundary analytic
  intro inside
  have chart := interior_chart inside
  have bad := exercise_6_5_6 chart (pure p ⟨_,chart⟩)
  omega

lemma coordinates {f : Space (n+1) → ℂ}
    (diff : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (zero : f p = 0) (nonzero : ¬ f =ᶠ[𝓝 p] 0) :
    ∃ A : (Space n × ℂ) ≃ Space (n+1), A 0 = p ∧
      Differentiable ℂ A ∧ Differentiable ℂ A.symm ∧
      (∃ L : (Space n × ℂ) ≃L[ℂ] Space (n+1), ∀ z, A z = p + L z) ∧
      ∃ k : ℕ, 0 < k ∧ analyticOrderAt (fun w => f (A (0,w))) 0 = k := by
  let L : (Space n × ℂ) ≃L[ℂ] Space (n+1) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Space,p013_l04,Module.finrank_prod])).toContinuousLinearEquiv
  let T (x : Space n × ℂ) := p + L x
  have dt : Differentiable ℂ T := by unfold T; fun_prop
  have lt : Tendsto T (𝓝 0) (𝓝 p) := by simpa [T] using dt.continuous.tendsto 0
  have ne : ¬ f ∘ T =ᶠ[𝓝 0] 0 := by
    intro b
    apply nonzero
    have l : Tendsto (fun x => L.symm (x-p)) (𝓝 p) (𝓝 0) := by
      simpa using (show Continuous (fun x => L.symm (x-p)) by fun_prop).tendsto p
    filter_upwards [l.eventually b] with x i
    simpa [T,add_comm p] using i
  obtain ⟨a,_,_,k,pos,ord⟩ := exercise_6_2_5 (f := f ∘ T)
    ((lt.eventually diff).mono fun _ i => i.comp _ (dt _)) (by simp [T,zero]) ne one_pos
  let A : (Space n × ℂ) ≃ Space (n+1) :=
    ⟨T ∘ tilt a,fun x => (tilt a).symm (L.symm (x-p)),
      fun x => by simp [T],fun x => by simp [T,add_comm p]⟩
  refine ⟨A,by simp [A,T],dt.comp (tilt a).differentiable,?_,⟨(tilt a).trans L,fun _ => rfl⟩,k,pos,ord⟩
  change Differentiable ℂ (fun x => (tilt a).symm (L.symm (x-p)))
  fun_prop


def split : Space (n+1) ≃ (Space n × ℂ) where
  toFun z := (base z,z 0)
  invFun y := Fin.cons y.2 y.1
  left_inv := ComponentFactor.join_base
  right_inv y := Prod.ext (project (fun _ => y.2) y.1) rfl

lemma split_diff : Differentiable ℂ (@split n) :=
  base.differentiable.prodMk (differentiable_apply 0)

lemma join_diff : Differentiable ℂ (@split n).symm := by
  apply differentiable_pi.mpr
  intro i
  change Differentiable ℂ (fun y : Space n × ℂ => (Fin.cons y.2 y.1 : Space (n+1)) i)
  cases i using Fin.cases <;> simp
  fun_prop

lemma transport {Z : Set (Space (n+1))}
    (A : Space (n+1) ≃ Space (n+1)) (da : Differentiable ℂ A)
    (db : Differentiable ℂ A.symm) (chart : GraphAt Z p k) :
    GraphAt (A ⁻¹' Z) (A.symm p) k := by
  obtain ⟨F,G,bound,center,fwd,back⟩ := exercise_6_5_8.mp chart
  refine exercise_6_5_8.mpr ⟨F ∘ A,A.symm ∘ G,bound,by simp [center],?_,?_⟩
  · have lim : Tendsto A (𝓝 (A.symm p)) (𝓝 p) := by
      simpa using da.continuous.tendsto (A.symm p)
    filter_upwards [lim.eventually fwd] with z hz
    exact ⟨hz.1.comp _ (da _),by simp [hz.2.1],hz.2.2⟩
  · filter_upwards [back] with z hz
    exact ⟨(db _).comp _ hz.1,by simp [hz.2]⟩

lemma restrict (A : Space (n+1) ≃ Space (n+1)) (da : Differentiable ℂ A)
    (db : Differentiable ℂ A.symm)
    (analytic : Subvariety V Y) (pure : p186_l44 Y n) (o : IsOpen U) (d : IsOpen D)
    (inside : MapsTo A (tube U D) V) :
    Hypervariety (tube U D) (tube U D ∩ A ⁻¹' Y) := by
  let W := tube U D
  have opened := openTube o d
  have same {z} (hz : z ∈ W) : (W ∩ A ⁻¹' Y : Set (Space (n+1))) =ᶠ[𝓝 z] A ⁻¹' Y := by
    filter_upwards [opened.mem_nhds hz] with y hy
    exact propext (and_iff_right hy)
  refine ⟨⟨opened,inter_subset_left,?_⟩,?_⟩
  · intro z hz
    obtain ⟨B,F,b,m,diff,e⟩ := analytic.2.2 _ (inside hz)
    refine ⟨W ∩ A ⁻¹' B,(fun f => f ∘ A) '' F,opened.inter (b.preimage da.continuous),⟨hz,m⟩,?_,?_⟩
    · rintro _ ⟨f,hf,rfl⟩
      exact (diff _ hf).comp da.differentiableOn fun _ hx => hx.2
    · intro y hy
      rw [mem_inter_iff,and_iff_right hy.1,mem_preimage,e _ hy.2]
      simp
  · rintro z ⟨l,chart⟩
    have a := same chart.1.1
    have pulled := transport A.symm db da (graph_germ a chart)
    have reg : GraphAt Y (A z) l := by simpa using pulled
    apply graph_germ a.symm
    simpa using transport A da db (pure _ ⟨l,reg⟩)


/-- Shrink the vertical disc to stay in the given neighborhood.
All roots of the prepared polynomial then lie in the smaller disc
once the base is restricted. -/
lemma prepareWithBoundary (analytic : Subvariety V Y) (pure : p186_l44 Y n) (member : p ∈ Y) :
    ∃ (A : (Space n × ℂ) ≃ Space (n+1)) (s r : ℝ) (m : ℕ) (P : Space n → ℂ[X])
      (k : ℕ) (Δ : Space n → ℂ),
      A 0 = p ∧ Differentiable ℂ A ∧ Differentiable ℂ A.symm ∧ 0 < s ∧ 0 < r ∧
      WeierstrassPolynomial (ball 0 s) m P ∧
      p178_l09 (ball 0 s) (ball 0 r) (fun z => (P z.1).eval z.2) k Δ ∧
      (∃ L : (Space n × ℂ) ≃L[ℂ] Space (n+1), ∀ z, A z = p + L z) ∧
      (∀ x ∈ ball 0 s, ∀ t ∈ frontier (ball (0:ℂ) r),
        (x,t) ∉ closure (fiberZeros (ball 0 s) (ball 0 r) (fun z => (P z.1).eval z.2))) ∧
      MapsTo (fun z => A (split z)) (tube (ball 0 s) (ball 0 r)) V ∧
      (let W := tube (ball (0:Space n) s) (ball 0 r)
       let Z := W ∩ (fun z => A (split z)) ⁻¹' Y
       Hypervariety W Z ∧ ∀ z ∈ Z, (P (base z)).eval (z 0) = 0) := by
  have hp := analytic.2.1 member
  obtain ⟨f,localEq,nonzero⟩ := equation (analytic.2.2 _ hp) pure
  obtain ⟨A,center,da,db,affine,m,_,ord⟩ :=
    coordinates (localEq.mono fun _ h => h.1) (localEq.self_of_nhds.2 member) nonzero
  have lim : Tendsto A (𝓝 0) (𝓝 p) := by rw [← center]; exact da.continuous.tendsto _
  have h : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (f ∘ A) z :=
    (lim.eventually localEq).mono fun z hz => hz.1.comp _ (da z)
  obtain ⟨a,b,P,v,ap,bp,poly,_,_,factor⟩ := theorem_6_2_3 h ord
  obtain ⟨δ,dp,near⟩ := Metric.mem_nhds_iff.mp
    (lim.eventually (localEq.and (analytic.1.eventually_mem hp)))
  let r := min b δ
  have rp : 0 < r := lt_min bp dp
  obtain ⟨s,sp,small⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (ball_mem_nhds (0:Space n) ap) (ball_mem_nhds _ dp)) (p170_l18 poly rp))
  let U := ball (0 : Space n) s
  let D := ball (0 : ℂ) r
  have sub : U ⊆ ball 0 a := fun _ hx => (small hx).1.1
  have dist : WeierstrassPolynomial U m P :=
    ⟨isOpen_ball,mem_ball_self sp,fun _ hx => poly.2.2.1 _ (sub hx),poly.2.2.2.1,
      fun i hi => (poly.2.2.2.2 i hi).mono sub⟩
  let F := fun z : Space n × ℂ => (P z.1).eval z.2
  have face : ∀ x ∈ U, ∀ t ∈ frontier D, (x,t) ∉ closure (fiberZeros U D F) := by
    intro x hx t ht
    have off : F (x,t) ≠ 0 := by
      intro zero
      have inside := (small hx).2 t ((mem_roots (dist.2.2.1 _ hx).1.ne_zero).mpr zero)
      exact (mem_ball.mp inside).ne (mem_sphere.mp (frontier_ball_subset_sphere ht))
    have cont : ContinuousAt F (x,t) := (weier_diff dist univ).continuousOn.continuousAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hx,trivial⟩)
    exact fun mem => (mem_closure_iff_frequently.mp mem)
      ((cont.eventually_ne off).mono fun _ ne h => ne h.2)
  obtain ⟨k,_,discr⟩ := theorem_6_3_3_corrected ⟨isOpen_ball,isConnected_ball sp⟩
    ⟨isOpen_ball,isConnected_ball rp⟩ isBounded_ball (weier_diff dist D) face
  have bound (z : Space (n+1)) (hz : z ∈ tube U D) :
      split z ∈ ball (0:Space n × ℂ) δ := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (small hz.1).1.2 (lt_of_lt_of_le hz.2 (min_le_right _ _))
  refine ⟨A,s,r,m,P,k,_,center,da,db,sp,rp,dist,discr,affine,face,
    fun z hz => (near (bound z hz)).2,?_,?_⟩
  · exact restrict (split.trans A) (da.comp split_diff) (join_diff.comp db) analytic pure
      isOpen_ball isOpen_ball fun z hz => (near (bound z hz)).2
  · intro z hz
    have van : f (A (split z)) = 0 := (near (bound z hz.1)).1.2 hz.2
    obtain ⟨unit,e⟩ := factor (split z)
      ⟨sub hz.1.1,ball_subset_ball (min_le_left b δ) hz.1.2⟩
    exact (mul_eq_zero.mp (e.symm.trans van)).resolve_left unit

lemma prepare (analytic : Subvariety V Y) (pure : p186_l44 Y n) (member : p ∈ Y) :
    ∃ (A : (Space n × ℂ) ≃ Space (n+1)) (s r : ℝ) (m : ℕ) (P : Space n → ℂ[X])
      (k : ℕ) (Δ : Space n → ℂ),
      A 0 = p ∧ Differentiable ℂ A ∧ Differentiable ℂ A.symm ∧ 0 < s ∧ 0 < r ∧
      WeierstrassPolynomial (ball 0 s) m P ∧
      p178_l09 (ball 0 s) (ball 0 r) (fun z => (P z.1).eval z.2) k Δ ∧
      (let W := tube (ball (0:Space n) s) (ball 0 r)
       let Z := W ∩ (fun z => A (split z)) ⁻¹' Y
       Hypervariety W Z ∧ ∀ z ∈ Z, (P (base z)).eval (z 0) = 0) := by
  obtain ⟨A,s,r,m,P,k,Δ,c,da,db,sp,rp,poly,discr,_,_,_,h⟩ :=
    prepareWithBoundary analytic pure member
  exact ⟨A,s,r,m,P,k,Δ,c,da,db,sp,rp,poly,discr,h⟩

end AdaptedCylinder


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
