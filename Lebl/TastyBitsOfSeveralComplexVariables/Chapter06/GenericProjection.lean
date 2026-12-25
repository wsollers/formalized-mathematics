import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.FiniteDiscriminants

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 Metric ProjectionFrame
open scoped Topology

namespace BasisProjections
variable {n : ℕ} {p : Space (n+1)} {U X T : Set (Space (n+1))}

/-- A nonempty open patch of directions spans the ambient vector space. -/
lemma avoid (L : Coordinates n) (H : Submodule ℂ (Space (n+1))) (proper : H ≠ ⊤) :
    IsOpen {a | L (a,1) ∉ H} ∧ Dense {a | L (a,1) ∉ H} := by
  refine ⟨H.closed_of_finiteDimensional.isOpen_compl.preimage
    (show Continuous (fun a => L (a,1)) by fun_prop),?_⟩
  intro a
  by_contra missing
  have all : ∀ᶠ x in 𝓝 a, L (x,1) ∈ H := by
    filter_upwards [isClosed_closure.isOpen_compl.eventually_mem missing] with x i
    exact Classical.byContradiction fun h => i (subset_closure h)
  have low (b : Space n) : L (b,0) ∈ H := by
    have lim : Tendsto (fun t : ℂ => a + t • b) (𝓝[≠] 0) (𝓝 a) := by
      simpa using (show Continuous (fun t : ℂ => a + t • b) by fun_prop).continuousWithinAt
        (x := 0) (s := {(0:ℂ)}ᶜ) |>.tendsto
    obtain ⟨t,j,m⟩ := ((lim.eventually all).and self_mem_nhdsWithin).exists
    have nz : t ≠ 0 := m
    have h := H.smul_mem t⁻¹ (H.sub_mem j all.self_of_nhds)
    rw [← map_sub,← map_smul] at h
    simpa [smul_inv_smul₀ nz,inv_smul_smul₀ nz] using h
  apply proper
  apply eq_top_iff.mpr
  intro v _
  obtain ⟨⟨b,t⟩,rfl⟩ := L.surjective v
  have h := H.add_mem (low b) (H.smul_mem t (H.sub_mem all.self_of_nhds (low a)))
  rw [← map_sub,← map_smul,← map_add] at h
  simpa using h

/-- Finite vertical order persists under a small change of direction.
Keep a nearby nonzero value on the line, then use the identity principle. -/
lemma manyGood {f : Space (n+1) → ℂ} (df : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (zero : f p = 0) (L : Coordinates n) (order : good f p L) :
    ∀ᶠ a in 𝓝 (0:Space n), good f p ((tilt a).trans L) := by
  obtain ⟨k,pos,eq⟩ := order
  obtain ⟨r,rp,near⟩ := Metric.mem_nhds_iff.mp df
  have hol : DifferentiableOn ℂ f (ball p r) := fun _ j => (near j).differentiableWithinAt
  have freq : ∃ᶠ t in 𝓝 (0:ℂ), f (affine p L (0,t)) ≠ 0 := by
    intro bad
    have vanish : (fun t : ℂ => f (affine p L (0,t))) =ᶠ[𝓝 0] 0 :=
      bad.mono fun _ i => not_not.mp i
    rw [analyticOrderAt_eq_top.mpr vanish] at eq
    exact (ENat.coe_ne_top k) eq.symm
  have lim : Tendsto (fun t : ℂ => affine p L (0,t)) (𝓝 0) (𝓝 p) := by
    simpa [affine,Prod.mk_zero_zero] using (show Continuous (fun t : ℂ => affine p L (0,t))
      by unfold affine;fun_prop).tendsto 0
  obtain ⟨w,nz,h⟩ := (freq.and_eventually
    (lim.eventually (isOpen_ball.eventually_mem (mem_ball_self (half_pos rp))))).exists
  let y (a : Space n) := affine p L (tilt a (0,w))
  have c : Continuous y := by simp [y,affine,tilt];fun_prop
  have b : y 0 ∈ ball p (r/2) := by simpa [y,tilt] using h
  have off : f (y 0) ≠ 0 := by simpa [y,tilt] using nz
  filter_upwards [c.continuousAt.eventually (isOpen_ball.eventually_mem b),
    (((near (ball_subset_ball (half_le_self rp.le) b)).continuousAt).comp c.continuousAt).eventually_ne off]
    with a inside ne
  let line (t : ℂ) := affine p L (tilt a (0,t))
  have d : Differentiable ℂ line := by unfold line affine;fun_prop
  have atZero : line 0 = p := by simp [line,affine,tilt]
  have an : AnalyticAt ℂ (f ∘ line) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((((show Tendsto line (𝓝 0) (𝓝 p) by rw [← atZero];exact d.continuous.tendsto 0).eventually
        df)).mono fun _ i => i.comp _ (d _))
  have nonzero : ¬ ∀ᶠ t in 𝓝 (0:ℂ), (f ∘ line) t = 0 := by
    intro bad
    apply (along_segment hol inside ne).2
    have lim' : Tendsto (fun t : ℂ => t * w) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℂ => t * w) by fun_prop).tendsto 0
    filter_upwards [lim'.eventually bad] with t j
    simpa [line,y,affine,← map_smul,tilt,mul_smul] using j
  obtain ⟨l,u,du,unit,formula⟩ := an.exists_eventuallyEq_pow_smul_nonzero_iff.mpr nonzero
  refine ⟨l,Nat.pos_of_ne_zero ?_,an.analyticOrderAt_eq_natCast.mpr ⟨u,du,unit,formula⟩⟩
  rintro rfl
  exact unit (by simpa [atZero,zero,eq_comm] using formula.self_of_nhds)

/-- Prepare in a direction transverse to every germ in a countable
sample of regular points. Baire lets us avoid all the tangent spaces. -/
lemma goodTransverse {f : Space (n+1) → ℂ} (df : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (zero : f p = 0) (ne : ¬ f =ᶠ[𝓝 p] 0)
    {S : Set (Space (n+1))} (cnt : S.Countable) (regular : ∀ z ∈ S, GraphAt X z n) :
    ∃ L : Coordinates n, good f p L ∧ ∀ z ∈ S, ∃ h : Space (n+1) → ℂ,
      (∀ᶠ y in 𝓝 z, DifferentiableAt ℂ h y ∧ (y ∈ X → h y = 0)) ∧
      fderiv ℂ h z (L (0,1)) ≠ 0 := by
  haveI := cnt.to_subtype
  choose h dh nz using fun z : S => normal (regular z z.property)
  obtain ⟨F,span,order⟩ := frame df zero ne
  obtain ⟨i,hi,_⟩ := transverse (p := p) span
    (h := fun x => x 0) (by
      change fderiv ℂ (ContinuousLinearMap.proj 0 : Space (n+1) →L[ℂ] ℂ) p ≠ 0
      rw [(ContinuousLinearMap.proj 0 : Space (n+1) →L[ℂ] ℂ).hasFDerivAt.fderiv]
      intro eq
      exact one_ne_zero (DFunLike.congr_fun eq (fun _ => 1)))
  obtain ⟨M,_,ok⟩ := order i hi
  let H (z : S) := LinearMap.ker (fderiv ℂ (h z) z).toLinearMap
  have proper (z : S) : H z ≠ ⊤ := by
    intro full
    apply nz z
    ext x
    exact DFunLike.congr_fun (LinearMap.ker_eq_top.mp full) x
  have dense := dense_iInter_of_isOpen (fun z => (avoid M (H z) (proper z)).1)
    (fun z => (avoid M (H z) (proper z)).2)
  obtain ⟨a,b,all⟩ := mem_closure_iff_nhds.mp (dense 0) _ (manyGood df zero M ok)
  refine ⟨(tilt a).trans M,b,fun z m => ⟨h ⟨z,m⟩,dh _,?_⟩⟩
  have t : fderiv ℂ (h ⟨z,m⟩) z (M (a,1)) ≠ 0 := mem_iInter.mp all ⟨z,m⟩
  simpa [tilt] using t

/-- Tilt once more inside the joint discriminant family. At every
sample point some tilt works by Exercise 6.6.7(b), so holomorphicity
in the tilt and Baire give a single tilt working at every sample.
A second sample from the whole regular locus guarantees a nonzero germ
even when the set T of points still to be separated is empty. -/
lemma chooseDirection {f : Space (n+1) → ℂ} (df : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (zero : f p = 0) (ne : ¬ f =ᶠ[𝓝 p] 0) (same : X =ᶠ[𝓝 p] {z | f z = 0})
    (H : Submodule ℂ (Space (n+1))) (proper : H ≠ ⊤)
    (pure : PureDimension X n) (origin : p ∈ closure (Reg X))
    (regular : ∀ z ∈ T, GraphAt X z n) :
    ∃ (W : Set (Space (n+1))) (g : Space (n+1) → ℂ) (v : Space (n+1)),
      W ∈ 𝓝 p ∧ v ∉ H ∧ test W X g ∧ ProjectionAlong p W X g v ∧ ¬ (g =ᶠ[𝓝 p] 0) ∧
        ∀ z ∈ T, z ∈ W → z ∈ closure {y ∈ T | g y ≠ 0} := by
  obtain ⟨S,sub,cnt,dense⟩ := (TopologicalSpace.IsSeparable.of_subtype T).exists_countable_dense_subset
  obtain ⟨R,inReg,countR,denseR⟩ :=
    (TopologicalSpace.IsSeparable.of_subtype (Reg X)).exists_countable_dense_subset
  have reg (z) (m : z ∈ S ∪ R) : GraphAt X z n :=
    m.elim (fun i => regular z (sub i)) (fun i => pure z (inReg i))
  obtain ⟨L,ord,trans⟩ := goodTransverse df zero ne (cnt.union countR) reg
  obtain ⟨W,near,D,G,dom,hol,tests,detect⟩ := familyAlong df same ord
  obtain ⟨V,o,b,inc⟩ : ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ W := by
    obtain ⟨V,i,o,b⟩ := _root_.mem_nhds_iff.mp near
    exact ⟨V,o,b,i⟩
  let A := (S ∪ R) ∩ V
  haveI := ((cnt.union countR).mono (show A ⊆ S ∪ R from inter_subset_left)).to_subtype
  letI : BaireSpace D := dom.1.baireSpace
  letI : Nonempty D := dom.2.nonempty.to_subtype
  let E (z : A) := {e : D | G e z ≠ 0}
  have denseE (z : A) : IsOpen (E z) ∧ Dense (E z) := by
    have mem := inc z.property.2
    obtain ⟨h,d,nonzero⟩ := trans z z.property.1
    obtain ⟨e,j,nz⟩ := detect z mem (reg _ z.property.1).1 h d nonzero
    have notZero : ¬ EqOn (fun e => G e z) 0 D := fun eq => nz (eq j)
    obtain ⟨domain,dense⟩ := p178_l08 dom (hol z mem) notZero
    refine ⟨isOpen_ne_fun (continuousOn_iff_continuous_restrict.mp
      (hol z mem).continuousOn) continuous_const,?_⟩
    intro a
    apply closure_subtype.mpr
    refine closure_mono ?_ (dense a.property)
    exact fun t ht => ⟨⟨t,ht.1⟩,ht.2,rfl⟩
  have common := dense_iInter_of_isOpen (fun z => (denseE z).1) (fun z => (denseE z).2)
  obtain ⟨op,avoidance⟩ := avoid L H proper
  have possible : ∃ e ∈ D, L (-e,1) ∉ H := by
    obtain ⟨a,t,j⟩ := avoidance.exists_mem_open (dom.1.preimage continuous_neg)
      (by obtain ⟨b,m⟩ := dom.2.nonempty; exact ⟨-b,by simpa⟩)
    exact ⟨-a,j,by simpa using t⟩
  obtain ⟨a,j,t⟩ := possible
  obtain ⟨e,all,new⟩ := common.exists_mem_open
    (op.preimage (show Continuous (fun e : D => -(e.val)) by fun_prop))
    ⟨⟨a,j⟩,t⟩
  obtain ⟨valid,projection⟩ := tests e e.property
  refine ⟨V,G e,L (-e.val,1),o.mem_nhds b,new,fun z i => valid z (inc i),projection.restrict inc,?_,?_⟩
  · intro vanish
    have acc : p ∈ closure R := closure_minimal denseR isClosed_closure origin
    obtain ⟨x,⟨zeroAt,inV⟩,i⟩ := mem_closure_iff_nhds.mp acc _ (vanish.and (o.eventually_mem b))
    exact (mem_iInter.mp all (⟨x,Or.inr i,inV⟩ : A)) zeroAt
  intro z m i
  apply mem_closure_iff_nhds.mpr
  intro B nearB
  obtain ⟨x,⟨q,r⟩,s⟩ := mem_closure_iff_nhds.mp (dense m) _ (inter_mem nearB (o.mem_nhds i))
  exact ⟨x,q,sub s,mem_iInter.mp all (⟨x,Or.inl s,r⟩ : A)⟩

end BasisProjections
end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
