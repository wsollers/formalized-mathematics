import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Pivot
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.ExceptionalSet

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 SheetSelection Polynomial Metric
open scoped Topology

namespace ProjectionFrame
variable {n : ℕ} {p : Space (n+1)}

abbrev Coordinates (n : ℕ) := (Space n × ℂ) ≃L[ℂ] Space (n+1)

def affine (p : Space (n+1)) (L : Coordinates n) (z : Space n × ℂ) := p + L z

def good (f : Space (n+1) → ℂ) (p : Space (n+1)) (L : Coordinates n) :=
  ∃ k : ℕ, 0 < k ∧ analyticOrderAt (fun w => f (affine p L (0,w))) 0 = k

/-- Choose a basis of good preparation directions. Each direction
will use its own cylinder, with a common smaller neighborhood. -/
lemma frame {f : Space (n+1) → ℂ}
    (diff : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z)
    (zero : f p = 0) (nonzero : ¬ f =ᶠ[𝓝 p] 0) :
    ∃ S : Finset (Space (n+1)), Submodule.span ℂ (S : Set (Space (n+1))) = ⊤ ∧
      ∀ v ∈ S, ∃ L : Coordinates n, L (0,1) = v ∧ good f p L := by
  let S := {v | ∃ L : Coordinates n, L (0,1) = v ∧ good f p L}
  let H := Submodule.span ℂ S
  let L : Coordinates n :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Space,p013_l04,Module.finrank_prod])).toContinuousLinearEquiv
  have dense (a : Space n) : L (a,1) ∈ closure S := by
    let M := (tilt a).trans L
    let A := affine p M
    have da : Differentiable ℂ A := by unfold A affine; fun_prop
    have lim : Tendsto A (𝓝 0) (𝓝 p) := by simpa [A,affine] using da.continuous.tendsto 0
    have ne : ¬ f ∘ A =ᶠ[𝓝 0] 0 := by
      intro vanish
      apply nonzero
      have inv : Tendsto (fun z => M.symm (z-p)) (𝓝 p) (𝓝 0) := by
        simpa using (show Continuous (fun z => M.symm (z-p)) by fun_prop).tendsto p
      filter_upwards [inv.eventually vanish] with z hz
      simpa [A,affine,add_comm p] using hz
    apply _root_.mem_closure_iff.mpr
    intro V op mem
    have near : ∀ᶠ b in 𝓝 (0:Space n), L (b+a,1) ∈ V :=
      (show Continuous (fun b => L (b+a,1)) by fun_prop).continuousAt.eventually
        (op.eventually_mem (by simpa using mem : L (0+a,1) ∈ V))
    obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp near
    obtain ⟨b,hb,_,order⟩ := exercise_6_2_5 (f := f ∘ A)
      ((lim.eventually diff).mono fun _ i => i.comp _ (da _)) (by simp [A,affine,zero]) ne rp
    exact ⟨L (b+a,1),sub (by simpa using hb : b ∈ ball 0 r),
      (tilt b).trans M,by simp [M,tilt],order⟩
  have incl : closure S ⊆ H :=
    closure_minimal Submodule.subset_span H.closed_of_finiteDimensional
  have all (v : Space (n+1)) : v ∈ H := by
    obtain ⟨⟨a,t⟩,rfl⟩ := L.surjective v
    have h := H.add_mem (H.sub_mem (incl (dense a)) (incl (dense 0)))
      (H.smul_mem t (incl (dense 0)))
    rw [← map_sub,← map_smul,← map_add] at h
    simpa using h
  obtain ⟨T,sub,_,span,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ S
  exact ⟨T,span.trans (eq_top_iff.mpr fun x _ => all x),fun _ m => sub m⟩


lemma normal {Y : Set (Space (n+1))} (reg : GraphAt Y p n) :
    ∃ h : Space (n+1) → ℂ, (∀ᶠ z in 𝓝 p, DifferentiableAt ℂ h z ∧ (z ∈ Y → h z = 0)) ∧
      fderiv ℂ h p ≠ 0 := by
  obtain ⟨P,G,_,center,fwd,back⟩ := patchCoordinates reg
  let h := fun z => (P z).2
  have near : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ h z ∧ (z ∈ Y → h z = 0) :=
    fwd.mono fun _ a => ⟨a.1.snd,a.2.2.mp⟩
  refine ⟨h,near,?_⟩
  intro zero
  have dh : HasFDerivAt h (0 : Space (n+1) →L[ℂ] ℂ) (G 0) := by
    rw [center,← zero]; exact near.self_of_nhds.1.hasFDerivAt
  have eq : h ∘ G =ᶠ[𝓝 0] Prod.snd := back.mono fun _ a => congrArg Prod.snd a.2
  have bad := (dh.comp _ back.self_of_nhds.1.hasFDerivAt).unique
    ((hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : Space n × ℂ))).congr_of_eventuallyEq eq)
  have val := DFunLike.congr_fun bad ((0:Space n),(1:ℂ))
  exact zero_ne_one (α := ℂ) val

lemma transverse {S : Finset (Space (n+1))}
    (span : Submodule.span ℂ (S : Set (Space (n+1))) = ⊤)
    {h : Space (n+1) → ℂ} (nonzero : fderiv ℂ h p ≠ 0) :
    ∃ v ∈ S, fderiv ℂ h p v ≠ 0 := by
  by_contra! bad
  apply nonzero
  have incl : Submodule.span ℂ (S : Set (Space (n+1))) ≤
      LinearMap.ker (fderiv ℂ h p).toLinearMap :=
    Submodule.span_le.mpr fun x hx => bad x hx
  rw [span] at incl
  exact ContinuousLinearMap.ext fun x => incl (Submodule.mem_top (x := x))


lemma simpleRoot {U B : Set (Space n)} {m : ℕ} {P : Space n → ℂ[X]}
    (poly : WeierstrassPolynomial U m P) (dense : U ⊆ closure B)
    (simple : ∀ x ∈ B, (P x).roots.Nodup)
    {x : Space n} {w : ℂ} (hx : x ∈ U) (root : (P x).eval w = 0)
    (L : Coordinates n) {h : Space (n+1) → ℂ}
    (hol : ∀ᶠ z in 𝓝 (affine p L (x,w)), DifferentiableAt ℂ h z)
    (van : ∀ᶠ z in 𝓝 (x,w), (P z.1).eval z.2 = 0 → h (affine p L z) = 0)
    (direction : fderiv ℂ h (affine p L (x,w)) (L (0,1)) ≠ 0) :
    (P x).rootMultiplicity w = 1 := by
  obtain ⟨s,r,A,Q,sp,rp,dist,ad,asimple,eq⟩ :=
    Pivot.prepare poly hx dense simple w (one_ne_zero : (1:ℂ) ≠ 0)
  let R := fun z : Space n × ℂ => (x,w) + z
  let g := h ∘ affine p L ∘ R
  have da : Differentiable ℂ (affine p L) := by unfold affine; fun_prop
  have dr : Differentiable ℂ R := by unfold R; fun_prop
  have lr : Tendsto R (𝓝 0) (𝓝 (x,w)) := by simpa [R] using dr.continuous.tendsto 0
  have dg : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ g z :=
    (lr.eventually ((da.continuous.tendsto _).eventually hol)).mono fun z b =>
      b.comp z ((da.comp dr) z)
  have zero : ∀ᶠ z : Space n × ℂ in 𝓝 0, (Q z.1).eval z.2 = 0 → g z = 0 := by
    filter_upwards [lr.eventually van,(isOpen_ball.prod isOpen_ball).eventually_mem
      (show (0:Space n × ℂ) ∈ ball 0 s ×ˢ ball 0 r from ⟨mem_ball_self sp,mem_ball_self rp⟩)]
      with z hz m
    intro e
    apply hz
    simpa [R,Pivot.normalized] using (eq z m).mp e
  obtain ⟨q,dq,div⟩ := ReducedProduct.divide dist ad asimple dg zero
  let a := affine p L (x,w)
  let v := L (0,1)
  have path (t : ℂ) : affine p L (R (0,t)) = a + t • v := by
    change p + L ((x,w) + (0,t)) = (p + L (x,w)) + t • L (0,1)
    rw [map_add,add_assoc,← map_smul]
    simp
  have lin : HasDerivAt (fun t : ℂ => a + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add a
  have der : HasDerivAt (fun t : ℂ => g (0,t)) (fderiv ℂ h a v) 0 := by
    have dh : HasFDerivAt h (fderiv ℂ h a) (a + (0:ℂ) • v) := by
      simpa [a] using hol.self_of_nhds.hasFDerivAt
    exact (dh.comp_hasDerivAt _ lin).congr_of_eventuallyEq
      (Eventually.of_forall fun t => congrArg h (path t))
  have lim : Tendsto (fun t : ℂ => ((0:Space n),t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have an (f : Space n × ℂ → ℂ) (d : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ f z) :
      AnalyticAt ℂ (fun t => f ((0 : Space n),t)) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr ((lim.eventually d).mono fun t b =>
      b.comp t ((differentiableAt_const _).prodMk differentiableAt_id))
  have value : g (0,0) = 0 := by
    rw [show g (0,0) = h (a + (0:ℂ) • v) from congrArg h (path 0),zero_smul,add_zero]
    exact van.self_of_nhds root
  have order := (an g dg).analyticOrderAt_eq_one_of_zero_deriv_ne_zero value
    (by rw [der.deriv]; exact direction)
  have e : (fun t => g (0,t)) =ᶠ[𝓝 0]
      (id : ℂ → ℂ) ^ (P x).rootMultiplicity w * (fun t => q (0,t)) := by
    filter_upwards [lim.eventually div] with t b
    simpa [dist.2.2.2.1] using b
  rw [analyticOrderAt_congr e,analyticOrderAt_mul (analyticAt_id.pow _) (an q dq),
    analyticOrderAt_pow analyticAt_id,analyticOrderAt_id,nsmul_eq_mul,mul_one] at order
  have le : ((P x).rootMultiplicity w : ℕ∞) ≤ 1 := by rw [← order]; exact le_self_add
  exact le_antisymm (by exact_mod_cast le)
    ((rootMultiplicity_pos (poly.2.2.1 x hx).1.ne_zero).mpr root)

end ProjectionFrame

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
