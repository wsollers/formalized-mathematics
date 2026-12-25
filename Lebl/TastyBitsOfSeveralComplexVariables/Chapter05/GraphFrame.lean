import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.GraphAtlas
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.NormalGraph

/-!
# Boundary graphs in normalized coordinates

For a smooth boundary in the sense of §2.2, the local graph of
Proposition 2.2.9 uses the actual tangent space. Identify this
space with Euclidean space in a frame whose vertical direction
points out of the domain. The product frame preserves volume.
The same frame construction gives explicit graphs of spheres.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Graph
open Complex MeasureTheory Set Filter Metric Function
open scoped RealInnerProductSpace ContDiff Real Topology
variable {n : ℕ} [NeZero n] {U : Set (E n)} {z : E n} {r : ℝ}

lemma frame_at (x : E n) (radius : ‖x‖ = r) :
    ∃ e : (H n × ℝ) ≃L[ℝ] E n, MeasurePreserving e ∧
      e.symm x = (0,r) ∧ ∀ w : E n, ‖w‖^2 = ‖(e.symm w).1‖^2 + ((e.symm w).2)^2 := by
  let X := WithLp 2 (H n × ℝ)
  let a := (WithLp.prodContinuousLinearEquiv 2 ℝ (H n) ℝ).symm
  have dim : Module.finrank ℝ X = Module.finrank ℝ (E n) := by
    rw [← a.finrank_eq,Module.finrank_prod,dimension]
    simp only [H,finrank_euclideanSpace_fin,Module.finrank_self]
    have := NeZero.ne n
    omega
  let L : X ≃ₗᵢ[ℝ] E n := (stdOrthonormalBasis ℝ X).equiv
    (stdOrthonormalBasis ℝ (E n)) (finCongr dim)
  have sq (p : H n × ℝ) : ‖a p‖^2 = ‖p.1‖^2 + p.2^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖p.1‖^2 + ‖p.2‖^2 = _
    rw [Real.norm_eq_abs,sq_abs]
  let u := L (a (0,r))
  have same : ‖u‖ = ‖x‖ := by
    unfold u
    rw [L.norm_map]
    have m := sq (0,r)
    simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add] at m
    nlinarith [norm_nonneg x,norm_nonneg (a (0,r))]
  let J := (ℝ ∙ (u - x))ᗮ.reflection
  let e := a.trans (L.trans J).toContinuousLinearEquiv
  have me : MeasurePreserving e :=
    (L.trans J).measurePreserving.comp (WithLp.volume_preserving_toLp (H n) ℝ)
  refine ⟨e,me,e.symm_apply_eq.mpr (Submodule.reflection_sub same).symm,fun w => ?_⟩
  have eq : ‖a (e.symm w)‖ = ‖w‖ := by
    rw [← (L.trans J).norm_map]
    exact congrArg norm (e.apply_symm_apply w)
  rw [← eq]
  exact sq _

open Chapter02 in
lemma graph_of_smooth (smooth : Chapter02.SmoothBoundary U) : GraphBoundary U := by
  intro x hx
  obtain ⟨ρ,d⟩ := smooth.2 x hx
  let T := definition_2_2_3 ρ x
  obtain ⟨N,φ,unit,perp,bij,regular,_,_,graph⟩ := orientedGraph d
  obtain ⟨e,me,outward,sq⟩ := frame_at (-N) (by rw [norm_neg,unit] : ‖-N‖ = 1)
  have inward : e.symm N = (0,-1) := by
    rw [map_neg] at outward
    simpa using congrArg Neg.neg outward
  -- The tangent plane has zero vertical component in this frame.
  have flat (y : T) : (e.symm (y : E n)).2 = 0 := by
    have sum := sq (N+y)
    rw [map_add,inward,Prod.fst_add,Prod.snd_add,zero_add,
      norm_add_sq_real,perp _ y.property,unit,sq y] at sum
    norm_num at sum
    nlinarith
  have horizontal (u : H n) : e (u,0) ∈ T := by
    obtain ⟨⟨w,t⟩,decomp⟩ := bij.2 (x + e (u,0))
    change x + (w : E n) + t • N = x + e (u,0) at decomp
    rw [add_assoc,add_right_inj] at decomp
    have coord := congrArg (fun z => (e.symm z).2) decomp
    simp [inward,flat w] at coord
    rw [← decomp,coord,zero_smul,add_zero]
    exact w.property
  let L : H n →L[ℝ] T :=
    (e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (H n) ℝ)).codRestrict T horizontal
  let a := e.symm x
  let ψ (u : H n) := a.2 - φ (L (u-a.1))
  refine ⟨e,me,ψ,?_,?_⟩
  · have centered : L ((e.symm x).1-a.1) = 0 := by simp [a]
    have atZero : ContDiffAt ℝ 1 φ (L ((e.symm x).1-a.1)) := by
      rw [centered]
      exact regular.self_of_nhds.of_le (by simp)
    have shifted : ContDiffAt ℝ 1 (fun w : H n => L (w-a.1)) (e.symm x).1 := by fun_prop
    exact contDiffAt_const.sub (atZero.comp (e.symm x).1 shifted)
  -- The Chapter 2 graph uses the inward normal. Reverse the last coordinate.
  let q (z : E n) := (L ((e.symm z).1-a.1),a.2-(e.symm z).2)
  have cont : Continuous q := by unfold q; fun_prop
  have lim : Tendsto q (𝓝 x) (𝓝 (0,0)) := by simpa [q,a] using cont.tendsto x
  filter_upwards [lim.eventually graph] with z hz
  have identify : normalCoordinates x N T (q z) = z := by
    apply e.symm.injective
    change e.symm (x + e ((e.symm z).1-a.1,0) + (a.2-(e.symm z).2) • N) = e.symm z
    simp [inward,a,Prod.ext_iff]
  have side := hz.2
  rw [identify] at side
  exact side.trans (by unfold q ψ; dsimp; constructor <;> intro h <;> linarith)

lemma ball_boundary (p : 0 < r) : GraphBoundary (ball z r) := by
  intro x hx
  rw [frontier_ball _ p.ne',mem_sphere,dist_eq_norm] at hx
  obtain ⟨e,me,atX,sq⟩ := frame_at (x-z) hx
  rw [map_sub] at atX
  have vertical := congrArg Prod.snd atX
  have horizontal := congrArg Prod.fst atX
  simp only [Prod.snd_sub,Prod.fst_sub,sub_eq_zero] at vertical horizontal
  let φ (y : H n) := (e.symm z).2 + Real.sqrt (r^2 - ‖y - (e.symm z).1‖^2)
  refine ⟨e,me,φ,?_,?_⟩
  · exact contDiffAt_const.add ((contDiffAt_const.sub
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt).sqrt
        (by simp [horizontal,p.ne']))
  have pos : 0 < (e.symm x).2 - (e.symm z).2 := by rwa [vertical]
  have c : Continuous (fun w => (e.symm w).2 - (e.symm z).2) :=
    (continuous_snd.comp e.symm.continuous).sub continuous_const
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds pos)] with w hw
  have q := sq (w-z)
  rw [map_sub,Prod.fst_sub,Prod.snd_sub] at q
  rw [mem_ball,dist_eq_norm,show (e.symm w).2 < φ (e.symm w).1 ↔
    (e.symm w).2 - (e.symm z).2 < Real.sqrt (r^2 - ‖(e.symm w).1 - (e.symm z).1‖^2) by
      unfold φ; rw [add_comm,sub_lt_iff_lt_add]]
  rw [Real.lt_sqrt (le_of_lt hw)]
  constructor <;> intro h <;> nlinarith [norm_nonneg (w-z)]

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Graph
