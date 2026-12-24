import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Logarithms
import Mathlib.Topology.Instances.Matrix

/-!
# Exercise 4.3.6, p. 137

Adapt the moving slit of Exercise 2.1.15. In the third coordinate t
remove a ray whose direction depends injectively on the radius of the
first two coordinates. Each fixed t loses at most one sphere.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04

open Chapter01 Complex Set Metric

namespace MovingCut

def point (z : Space 2) (t : ℂ) : Space 3 := ![z 0, z 1, t]

def base (x : Space 3) : Space 2 := ![x 0, x 1]

lemma base_point (z t) : base (point z t) = z := by
  funext j
  fin_cases j <;> rfl

lemma point_base (x) : point (base x) (x 2) = x := by
  funext j
  fin_cases j <;> rfl

lemma point_continuous : Continuous (fun p : Space 2 × ℂ => point p.1 p.2) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [point] <;> fun_prop

lemma base_continuous : Continuous base := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [base] <;> fun_prop

def multiplier (z : Space 2) := 1 + (‖z‖ : ℂ) * I

lemma multiplier_slit (z) : multiplier z ∈ slitPlane :=
  Or.inl (by simp [multiplier])

lemma multiplier_ne (z) : multiplier z ≠ 0 := slitPlane_ne_zero (multiplier_slit z)

lemma multiplier_continuous : Continuous multiplier := by unfold multiplier; fun_prop

def twisted (x : Space 3) := x 2 * multiplier (base x)

lemma twisted_point (z t) : twisted (point z t) = t * multiplier z := by
  rw [twisted,base_point]
  rfl

lemma twisted_continuous : Continuous twisted :=
  (continuous_apply _).mul (multiplier_continuous.comp base_continuous)

def whole : Set (Space 3) := {x | x 2 ≠ 0}
def cut : Set (Space 3) := twisted ⁻¹' slitPlane

lemma whole_domain : Chapter00.Domain whole := by
  refine ⟨isOpen_ne_fun (continuous_apply _) continuous_const,?_⟩
  have image : whole = (fun p : Space 2 × ℂ => point p.1 p.2) '' (univ ×ˢ {0}ᶜ) := by
    ext x
    constructor
    · exact fun hx => ⟨(base x,x 2),⟨mem_univ _,hx⟩,point_base x⟩
    rintro ⟨p,hp,rfl⟩
    exact hp.2
  rw [image]
  exact (isConnected_univ.prod (isConnected_compl_singleton_of_one_lt_rank
    (by simp) (0 : ℂ))).image _ point_continuous.continuousOn

lemma cut_domain : Chapter00.Domain cut := by
  refine ⟨isOpen_slitPlane.preimage twisted_continuous,?_⟩
  let chart (p : Space 2 × ℂ) := point p.1 (p.2 / multiplier p.1)
  have continuous : Continuous chart :=
    point_continuous.comp (continuous_fst.prodMk
      (continuous_snd.div (multiplier_continuous.comp continuous_fst) (fun _ => multiplier_ne _)))
  have image : cut = chart '' (univ ×ˢ slitPlane) := by
    ext x
    constructor
    · intro hx
      refine ⟨(base x,twisted x),⟨mem_univ _,hx⟩,?_⟩
      change point (base x) (x 2 * multiplier (base x) / multiplier (base x)) = x
      rw [mul_div_cancel_right₀ _ (multiplier_ne _),point_base]
    rintro ⟨p,hp,rfl⟩
    change twisted (point p.1 (p.2 / multiplier p.1)) ∈ slitPlane
    rw [twisted_point,div_mul_cancel₀ _ (multiplier_ne _)]
    exact hp.2
  rw [image]
  exact (isConnected_univ.prod (starConvex_one_slitPlane.isPathConnected
    (by simp)).isConnected).image _ continuous.continuousOn

lemma strict : cut ⊂ whole := by
  constructor
  · intro x hx h
    exact slitPlane_ne_zero hx (by rw [twisted,show x 2 = 0 from h,zero_mul])
  intro h
  have hit : twisted (point 0 (-1)) ∈ slitPlane :=
    h (show point 0 (-1) ∈ whole from neg_ne_zero.mpr one_ne_zero)
  norm_num [twisted_point,multiplier,mem_slitPlane_iff] at hit

-- On a missing slice the imaginary part of the twisted coordinate is
-- zero, so the radius is determined by t.
lemma slice (t : ℂ) :
    IsCompact (closure {z | point z t ∈ whole \ cut}) ∧
      closure {z | point z t ∈ whole \ cut} ⊆ {z | point z t ∈ whole} := by
  by_cases zero : t = 0
  · have empty : {z | point z t ∈ whole \ cut} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hz => hz.1 zero
    rw [empty,closure_empty]
    exact ⟨isCompact_empty,empty_subset _⟩
  have closed : IsClosed {z | point z t ∈ whole \ cut} := by
    have eq : {z | point z t ∈ whole \ cut} = (fun z => point z t) ⁻¹' cutᶜ := by
      ext z
      exact ⟨fun h => h.2,fun h => ⟨zero,h⟩⟩
    rw [eq]
    exact cut_domain.1.isClosed_compl.preimage (point_continuous.comp
      (continuous_id.prodMk continuous_const))
  rw [closed.closure_eq]
  refine ⟨(isCompact_sphere (0 : Space 2) (-t.im/t.re)).of_isClosed_subset closed ?_,
    fun _ hz => hz.1⟩
  intro z hz
  have omitted : twisted (point z t) ∉ slitPlane := hz.2
  rw [twisted_point,mem_slitPlane_iff,not_or,not_not] at omitted
  have equation : t.re * ‖z‖ + t.im = 0 := by
    simpa [multiplier,mul_im] using omitted.2
  have real_ne : t.re ≠ 0 := by
    intro re
    apply zero
    exact Complex.ext re (by simpa [re] using equation)
  rw [mem_sphere,dist_zero_right,eq_div_iff real_ne,mul_comm]
  linarith

-- Although the moving cut depends on a norm, these logarithms differ
-- by a continuous branch of the logarithm of the holomorphic coordinate t.
def branch (x : Space 3) := log (twisted x) - log (multiplier (base x))

lemma branch_holomorphic : DifferentiableOn ℂ branch cut := by
  have continuous : ContinuousOn branch cut := by
    intro x hx
    have left : ContinuousAt (fun y => log (twisted y)) x :=
      (continuousAt_clog hx).comp twisted_continuous.continuousAt
    have right : ContinuousAt (fun y => log (multiplier (base y))) x :=
      (continuousAt_clog (multiplier_slit (base x))).comp (f := multiplier ∘ base)
        (multiplier_continuous.comp base_continuous).continuousAt
    exact (left.sub right).continuousWithinAt
  apply continuous_log_holo cut_domain.1 continuous
  apply (show DifferentiableOn ℂ (fun x : Space 3 => x 2) cut by fun_prop).congr
  intro x hx
  rw [branch,exp_sub,exp_log (slitPlane_ne_zero hx),exp_log (multiplier_ne _)]
  exact mul_div_cancel_right₀ _ (multiplier_ne _)

-- On the axis z = 0 the formula is the principal logarithm. A continuous
-- extension would already violate Remark 2.1.3 at t = -1.
lemma obstruction (F : Space 3 → ℂ) (continuous : ContinuousOn F whole)
    (agree : EqOn F branch cut) : False := by
  let axis (t : ℂ) := point 0 t
  have along : Continuous axis := point_continuous.comp (continuous_const.prodMk continuous_id)
  have punctured : ContinuousOn (F ∘ axis) {0}ᶜ :=
    continuous.comp along.continuousOn fun _ ht => ht
  have principal : EqOn (F ∘ axis) log ({0}ᶜ ∩ slitPlane) := by
    intro t ht
    have mem : point 0 t ∈ cut := by
      change twisted (point 0 t) ∈ slitPlane
      simpa [twisted_point,multiplier] using ht.2
    change F (point 0 t) = log t
    rw [agree mem,branch,twisted_point,base_point]
    simp [multiplier]
  have impossible := Chapter02.remark_2_1_3.2.2 _ isClosed_singleton.isOpen_compl _
    punctured principal (show (-1 : ℂ) ∈ {0}ᶜ by simp)
  norm_num [mem_slitPlane_iff] at impossible

end MovingCut

open MovingCut in
theorem exercise_4_3_6_counterexample :
    ∃ (W U : Set (Space 3)) (f : Space 3 → ℂ), Chapter00.Domain W ∧ Chapter00.Domain U ∧
      W ⊂ U ∧ (∀ t : ℂ, IsCompact (closure {z | point z t ∈ U \ W}) ∧
        closure {z | point z t ∈ U \ W} ⊆ {z | point z t ∈ U}) ∧
      DifferentiableOn ℂ f W ∧ ¬ ∃ F, ContinuousOn F U ∧ EqOn F f W := by
  refine ⟨cut,whole,branch,cut_domain,whole_domain,strict,slice,branch_holomorphic,?_⟩
  rintro ⟨F,continuous,agree⟩
  exact obstruction F continuous agree

abbrev CompactFiberHolesDoNotEnsureExtension := exercise_4_3_6_counterexample

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
