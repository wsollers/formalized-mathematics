import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Meromorphic
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Inverse
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Extension

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Complex Set Filter Function Metric
open scoped Real ContDiff Topology
variable {n : ℕ} {U V M : Set (Space n)} {f g : Space n → ℂ} {ι : Type*}
  {A : Cover U ι} {h : ι → ι → Space n → ℂ}

def definition_4_6_7 (A : Cover U ι) (h : ι → ι → Space n → ℂ) :=
  (∀ i j, DifferentiableOn ℂ (h i j) (A.W i ∩ A.W j)) ∧
  (∀ i j x, x ∈ A.W i → x ∈ A.W j → h i j x ≠ 0 ∧ h i j x * h j i x = 1) ∧
  ∀ i j k x, x ∈ A.W i → x ∈ A.W j → x ∈ A.W k → h i j x * h j k x * h k i x = 1
abbrev CousinIIData := @definition_4_6_7

def p154_l32 (A : Cover U ι) (h : ι → ι → Space n → ℂ) :=
  ∃ f : ι → Space n → ℂ, (∀ i, DifferentiableOn ℂ (f i) (A.W i)) ∧
    (∀ i x, x ∈ A.W i → f i x ≠ 0) ∧
    ∀ i j, EqOn (fun z => f i z / f j z) (h i j) (A.W i ∩ A.W j)
abbrev CousinIISolution := @p154_l32

def p154_l36 (U M : Set (Space n)) (f : Space n → ℂ) :=
  DifferentiableOn ℂ f U ∧ (∀ x ∈ U, f x = 0 ↔ x ∈ M) ∧
    ∀ x ∈ U, x ∈ M → fderiv ℂ f x ≠ 0
abbrev ReducedEquation := @p154_l36

lemma restrict_equation (d : ReducedEquation U M f) (s : V ⊆ U) : ReducedEquation V M f :=
  ⟨d.1.mono s,fun _ h => d.2.1 _ (s h),fun _ h => d.2.2 _ (s h)⟩

lemma equation_dense (o : IsOpen U) (d : ReducedEquation U M f) : U ⊆ closure (U \ M) := by
  intro x hx
  by_cases h : x ∈ M
  case neg => exact subset_closure ⟨hx,h⟩
  by_contra t
  have e : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [o.mem_nhds hx,isClosed_closure.isOpen_compl.mem_nhds t] with y hy b
    exact (d.2.1 y hy).mpr (Classical.byContradiction fun a => b (subset_closure ⟨hy,a⟩))
  apply d.2.2 x hx h
  rw [e.fderiv_eq]
  simp

lemma cancel_equation (o : IsOpen U) (d : ReducedEquation U M f)
    {u v : Space n → ℂ} (a : DifferentiableOn ℂ u U) (b : DifferentiableOn ℂ v U)
    (e : ∀ x ∈ U, u x * f x = v x * f x) : EqOn u v U :=
  dense_identity o a b (equation_dense o d) fun x hx =>
    mul_right_cancel₀ (fun z => hx.2.2 ((d.2.1 x hx.1).mp z)) (e x hx.1)

lemma ratio_bound (o : IsOpen U) (a : DifferentiableOn ℂ f U) (van : ∀ z ∈ U, z ∈ M → f z = 0)
    (b : ReducedEquation U M g)
    {x} (hx : x ∈ U) : ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ‖f y / g y‖ ≤ C := by
  have ag := b.1.differentiableAt (o.mem_nhds hx)
  by_cases h : g x = 0
  case neg =>
    have m := ((a.differentiableAt (o.mem_nhds hx)).continuousAt.div ag.continuousAt h).norm
    exact ⟨_,(m.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => le_of_lt h⟩
  let L := fderiv ℂ g x
  have ne : L.toLinearMap ≠ 0 := fun e => b.2.2 x hx ((b.2.1 x hx).mp h)
    (ContinuousLinearMap.ext fun y => DFunLike.congr_fun e y)
  obtain ⟨u,hu⟩ : ∃ u, L u ≠ 0 := by
    by_contra! z
    exact ne (LinearMap.ext z)
  let v := (L u)⁻¹ • u
  have m : L v = 1 := by simp [v,hu]
  let H (y : Space n) := y + (g y - L y) • v
  have d : DifferentiableOn ℂ H U := differentiableOn_id.add
    ((b.1.sub L.differentiable.differentiableOn).smul_const v)
  have j : HasFDerivAt H (ContinuousLinearMap.id ℂ _) x := by
    have p : HasFDerivAt g L x := ag.hasFDerivAt
    simpa [H] using (hasFDerivAt_id (𝕜 := ℂ) x).add ((p.sub L.hasFDerivAt).smul_const v)
  obtain ⟨G,l,r⟩ := local_inverse o d hx j (fun _ _ e => e)
  have c := r.self_of_nhds.2.continuousAt
  have e : G (H x) = x := l.self_of_nhds
  obtain ⟨W,s,w,t⟩ := _root_.mem_nhds_iff.mp (inter_mem r
    (c.preimage_mem_nhds (o.mem_nhds (by rw [e]; exact hx))))
  have dG : DifferentiableOn ℂ G W := fun _ h => (s h).1.2.differentiableWithinAt
  have dF := a.comp dG (show MapsTo G W U from fun _ h => (s h).2)
  have df : ContDiffAt ℂ 1 (f ∘ G) (H x) :=
    ((complex_smooth w (of_joint w dF)).contDiffAt (w.mem_nhds t)).of_le (by simp)
  obtain ⟨C,S,hs,p⟩ := df.exists_lipschitzOnWith
  let P (y) := H y - g y • v
  have pv : Tendsto P (𝓝 x) (𝓝 (H x)) := by
    simpa [P,h] using! (j.continuousAt.sub (ag.continuousAt.smul continuousAt_const
      (g := fun _ => v))).tendsto
  refine ⟨C * ‖v‖,?_⟩
  filter_upwards [l,pv.eventually (inter_mem (w.mem_nhds t) hs),
    j.continuousAt.preimage_mem_nhds hs] with y ly hy sy
  have k (z) : L (H z) = g z := by simp [H,m]
  have zero : g (G (P y)) = 0 := by
    rw [← k,(s hy.1).1.1]
    simp [P,k,m]
  have eq := van _ (s hy.1).2 ((b.2.1 _ (s hy.1).2).mp zero)
  have u := p.dist_le_mul (x := H y) (y := P y) sy hy.2
  rw [comp_apply,comp_apply,ly,eq,dist_zero_right,dist_eq_norm,
    show H y - P y = g y • v by unfold P; abel,norm_smul] at u
  by_cases n : g y = 0
  · simp [n]; positivity
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr n)]
  exact u.trans_eq (by ring)

lemma derivative_product_zero (o : IsOpen U) {v : Space n → ℂ}
    (a : DifferentiableOn ℂ f U) (b : DifferentiableOn ℂ g U) (d : DifferentiableOn ℂ v U)
    (e : EqOn f (fun y => g y * v y) U) {x} (hx : x ∈ U) (p : g x = 0)
    (z : v x = 0 ∨ fderiv ℂ g x = 0) : fderiv ℂ f x = 0 := by
  have t := o.mem_nhds hx
  rw [(e.eventuallyEq_of_mem t).fderiv_eq]
  change fderiv ℂ (g*v) x = 0
  rw [fderiv_mul (b.differentiableAt t) (d.differentiableAt t)]
  rcases z with h|h <;> ext <;> simp [p,h]

lemma divide_reduced (o : IsOpen U) (a : DifferentiableOn ℂ f U)
    (van : ∀ z ∈ U, z ∈ M → f z = 0) (b : ReducedEquation U M g) :
    ∃ h : Space n → ℂ, DifferentiableOn ℂ h U ∧ EqOn f (fun x => g x * h x) U := by
  let R := regularSet U g
  let v (x) := f x / g x
  let h (x) := limUnder (𝓝[R] x) v
  have localRep (x) (hx : x ∈ U) : ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      DifferentiableOn ℂ h W ∧ EqOn f (fun y => g y * h y) W := by
    obtain ⟨r,p,s⟩ := Metric.isOpen_iff.mp o x hx
    let W := ball x r
    have c : Chapter00.p006_l08 W :=
      ⟨isOpen_ball,(convex_ball _ _).isConnected ⟨x,mem_ball_self p⟩⟩
    have bg := restrict_equation b s
    have ne : ¬ EqOn g 0 W := by
      intro e
      obtain ⟨y,_,hy⟩ := _root_.mem_closure_iff.mp (equation_dense c.1 bg (mem_ball_self p))
        W c.1 (mem_ball_self p)
      exact hy.2 ((bg.2.1 y hy.1).mp (e hy.1))
    have gg := of_joint c.1 bg.1
    obtain ⟨reg,dense⟩ := p041_l37 c gg ne
    have sub : regularSet W g ⊆ W := inter_subset_left
    have dv : DifferentiableOn ℂ v (regularSet W g) := by
      unfold v; simp only [div_eq_mul_inv]
      exact (a.mono (sub.trans s)).mul ((bg.1.mono sub).inv fun _ hy => hy.2)
    obtain ⟨F,t,q,_⟩ := theorem_1_6_1 c gg ne (of_joint reg dv) (by
      intro y hy
      obtain ⟨C,k⟩ := ratio_bound o a van b (s hy)
      exact ⟨C,k.filter_mono nhdsWithin_le_nhds⟩)
    have dh : DifferentiableOn ℂ h W := by
      apply (joint c.1 t).congr
      intro y hy
      haveI : (𝓝[R] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (closure_mono (show regularSet W g ⊆ R from fun _ h => ⟨s h.1,h.2⟩) (dense hy))
      have u : F =ᶠ[𝓝[R] y] v := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (c.1.mem_nhds hy),self_mem_nhdsWithin]
          with z hz hR using q ⟨hz,hR.2⟩
      exact (((p015_l90 c.1 t).continuousAt (c.1.mem_nhds hy)).tendsto.mono_left
        nhdsWithin_le_nhds |>.congr' u).limUnder_eq
    refine ⟨W,c.1,mem_ball_self p,s,dh,?_⟩
    apply dense_identity c.1 (a.mono s) (bg.1.mul dh) dense
    intro y hy
    have n : g y ≠ 0 := hy.2.2
    haveI : (𝓝[R] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (subset_closure (show y ∈ R from ⟨s hy.1,n⟩))
    have u : h y = v y := ((dv.differentiableAt (reg.mem_nhds hy.2)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).limUnder_eq
    rw [Pi.mul_apply,u]; unfold v; field_simp
  have d : DifferentiableOn ℂ h U := by
    intro x hx
    obtain ⟨_,w,t,_,v,_⟩ := localRep x hx
    exact (v.differentiableAt (w.mem_nhds t)).differentiableWithinAt
  have e : EqOn f (fun x => g x * h x) U := by
    intro x hx
    obtain ⟨_,_,t,_,_,q⟩ := localRep x hx
    exact q t
  exact ⟨h,d,e⟩

theorem exercise_4_6_4 (o : IsOpen U) (a : ReducedEquation U M f) (b : ReducedEquation U M g) :
    ∃ h : Space n → ℂ, DifferentiableOn ℂ h U ∧ (∀ x ∈ U, h x ≠ 0) ∧
      EqOn f (fun x => g x * h x) U := by
  obtain ⟨h,d,e⟩ := divide_reduced o a.1 (fun z hz => (a.2.1 z hz).mpr) b
  refine ⟨h,d,fun x hx z => ?_,e⟩
  have m := (a.2.1 x hx).mp (by rw [e hx]; simp [z])
  exact a.2.2 x hx m (derivative_product_zero o a.1 b.1 d e hx ((b.2.1 x hx).mpr m) (Or.inl z))
abbrev TransitionUnitOfReducedEquations := @exercise_4_6_4

lemma global_from_units (A : Cover U ι) {h : ι → ι → Space n → ℂ}
    {r : ι → Space n → ℂ} (e : ∀ i, ReducedEquation (A.W i) M (r i))
    (p : ∀ i j, EqOn (r i) (fun z => r j z * h i j z) (A.W i ∩ A.W j))
    (s : p154_l32 A h) : ∃ F, ReducedEquation U M F := by
  obtain ⟨f,t,a,l⟩ := s
  obtain ⟨F,b⟩ := glue A.W (fun i z => r i z / f i z) (by
    intro i j z hz
    dsimp only
    rw [p i j hz]
    dsimp only
    rw [← l i j hz]
    have n := a i z hz.1
    have m := a j z hz.2
    field_simp)
  have m (i) : DifferentiableOn ℂ F (A.W i) := by
    apply DifferentiableOn.congr _ (b i)
    simp only [div_eq_mul_inv]
    exact (e i).1.mul ((t i).inv (a i))
  have zero (x) (hx : x ∈ U) : F x = 0 ↔ x ∈ M := by
    obtain ⟨i,hi⟩ := A.hit x hx
    rw [b i hi,div_eq_zero_iff]
    simp [(e i).2.1 x hi,a i x hi]
  refine ⟨F,fun x hx => ?_,zero,fun x hx xm q => ?_⟩
  · obtain ⟨i,hi⟩ := A.hit x hx
    exact ((m i).differentiableAt ((A.op i).mem_nhds hi)).differentiableWithinAt
  obtain ⟨i,hi⟩ := A.hit x hx
  have eq : EqOn (r i) (fun z => F z * f i z) (A.W i) := fun z hz => by
    dsimp only; rw [b i hz]; dsimp only; rw [div_mul_cancel₀ _ (a i z hz)]
  exact (e i).2.2 x hi xm (derivative_product_zero (A.op i) (e i).1 (m i) (t i) eq hi
    ((zero x hx).mpr xm) (Or.inr q))

theorem proposition_4_6_8 (A : Cover U ι) (s : ∀ h, definition_4_6_7 A h → p154_l32 A h)
    {r : ι → Space n → ℂ} (e : ∀ i, ReducedEquation (A.W i) M (r i)) :
    ∃ F, ReducedEquation U M F := by
  choose h d u p using fun i j => exercise_4_6_4 ((A.op i).inter (A.op j))
    (restrict_equation (e i) inter_subset_left) (restrict_equation (e j) inter_subset_right)
  have data : definition_4_6_7 A h := by
    refine ⟨d,fun i j x hi hj => ⟨u i j x ⟨hi,hj⟩,?_⟩,fun i j k x hi hj hk => ?_⟩
    · apply cancel_equation ((A.op i).inter (A.op j)) (restrict_equation (e i) inter_subset_left)
        ((d i j).mul ((d j i).mono (fun _ h => ⟨h.2,h.1⟩))) (differentiableOn_const 1) _ ⟨hi,hj⟩
      intro y hy
      calc
        _ = r j y * h i j y := by simp only [Pi.mul_apply]; rw [p j i ⟨hy.2,hy.1⟩]; ring
        _ = 1 * r i y := by rw [one_mul]; exact (p i j hy).symm
    have a := ((A.op i).inter (A.op j)).inter (A.op k)
    apply cancel_equation a (restrict_equation (e i) (inter_subset_left.trans inter_subset_left))
      ((((d i j).mono inter_subset_left).mul ((d j k).mono fun _ h => ⟨h.1.2,h.2⟩)).mul
        ((d k i).mono fun _ h => ⟨h.2,h.1.1⟩)) (differentiableOn_const 1) _ ⟨⟨hi,hj⟩,hk⟩
    intro y hy
    calc
      _ = r k y * h j k y * h i j y := by simp only [Pi.mul_apply]; rw [p k i ⟨hy.2,hy.1.1⟩]; ring
      _ = 1 * r i y := by rw [one_mul,p i j hy.1]; dsimp only; rw [p j k ⟨hy.1.2,hy.2⟩]
  exact global_from_units A e p (s _ data)
abbrev GlobalReducedEquation := @proposition_4_6_8

theorem p155_l30 (d : definition_4_6_7 A h) {g : ι → ι → Space n → ℂ}
    (e : ∀ i j, EqOn (fun x => exp (g i j x)) (h i j) (A.W i ∩ A.W j))
    {i j k x} (a : x ∈ A.W i) (b : x ∈ A.W j) (c : x ∈ A.W k) :
    ∃ m : ℤ, g i j x + g j k x + g k i x = m * (2 * π * I) := by
  rw [← exp_eq_one_iff,exp_add,exp_add,show exp (g i j x) = _ from e i j ⟨a,b⟩,
    show exp (g j k x) = _ from e j k ⟨b,c⟩,show exp (g k i x) = _ from e k i ⟨c,a⟩]
  exact d.2.2 i j k x a b c
abbrev IntegerLogarithmicDefect := @p155_l30

theorem p155_l32 {g : ι → ι → Space n → ℂ} (d : p151_l34 A g)
    (e : ∀ i j, EqOn (fun x => exp (g i j x)) (h i j) (A.W i ∩ A.W j)) :
    p154_l32 A h := by
  obtain ⟨f,t,r⟩ := d
  exact ⟨fun i z => exp (f i z),fun i => (t i).cexp,fun i x _ => exp_ne_zero _,
    fun i j x hx => by dsimp only; rw [← exp_sub,show f i x - f j x = g i j x from r i j hx]; exact e i j hx⟩
abbrev ExponentiateAdditiveSplitting := @p155_l32

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
