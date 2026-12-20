import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Zeros
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Products
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Inverse

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Metric Filter Complex Function
open scoped Topology
variable {n : ℕ} {U X : Set (Space n)} {a : Space n} {f h : Space n → ℂ}

-- The parameter x carries one redundant coordinate. Uniqueness forces
-- g to be independent of it since update x i t forgets that coordinate.
def p042_l43 (X : Set (Space n)) (a : Space n) : Prop :=
  a ∈ X ∧ ∃ (i : Fin n) (g : Space n → ℂ) (V : Set (Space n)) (W : Set ℂ),
    IsOpen V ∧ IsOpen W ∧ a ∈ V ∧ a i ∈ W ∧ definition_1_1_2 V g ∧ MapsTo g V W ∧
    ∀ x ∈ V, ∀ t ∈ W, update x i t ∈ X ↔ t = g x
abbrev RegularPoint := @p042_l43

def p043_l05 (X : Set (Space n)) (a : Space n) := a ∈ X ∧ ¬ p042_l43 X a
abbrev SingularPoint := @p043_l05

theorem p042_l14 (X : Set (Space n)) : IsOpen {a : X | p042_l43 X a.val} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro a ⟨_,i,g,V,W,hV,hW,ha,hb,hg,hm,he⟩
  filter_upwards [(hV.preimage continuous_subtype_val).mem_nhds ha,
    (hW.preimage ((continuous_apply i).comp continuous_subtype_val)).mem_nhds hb]
    with x hx hy using ⟨x.property,i,g,V,W,hV,hW,hx,hy,hg,hm,he⟩
abbrev OpenRegularLocus := @p042_l14

private lemma update_pair (i : Fin n) :
    Differentiable ℂ (fun p : Space n × ℂ => update p.1 i p.2) := by
  refine differentiable_pi.mpr fun j => ?_
  by_cases e : j = i <;> simp [e,update_of_ne] <;> fun_prop

private lemma implicit_axis (ho : IsOpen U) (hh : definition_1_1_2 U h)
    (ha : a ∈ U) (hz : h a = 0) {i : Fin n} (hi : p015_l05 i h a ≠ 0) :
    ∃ (g : Space n → ℂ) (V : Set (Space n)) (W : Set ℂ),
      IsOpen V ∧ IsOpen W ∧ a ∈ V ∧ a i ∈ W ∧ definition_1_1_2 V g ∧ MapsTo g V W ∧
      ∀ x ∈ V, ∀ t ∈ W, update x i t ∈ U ∧ (h (update x i t) = 0 ↔ t = g x) := by
  let b : Space 1 := fun _ => a i
  let P (p : Space n × Space 1) := update p.1 i (p.2 0)
  let H (p : Space n × Space 1) : Space 1 := fun _ => h (P p)
  have hd : Differentiable ℂ P := (update_pair i).comp
    (show Differentiable ℂ (fun p : Space n × Space 1 => (p.1,p.2 0)) by fun_prop)
  have hp : (a,b) ∈ P ⁻¹' U := by simpa [P,b]
  have hH : DifferentiableOn ℂ H (P ⁻¹' U) :=
    differentiableOn_pi.mpr fun _ => (joint ho hh).comp hd.differentiableOn (mapsTo_preimage _ _)
  have hdH := hH.differentiableAt ((ho.preimage hd.continuous).mem_nhds hp)
  have hinj : Injective (fun v => fderiv ℂ H (a,b) (0,v)) := by
    have eq (v : Space 1) : fderiv ℂ H (a,b) (0,v) 0 = deriv (slice h a i) (a i) * v 0 := by
      let L (t : ℂ) := (a,b) + t • ((0,v) : Space n × Space 1)
      have hl : HasDerivAt L (0,v) 0 := by
        simpa [L] using (((hasDerivAt_id' (0:ℂ)).smul_const
          ((0,v) : Space n × Space 1)).const_add (a,b))
      have h₀ : L 0 = (a,b) := by simp [L]
      have ht := hdH.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h₀.symm
      have h₁ := hasDerivAt_pi.mp ht 0
      have h₂ := (hh.2 _ ha i).hasDerivAt.comp_of_eq 0
        (((hasDerivAt_id' (0:ℂ)).mul_const (v 0)).const_add (a i)) (by simp)
      apply h₁.unique
      simpa [L,H,b,P,slice,comp_def] using h₂
    intro v w e
    have he := congrFun e 0
    dsimp only at he
    rw [eq v,eq w,← (p015_l36 hh ha i).1] at he
    funext j; fin_cases j; exact mul_left_cancel₀ hi he
  obtain ⟨V,W,g,hV,hW,h₁,h₂,hs,hg,_,hm,he⟩ :=
    exercise_1_3_5 (ho.preimage hd.continuous) hH hp (by funext j; simp [H,P,b,hz]) hinj
  let C := fun t : ℂ => fun _ : Fin 1 => t
  have ce (v : Space 1) : C (v 0) = v := by funext j; fin_cases j; rfl
  refine ⟨fun x => g x 0,V,C ⁻¹' W,hV,hW.preimage (by unfold C; fun_prop),
    h₁,h₂,hg 0,fun x hx => show C (g x 0) ∈ W by rw [ce]; exact hm hx,?_⟩
  intro x hx t ht
  refine ⟨hs (show (x,C t) ∈ V ×ˢ W from ⟨hx,ht⟩),?_⟩
  constructor
  · intro e
    exact congrFun ((he x hx (C t) ht).mp (funext fun _ => e)) 0
  · intro e
    exact congrFun ((he x hx (C t) ht).mpr (by rw [e,ce])) 0

private lemma persist (ho : IsOpen U) (hf : definition_1_1_2 U f) (ha : a ∈ U)
    (hz : f a = 0) (i : Fin n) (W : Set ℂ) (hw : W ∈ 𝓝 (a i))
    (hiso : ∀ t ∈ W, update a i t ∈ U → f (update a i t) = 0 → t = a i) :
    ∀ᶠ x in 𝓝 a, ∃ t ∈ W, f (update x i t) = 0 := by
  let P := fun p : Space n × ℂ => update p.1 i p.2
  have hc := (update_pair i).continuous
  have ha' : update a i (a i) ∈ U := by simpa
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hw ((update_diff a i).continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds ha')))
  have hP : MapsTo (fun t => update a i t) (closedBall (a i) r) U := fun _ ht => (hs ht).2
  obtain ⟨d,hd,hm⟩ := min_circle hr ((p015_l90 ho hf).comp
    (update_diff a i).continuous.continuousOn (hP.mono_left sphere_subset_closedBall))
    (fun t ht e => by
      have h := hs (sphere_subset_closedBall ht)
      have := hiso t h.1 h.2 e
      simp [mem_sphere,this,hr.ne] at ht)
  have h₁ : ∀ᶠ x in 𝓝 a, ∀ t ∈ closedBall (a i) r, P (x,t) ∈ U :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun t ht =>
      hc.continuousAt.preimage_mem_nhds (ho.mem_nhds (hP ht))
  have h₂ : ∀ᶠ x in 𝓝 a, ∀ t ∈ sphere (a i) r, d < ‖f (P (x,t))‖ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro t ht
    exact (((p015_l90 ho hf).continuousAt (ho.mem_nhds (hP (sphere_subset_closedBall ht)))
      ).comp (x := (a,t)) hc.continuousAt).norm.eventually (lt_mem_nhds
        ((show d < 2*d by linarith).trans_le (hm t ht)))
  have h₃ : ∀ᶠ x in 𝓝 a, ‖f (P (x,a i))‖ < d :=
    (((p015_l90 ho hf).continuousAt (ho.mem_nhds ha')).comp (x := a)
      (hc.continuousAt.comp (x := a) (f := fun x => (x,a i)) (by fun_prop))).norm.eventually
      (gt_mem_nhds (by simpa [P,hz]))
  filter_upwards [h₁,h₂,h₃] with x hx hx' hx''
  obtain ⟨t,ht,he⟩ := zero_inside hr ((joint ho hf).comp (update_diff x i).differentiableOn
    (show MapsTo (fun t => update x i t) (closedBall (a i) r) U from fun _ ht => hx _ ht))
    hx'' (fun t ht => (hx' t ht).le)
  exact ⟨t,(hs ht).1,he⟩

lemma graph_of_auxiliary (ho : IsOpen U) (hf : definition_1_1_2 U f) (hh : definition_1_1_2 U h)
    (ha : a ∈ U) (hz : f a = 0) (hs : ∀ x ∈ U, f x = 0 → h x = 0)
    (hx : ∀ x ∈ U, x ∈ X ↔ f x = 0) {i : Fin n} (hi : p015_l05 i h a ≠ 0) :
    p042_l43 X a := by
  obtain ⟨g,V,W,hV,hW,h₁,h₂,hg,hm,he⟩ := implicit_axis ho hh ha (hs a ha hz) hi
  have e : a i = g a := (he a h₁ _ h₂).2.mp (by simpa using hs a ha hz)
  have hp := persist ho hf ha hz i W (hW.mem_nhds h₂) fun t ht hu he' =>
    ((he a h₁ _ ht).2.mp (hs _ hu he')).trans e.symm
  obtain ⟨B,hB,hbo,hab⟩ := _root_.mem_nhds_iff.mp (inter_mem (hV.mem_nhds h₁) hp)
  have sub : B ⊆ V := fun _ h => (hB h).1
  refine ⟨(hx _ ha).mpr hz,i,g,B,W,hbo,hW,hab,h₂,of_joint hbo ((joint hV hg).mono sub),
    hm.mono_left sub,?_⟩
  intro x hb t ht
  obtain ⟨hu,he'⟩ := he x (sub hb) t ht
  rw [hx _ hu]
  refine ⟨fun h => he'.mp (hs _ hu h),fun eq => ?_⟩
  obtain ⟨s,hs',hz'⟩ := (hB hb).2
  obtain ⟨hu',he''⟩ := he x (sub hb) s hs'
  rw [eq,← he''.mp (hs _ hu' hz')]
  exact hz'

theorem theorem_1_6_2 (hu : Chapter00.p006_l08 U) (hf : definition_1_1_2 U f)
    (hne : ¬ EqOn f 0 U) :
    let X := {x ∈ U | f x = 0}
    IsOpen {x : X | p042_l43 X x.val} ∧ X ⊆ closure {x | p042_l43 X x} := by
  let X := {x ∈ U | f x = 0}
  refine ⟨p042_l14 X,?_⟩
  rintro a ⟨ha,hz⟩
  rw [_root_.mem_closure_iff]
  intro W hW haW
  by_contra hnone
  let V := U ∩ W
  have hV := hu.1.inter hW
  have hav : a ∈ V := ⟨ha,haW⟩
  have hfv := of_joint hV ((joint hu.1 hf).mono inter_subset_left)
  have vanish (l : List (Fin n)) : definition_1_1_2 V (l.foldr p015_l05 f) ∧
      ∀ x ∈ V, f x = 0 → l.foldr p015_l05 f x = 0 := by
    induction l with
    | nil => exact ⟨hfv,fun _ _ e => e⟩
    | cons i l ih =>
      refine ⟨partial_holo hV ih.1 i,fun x hx e => ?_⟩
      by_contra he
      exact hnone ⟨x,hx.2,graph_of_auxiliary hV hfv ih.1 hx e ih.2
        (fun y hy => show y ∈ X ↔ f y = 0 from ⟨And.right,fun h => ⟨hy.1,h⟩⟩) he⟩
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hav)
  let b : Radius n := ⟨fun _ => r,fun _ => hr⟩
  have sub : closure (definition_1_1_1 a b) ⊆ V := by
    rw [show definition_1_1_1 a b = ball a r from p013_l21 a hr]
    exact closure_ball_subset_closedBall.trans hs
  have H := theorem_1_2_1 ((p015_l90 hV hfv).mono sub)
    (of_joint (box_open a b) ((joint hV hfv).mono (subset_closure.trans sub)))
  have ec : p022_l31 f a = 0 := by
    funext α
    simp [p022_l31,p018_l62,(vanish (word α)).2 _ hav hz]
  apply hne
  refine theorem_1_2_7 hu hf (box_open a b) ⟨a,fun _ => mem_ball_self hr⟩
    (subset_closure.trans (sub.trans inter_subset_left)) ?_
  intro x hx
  simpa [ec,p019_l30] using (H.1 x hx).tsum_eq.symm
abbrev DenseRegularLocus := @theorem_1_6_2

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
