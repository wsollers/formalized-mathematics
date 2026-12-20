import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Logarithms
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.Connected.TotallyDisconnected

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Complex Set Filter Function Metric
open scoped Topology

-- For two sets, the reverse transition is the negative and all diagonal
-- terms are zero. There is only one independent difference to prescribe.
def exercise_4_6_3_data (U V : Set ℂ) (h : ℂ → ℤ) :=
  ∃ f g : ℂ → ℤ, ContinuousOn f U ∧ ContinuousOn g V ∧
    EqOn (fun z => f z - g z) h (U ∩ V)
abbrev IntegralTwoPatchSplitting := exercise_4_6_3_data

theorem exercise_4_6_3 :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ U ∪ V = {0}ᶜ ∧
      ∃ h : ℂ → ℤ, ContinuousOn h (U ∩ V) ∧ ¬ exercise_4_6_3_data U V h := by
  let V := {z : ℂ | -z ∈ slitPlane}
  let h (z : ℂ) : ℤ := if 0 < z.im then 1 else 0
  have m : slitPlane ∪ V = {0}ᶜ := by
    ext z
    simp only [mem_union,V,mem_setOf_eq,mem_slitPlane_iff,neg_re,neg_im,neg_ne_zero,
      mem_compl_iff,mem_singleton_iff]
    constructor
    · rintro q rfl; simp at q
    intro ne
    by_cases t : z.im = 0
    · have nz : z.re ≠ 0 := fun e => ne (Complex.ext e t)
      rcases lt_or_gt_of_ne nz with l|l
      · exact .inr (.inl (neg_pos.mpr l))
      exact .inl (.inl l)
    exact .inl (.inr t)
  have c : IsPreconnected slitPlane :=
    (starConvex_one_slitPlane.isPathConnected (by simp)).isConnected.isPreconnected
  have v : IsPreconnected V := by
    have e : V = Neg.neg '' slitPlane := by ext z; simp [V]
    rw [e]
    exact c.image _ continuous_neg.continuousOn
  refine ⟨slitPlane,V,isOpen_slitPlane,isOpen_slitPlane.preimage continuous_neg,m,
    h,fun z hz => ?_,?_⟩
  · have n : z.im ≠ 0 := by
      have a := mem_slitPlane_iff.mp hz.1
      have b := mem_slitPlane_iff.mp hz.2
      intro t
      simp [t] at a b
      linarith
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne n with t|t
    · apply (continuousAt_const (y := (0:ℤ))).congr
      filter_upwards [continuous_im.continuousAt.preimage_mem_nhds (gt_mem_nhds t)] with w hw
      simp [h,not_lt.mpr (show w.im < 0 from hw).le]
    apply (continuousAt_const (y := (1:ℤ))).congr
    filter_upwards [continuous_im.continuousAt.preimage_mem_nhds (lt_mem_nhds t)] with w hw
    simp [h,show 0 < w.im from hw]
  rintro ⟨f,g,a,b,e⟩
  have p : I ∈ slitPlane ∩ V := by simp [V,mem_slitPlane_iff]
  have q : -I ∈ slitPlane ∩ V := by simp [V,mem_slitPlane_iff]
  have t := e p
  have t' := e q
  dsimp only at t t'
  rw [c.constant a p.1 q.1,v.constant b p.2 q.2,t'] at t
  norm_num [h] at t
abbrev NontrivialIntegralTransition := exercise_4_6_3

-- A positive order is specified by a local monomial times a unit. No
-- enumeration is needed: relative discreteness supplies the open cover.
theorem exercise_4_6_6 {U S : Set (Space 1)} (o : IsOpen U) (s : S ⊆ U)
    (iso : ∀ x ∈ U, ∃ W ∈ 𝓝 x, ∀ y ∈ W, y ∈ S → y = x)
    (m : Space 1 → ℕ) (pos : ∀ x ∈ S, 0 < m x)
    (solve : ∀ (A : Cover U U) h, definition_4_6_7 A h → p154_l32 A h) :
    ∃ F, DifferentiableOn ℂ F U ∧ (∀ x ∈ U, F x = 0 ↔ x ∈ S) ∧
      ∀ x ∈ S, ∃ a : Space 1 → ℂ, DifferentiableAt ℂ a x ∧ a x ≠ 0 ∧
        F =ᶠ[𝓝 x] fun z => (z 0 - x 0) ^ m x * a z := by
  classical
  have localSet (i : U) : ∃ W, IsOpen W ∧ i.val ∈ W ∧ W ⊆ U ∧ ∀ y ∈ W, y ∈ S → y = i.val := by
    obtain ⟨D,d,l⟩ := iso i i.property
    obtain ⟨W,t,w,a⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds i.property) d)
    exact ⟨W,w,a,t.trans inter_subset_left,fun y hy => l y (t hy).2⟩
  choose W w pt sub uniq using localSet
  let A : Cover U U := ⟨W,w,sub,fun x hx => ⟨⟨x,hx⟩,pt _⟩⟩
  let r (i : U) (z : Space 1) := if i.val ∈ S then (z 0 - i.val 0)^m i.val else (1:ℂ)
  have d (i) : Differentiable ℂ (r i) := by
    unfold r
    by_cases h : i.val ∈ S <;> simp only [h,if_true,if_false] <;> fun_prop
  have eq (i : U) (x) (hx : x ∈ W i) : r i x = 0 ↔ x ∈ S := by
    constructor
    · intro he
      by_cases h : i.val ∈ S
      · have e : x 0 = i.val 0 := by
          by_contra z
          exact pow_ne_zero _ (sub_ne_zero.mpr z) (by simpa [r,h] using he)
        have t : x = i.val := by funext j; rw [Subsingleton.elim j 0,e]
        rwa [t]
      simp [r,h] at he
    intro h
    have y := uniq i x hx h
    subst x
    simp [r,h,zero_pow (pos _ h).ne']
  let h (i j : U) (x : Space 1) := if i = j then 1 else r i x / r j x
  have off {i j : U} (ne : i ≠ j) {x} (p : x ∈ W i) (q : x ∈ W j) : r i x ≠ 0 := by
    intro a
    have hx := (eq i x p).mp a
    exact ne (Subtype.ext ((uniq i x p hx).symm.trans (uniq j x q hx)))
  have relation (i j) (x) (p : x ∈ W i) (q : x ∈ W j) : r i x = r j x * h i j x := by
    by_cases a : i = j
    · subst j; simp [h]
    simp [h,a,mul_div_cancel₀ _ (off (Ne.symm a) q p)]
  have unit (i j) (x) (p : x ∈ W i) (q : x ∈ W j) : h i j x ≠ 0 := by
    by_cases a : i = j
    · simp [h,a]
    simpa [h,a] using div_ne_zero (off a p q) (off (Ne.symm a) q p)
  have inv (i j) (x) (p : x ∈ W i) (q : x ∈ W j) : h i j x * h j i x = 1 := by
    by_cases a : i = j
    · simp [h,a]
    simp only [h,if_neg a,if_neg (Ne.symm a)]
    field_simp [off a p q,off (Ne.symm a) q p]
  have data : definition_4_6_7 A h := by
    refine ⟨fun i j => ?_,fun i j x p q => ⟨unit i j x p q,inv i j x p q⟩,fun i j k x p q t => ?_⟩
    · by_cases a : i = j
      · simp [h,a,differentiableOn_const]
      simp only [h,if_neg a]
      simp only [div_eq_mul_inv]
      exact (d i).differentiableOn.mul ((d j).differentiableOn.inv (fun _ hx => off (Ne.symm a) hx.2 hx.1))
    by_cases a : i = j
    · subst j
      rw [show h i i x = 1 by simp [h],one_mul,inv i k x p t]
    apply mul_left_cancel₀ (off a p q)
    calc
      _ = r k x * h j k x * h i j x := by rw [relation k i x t p]; ring
      _ = _ := by rw [← relation j k x q t,← relation i j x p q,mul_one]
  obtain ⟨f,l,u,b⟩ := solve A h data
  obtain ⟨F,e⟩ := glue W (fun i x => r i x / f i x) (by
    intro i j x hx
    dsimp only
    rw [relation i j x hx.1 hx.2,← b i j hx]
    field_simp [u i x hx.1,u j x hx.2])
  refine ⟨F,fun x hx => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · let i : U := ⟨x,hx⟩
    have t : DifferentiableOn ℂ F (W i) := by
      apply DifferentiableOn.congr _ (e i)
      simp only [div_eq_mul_inv]
      exact (d i).differentiableOn.mul ((l i).inv (u i))
    exact (t.differentiableAt ((w i).mem_nhds (pt i))).differentiableWithinAt
  · let i : U := ⟨x,hx⟩
    rw [e i (pt i),div_eq_zero_iff,eq i x (pt i),or_iff_left (u i x (pt i))]
  let i : U := ⟨x,s hx⟩
  refine ⟨fun z => (f i z)⁻¹,((l i).differentiableAt ((w i).mem_nhds (pt i))).inv
    (u i x (pt i)),inv_ne_zero (u i x (pt i)),?_⟩
  filter_upwards [(w i).mem_nhds (pt i)] with z hz
  simp [e i hz,r,i,hx,div_eq_mul_inv]
abbrev PrescribeDiscreteOrders := @exercise_4_6_6

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
