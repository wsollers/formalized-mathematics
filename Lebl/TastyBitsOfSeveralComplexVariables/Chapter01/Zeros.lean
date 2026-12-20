import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Extension
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Filter Metric Complex Function
open scoped Topology ContDiff
variable {n : ℕ} {U : Set (Space n)} {f : Space n → ℂ}

lemma zero_inside {h : ℂ → ℂ} {a : ℂ} {r d : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ h (closedBall a r)) (ha : ‖h a‖ < d)
    (hb : ∀ t ∈ sphere a r, d ≤ ‖h t‖) : ∃ t ∈ closedBall a r, h t = 0 := by
  by_contra! hn
  have hi := hd.inv hn
  have hcInv : DiffContOnCl ℂ (fun z => (h z)⁻¹) (ball a r) :=
    ⟨hi.mono ball_subset_closedBall, hi.continuousOn.mono closure_ball_subset_closedBall⟩
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcInv (C := d⁻¹)
    (by
      rw [frontier_ball _ hr.ne']
      intro t ht
      rw [norm_inv]
      simpa only [one_div] using one_div_le_one_div_of_le
        (show 0 < d by linarith [norm_nonneg (h a)]) (hb t ht))
    (subset_closure (mem_ball_self hr))
  rw [norm_inv] at hm
  exact (inv_strictAnti₀ (norm_pos_iff.mpr (hn a (mem_closedBall_self hr.le))) ha).not_ge hm

lemma min_circle {h : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn h (sphere a r)) (hn : ∀ z ∈ sphere a r, h z ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ sphere a r, 2*d ≤ ‖h t‖ := by
  have hne : (sphere a r).Nonempty := ⟨a + r, by simp [mem_sphere, dist_eq_norm_sub,
    abs_of_pos hr]⟩
  obtain ⟨z,hz,hm⟩ := (isCompact_sphere a r).exists_isMinOn hne hc.norm
  exact ⟨‖h z‖/2, half_pos (norm_pos_iff.mpr (hn z hz)), fun t ht => by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact hm ht⟩

theorem exercise_1_2_16 (hu : Chapter00.p006_l08 U) {F : ℕ → Space n → ℂ}
    (hh : ∀ k, definition_1_1_2 U (F k)) (hn : ∀ k, ∀ x ∈ U, F k x ≠ 0)
    (ht : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn F f atTop K) :
    EqOn f 0 U ∨ ∀ x ∈ U, f x ≠ 0 := by
  by_cases he : EqOn f 0 U
  · exact Or.inl he
  right
  intro a ha hz
  have hf := (exercise_1_2_5 hu.1 ht hh).1
  obtain ⟨v,hv⟩ := p041_l03 hu hf he ha
  let L := line a v
  have hc := (line_diff a v).continuous
  obtain ⟨W,hW,hw⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hv
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hW
    (hc.continuousAt.preimage_mem_nhds (hu.1.mem_nhds
      (show L 0 ∈ U by simpa [L,line]))))
  have hL : MapsTo L (closedBall 0 r) U := fun _ h => (hs h).2
  obtain ⟨d,hd,hb⟩ := min_circle hr ((p015_l90 hu.1 hf).comp hc.continuousOn
    (hL.mono_left sphere_subset_closedBall)) (fun t h =>
      (hw ⟨(hs (sphere_subset_closedBall h)).1, by
        simp only [mem_compl_iff, mem_singleton_iff]; rintro rfl
        simp [mem_sphere,hr.ne] at h⟩).2)
  obtain ⟨k,hk⟩ := (Metric.tendstoUniformlyOn_iff.mp
    (ht _ hL.image_subset ((isCompact_closedBall _ _).image hc)) d hd).exists
  obtain ⟨t,htr,hz'⟩ := zero_inside hr ((joint hu.1 (hh k)).comp
    (line_diff a v).differentiableOn hL)
    (by simpa [L,line,hz] using hk _ (mem_image_of_mem L (mem_closedBall_self hr.le)))
    (by
      intro t ht'
      have e := hk _ (mem_image_of_mem L (sphere_subset_closedBall ht'))
      change d ≤ ‖F k (L t)‖
      have e' : 2*d ≤ ‖f (L t)‖ := hb t ht'
      rw [dist_eq_norm_sub] at e
      linarith [norm_sub_norm_le (f (L t)) (F k (L t))])
  exact hn k _ (hL htr) hz'
abbrev Hurwitz := @exercise_1_2_16

private lemma no_norm_max (z : ℂ) : ¬ IsLocalMax norm z := by
  intro h
  have e : ∀ᶠ w in 𝓝 z, w = z := Complex.eventually_eq_of_isLocalMax_norm
    (f := id) (Eventually.of_forall fun _ => differentiableAt_id) h
  obtain ⟨w,hw,hn⟩ := ((e.filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact hn hw

-- Maximize two coordinates successively. On the second axis a whole
-- germ of zeros is impossible, and an isolated zero persists when the
-- first coordinate is moved beyond its maximum.
theorem exercise_1_6_6 (hn : 2 ≤ n) (hu : IsOpen U) (hf : definition_1_1_2 U f)
    (he : {z ∈ U | f z = 0}.Nonempty) : ¬ IsCompact {z ∈ U | f z = 0} := by
  intro hk
  let K := {z ∈ U | f z = 0}
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  obtain ⟨b,hb,hm⟩ := hk.exists_isMaxOn he (continuous_apply i).norm.continuousOn
  let S := {z : Space n | z i = b i}
  have hs : IsClosed S := isClosed_eq (continuous_apply i) continuous_const
  obtain ⟨a,⟨ha,hai⟩,hm'⟩ := (hk.inter_right hs).exists_isMaxOn
    ⟨b,hb,rfl⟩ (continuous_apply j).norm.continuousOn
  let L (s t : ℂ) := update (update a i s) j t
  have hL : Continuous (fun p : ℂ × ℂ => L p.1 p.2) := by
    refine continuous_pi fun l => ?_
    by_cases e : l = j <;> by_cases e' : l = i <;>
      simp [L,e,e',update_of_ne] <;> fun_prop
  have hs' : L (a i) = fun t => update a j t := by simp [L]
  have ha' : L (a i) (a j) = a := by simp [hs']
  let W := L (a i) ⁻¹' U
  have ho : IsOpen W := hu.preimage (by rw [hs']; exact (update_diff a j).continuous)
  have hw : a j ∈ W := by simpa [W,ha'] using ha.1
  have ha'' : AnalyticAt ℂ (f ∘ L (a i)) (a j) :=
    ((joint hu hf).comp (show Differentiable ℂ (L (a i)) by
      rw [hs']; exact update_diff a j).differentiableOn (mapsTo_preimage _ _)).analyticOnNhd ho _ hw
  have hz := ha''.eventually_eq_zero_or_eventually_ne_zero.resolve_left (by
    intro e
    apply no_norm_max (a j)
    filter_upwards [ho.mem_nhds hw, e] with t ht ht'
    simpa [hs'] using (hm' (show L (a i) t ∈ K ∩ S from
      ⟨⟨ht,ht'⟩, by simp [S,L,update_of_ne hij,show a i = b i from hai]⟩)))
  obtain ⟨T,hT,hz'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hz
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ho.mem_nhds hw) hT)
  have hdisc : MapsTo (L (a i)) (closedBall (a j) r) U := fun _ ht => (hsub ht).1
  obtain ⟨d,hd,hb'⟩ := min_circle hr ((p015_l90 hu hf).comp
    (show Continuous (L (a i)) by rw [hs']; exact (update_diff a j).continuous).continuousOn
    (hdisc.mono_left sphere_subset_closedBall)) (fun t ht =>
      hz' ⟨(hsub (sphere_subset_closedBall ht)).2, by
        simp only [mem_compl_iff, mem_singleton_iff]; rintro rfl
        simp [mem_sphere,hr.ne] at ht⟩)
  have tube : ∀ᶠ s in 𝓝 (a i), ∀ t ∈ closedBall (a j) r, L s t ∈ U :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun t ht =>
      hL.continuousAt.preimage_mem_nhds (hu.mem_nhds (hdisc ht))
  have boundary : ∀ᶠ s in 𝓝 (a i), ∀ t ∈ sphere (a j) r, d < ‖f (L s t)‖ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro t ht
    exact (((p015_l90 hu hf).continuousAt (hu.mem_nhds
      (hdisc (sphere_subset_closedBall ht)))).comp (x := (a i,t)) hL.continuousAt).norm.eventually
        (lt_mem_nhds (by have := hb' t ht; simp only [comp_apply] at *; linarith))
  have center : ∀ᶠ s in 𝓝 (a i), ‖f (L s (a j))‖ < d := by
    have h : ContinuousAt (fun s => L s (a j)) (a i) :=
      hL.continuousAt.comp (x := a i) (f := fun s => (s,a j)) (by fun_prop)
    exact (((p015_l90 hu hf).continuousAt (hu.mem_nhds
      (hdisc (mem_closedBall_self hr.le)))).comp (x := a i) h).norm.eventually
        (gt_mem_nhds (by simp [ha',ha.2,hd]))
  apply no_norm_max (a i)
  filter_upwards [tube,boundary,center] with s hU hB hC
  obtain ⟨t,ht,he⟩ := zero_inside hr
    ((joint hu hf).comp (update_diff (update a i s) j).differentiableOn hU)
    hC (fun _ ht => (hB _ ht).le)
  simpa [L, update_of_ne hij, show a i = b i from hai] using
    (hm (show L s t ∈ K from ⟨hU _ ht,he⟩))
abbrev NoncompactZeroSet := @exercise_1_6_6

theorem exercise_1_2_21 (hn : 2 ≤ n) (hu : IsOpen U) (hf : definition_1_1_2 U f)
    {a} (ha : a ∈ U) (he : f a = 0) : ∃ᶠ z in 𝓝[≠] a, f z = 0 := by
  by_contra h
  obtain ⟨T,hT,hne⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (not_frequently.mp h)
  let V := interior T ∩ U
  have hv : IsOpen V := isOpen_interior.inter hu
  have ha' : a ∈ V := ⟨mem_interior_iff_mem_nhds.mpr hT,ha⟩
  apply exercise_1_6_6 hn hv (of_joint hv ((joint hu hf).mono inter_subset_right)) ⟨a,ha',he⟩
  have e : {z ∈ V | f z = 0} = {a} :=
    Subset.antisymm (fun z hz => by
      by_contra hza; exact hne ⟨interior_subset hz.1.1,hza⟩ hz.2)
      (singleton_subset_iff.mpr ⟨ha',he⟩)
  rw [e]; exact isCompact_singleton
abbrev ZerosAccumulate := @exercise_1_2_21

theorem exercise_1_4_7 [NeZero n] (hu : Chapter00.p006_l08 U)
    (hf : definition_1_1_2 U f) (hp : properOn U Chapter00.UnitDisc f) : n = 1 := by
  obtain ⟨a,ha⟩ := hu.2.nonempty
  by_contra he
  have hn : 2 ≤ n := by have := NeZero.ne n; omega
  apply exercise_1_6_6 hn hu.1 (of_joint hu.1 ((joint hu.1 hf).sub_const (f a)))
    ⟨a,ha,sub_self _⟩
  simpa [sub_eq_zero,Set.ext_iff,Set.inter_def,Set.preimage] using
    hp.2.2 {f a} (singleton_subset_iff.mpr (hp.2.1 ha)) isCompact_singleton
abbrev ProperToDiscHasDimensionOne := @exercise_1_4_7

private lemma indicator_holo {A B : Set (Space n)} (ho : IsOpen U)
    (ha : IsOpen A) (hb : IsOpen B) (hc : U ⊆ A ∪ B) (hd : U ∩ (A ∩ B) = ∅) :
    definition_1_1_2 U (A.indicator (fun _ => (1:ℂ))) := by
  classical
  apply of_joint ho
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  rcases hc hx with e | e
  · refine (differentiableAt_const (1:ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [ha.mem_nhds e] with y hy using indicator_of_mem hy _
  · refine (differentiableAt_const (0:ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hx,hb.mem_nhds e] with y hy hy'
    exact indicator_of_notMem (fun h => Set.notMem_empty y
      (hd ▸ (show y ∈ U ∩ (A ∩ B) from ⟨hy,h,hy'⟩))) _

private lemma zero_product_iff (ho : IsOpen U) :
    IsPreconnected U ↔ ∀ f g, definition_1_1_2 U f → definition_1_1_2 U g →
      EqOn (f*g) 0 U → EqOn f 0 U ∨ EqOn g 0 U := by
  classical
  constructor
  · intro hc f g hf hg he
    rcases U.eq_empty_or_nonempty with h | h
    · exact Or.inl (by simp [h])
    exact p027_l24 ⟨ho,h,hc⟩ hf hg he
  intro h
  refine isPreconnected_iff_subset_of_disjoint.mpr fun A B ha hb hc hd => ?_
  have hf := indicator_holo ho ha hb hc hd
  have hg := indicator_holo ho hb ha (by rwa [union_comm]) (by rwa [inter_comm B])
  rcases h _ _ hf hg (by
    intro x hx
    by_cases e : x ∈ A
    · have h' : x ∉ B := fun h' => Set.notMem_empty x (hd ▸
        (show x ∈ U ∩ (A ∩ B) from ⟨hx,e,h'⟩))
      simp [h']
    · simp [e]) with hf' | hg'
  · exact Or.inr fun x hx => (hc hx).resolve_left fun h => by simpa [h] using hf' hx
  · exact Or.inl fun x hx => (hc hx).resolve_right fun h => by simpa [h] using hg' hx

-- The zero ring on the empty open set satisfies the implication about
-- products, but is not an integral domain.
theorem exercise_1_2_19 (ho : IsOpen U) :
    (IsPreconnected U ↔ ∀ f g, definition_1_1_2 U f → definition_1_1_2 U g →
      EqOn (f*g) 0 U → EqOn f 0 U ∨ EqOn g 0 U) ∧
    (IsConnected U ↔ IsDomain (definition_1_2_9 U ho)) := by
  let R := definition_1_2_9 U ho
  refine ⟨zero_product_iff ho,?_⟩
  constructor
  · intro hc
    obtain ⟨x,hx⟩ := hc.nonempty
    letI : Nontrivial R := ⟨⟨0,1,fun e => zero_ne_one
      (show (0 : ℂ) = 1 from congrArg (fun a : R => a.val ⟨x,hx⟩) e)⟩⟩
    letI : NoZeroDivisors R := by
      constructor
      intro a b e
      obtain ⟨f,hf,ef⟩ := a.property
      obtain ⟨g,hg,eg⟩ := b.property
      have he : EqOn (f*g) 0 U := by
        intro y hy
        let z : U := ⟨y,hy⟩
        change f z * g z = 0
        rw [ef,eg]
        exact congrArg (fun c : R => c.val z) e
      rcases p027_l24 ⟨ho,hc⟩ hf hg he with h|h
      · exact Or.inl (Subtype.ext (funext fun z => (ef z).symm.trans (h z.property)))
      · exact Or.inr (Subtype.ext (funext fun z => (eg z).symm.trans (h z.property)))
    exact NoZeroDivisors.to_isDomain R
  · intro hd
    letI : IsDomain R := hd
    refine ⟨?_,(zero_product_iff ho).mpr ?_⟩
    · by_contra h
      exact (zero_ne_one : (0 : R) ≠ 1)
        (Subtype.ext (funext fun x => (h ⟨x.val,x.property⟩).elim))
    · intro f g hf hg he
      let a : R := ⟨fun x => f x, f,hf,fun _ => rfl⟩
      let b : R := ⟨fun x => g x, g,hg,fun _ => rfl⟩
      have e : a*b = 0 := Subtype.ext (funext fun x => he x.property)
      rcases mul_eq_zero.mp e with h|h
      · exact Or.inl fun x hx => congrArg (fun c : R => c.val ⟨x,hx⟩) h
      · exact Or.inr fun x hx => congrArg (fun c : R => c.val ⟨x,hx⟩) h
abbrev ConnectednessAndZeroDivisors := @exercise_1_2_19

theorem exercise_1_6_5 (hu : Chapter00.p006_l08 U) (hf : definition_1_1_2 U f) :
    IsPreconnected (regularSet U f) := by
  classical
  by_cases e : EqOn f 0 U
  · have h : regularSet U f = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hz => hz.2 (e hz.1)
    rw [h]; exact isPreconnected_empty
  obtain ⟨ho, dense⟩ := p041_l37 hu hf e
  refine isPreconnected_iff_subset_of_disjoint.mpr fun A B ha hb hc hd => ?_
  obtain ⟨G,hG,hg,_⟩ := theorem_1_6_1 hu hf e (indicator_holo ho ha hb hc hd)
    (fun _ _ => ⟨1, Eventually.of_forall fun y => by
      by_cases h : y ∈ A <;> simp [h]⟩)
  by_cases h : regularSet U f ⊆ B
  · exact Or.inr h
  obtain ⟨a,ha',he⟩ := not_subset.mp h
  have eq : EqOn G (fun _ => 1) U := by
    refine p025_l23 hu hG (of_joint hu.1 (differentiableOn_const _)) ha'.1 ?_
    filter_upwards [ho.mem_nhds ha', ha.mem_nhds ((hc ha').resolve_right he)] with z hz hz'
    simpa [hz'] using hg hz
  left
  intro z hz
  by_contra hn
  have h' : G z = 0 := by simpa [hn] using hg hz
  exact one_ne_zero ((eq hz.1).symm.trans h')
abbrev NonzeroLocusPreconnected := @exercise_1_6_5

theorem remark_1_6_5 {S : Set (Fin n → ℝ)} (hs : IsClosed S) :
    ∃ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ ∀ x, f x = 0 ↔ x ∈ S := by
  obtain ⟨f,he,hf,_⟩ := hs.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  exact ⟨f,hf,fun x => by simpa [Function.mem_support] using
    (not_congr (Set.ext_iff.mp he x))⟩
abbrev SmoothClosedZeroSet := @remark_1_6_5

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
