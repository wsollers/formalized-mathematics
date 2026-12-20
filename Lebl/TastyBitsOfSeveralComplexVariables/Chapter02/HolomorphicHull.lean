import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Hulls
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Hartogs
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Cauchy

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Set Metric Filter Complex
open scoped Topology
variable {n : ℕ} {U V K : Set (Space n)} {x : Space n}

-- Quantifying over upper bounds also works for the empty set and
-- for sets on which the modulus is unbounded.
def definition_2_6_1 (U K : Set (Space n)) :=
  {x ∈ U | ∀ f : Space n → ℂ, DifferentiableOn ℂ f U →
    ∀ M : ℝ, (∀ y ∈ K, ‖f y‖ ≤ M) → ‖f x‖ ≤ M}
abbrev HolomorphicHull := @definition_2_6_1

def p098_l96 (U : Set (Space n)) :=
  Chapter00.p006_l08 U ∧ ∀ K, p090_l48 K U → p090_l48 (definition_2_6_1 U K) U
abbrev HolomorphicallyConvex := @p098_l96

lemma hull_restrict (s : V ⊆ U) : definition_2_6_1 V K ⊆ definition_2_6_1 U K :=
  fun _ hx => ⟨s hx.1,fun f df => hx.2 f (df.mono s)⟩

lemma hull_bound_norm (h : p090_l48 K U) : IsCompact (closure (definition_2_6_1 U K)) := by
  obtain ⟨M,b⟩ := h.1.exists_bound_of_continuousOn
    (continuous_id.continuousOn (s := closure K))
  apply Bornology.IsBounded.isCompact_closure
  apply (isBounded_closedBall (x := (0 : Space n)) (r := max 0 M)).subset
  intro z hz
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (le_max_left _ _)]
  intro i
  exact hz.2 (fun w => w i) (by fun_prop) _ (fun w hw =>
    (norm_le_pi_norm w i).trans ((b w (subset_closure hw)).trans (le_max_right _ _)))

lemma hull_nonempty (h : x ∈ closure (definition_2_6_1 U K)) : (closure K).Nonempty := by
  obtain ⟨z,hz⟩ := closure_nonempty_iff.mp ⟨x,h⟩
  by_contra e
  have t := hz.2 (fun _ => 1) (differentiableOn_const _) 0 (fun y hy =>
    (e ⟨y,subset_closure hy⟩).elim)
  simp at t
  exact not_le_of_gt zero_lt_one t

lemma hull_strict (h : p090_l48 K U) (hx : x ∈ closure (definition_2_6_1 U K))
    {f : Space n → ℂ} (d : Differentiable ℂ f) {r : ℝ} (b : ∀ z ∈ U, ‖f z‖ < r) :
    ‖f x‖ < r := by
  obtain ⟨w,hw,m⟩ := h.1.exists_isMaxOn (hull_nonempty hx) d.continuous.norm.continuousOn
  have q : definition_2_6_1 U K ⊆ {z | ‖f z‖ ≤ ‖f w‖} :=
    fun _ hz => hz.2 f d.differentiableOn _ (fun _ hy => m (subset_closure hy))
  exact lt_of_le_of_lt (closure_minimal q (isClosed_le d.continuous.norm continuous_const) hx)
    (b w (h.2 hw))

theorem exercise_2_6_3 {f : Space n → ℂ} (d : Differentiable ℂ f) (h : ‖f x‖ < 1) :
    p098_l96 (connectedComponentIn {z | ‖f z‖ < 1} x) := by
  let W := {z | ‖f z‖ < 1}
  have o : IsOpen W := isOpen_lt d.continuous.norm continuous_const
  have hx : x ∈ W := h
  refine ⟨⟨o.connectedComponentIn,isConnected_connectedComponentIn_iff.mpr hx⟩,fun K hk => ?_⟩
  apply p090_l48.component _ (sep_subset _ _) hx
  refine ⟨hull_bound_norm hk,fun z hz => ?_⟩
  have s := connectedComponentIn_subset W x
  exact hull_strict (hk.into s) (closure_mono (hull_restrict s) hz) d (fun _ hy => hy)
abbrev EntireSublevelComponent := @exercise_2_6_3

theorem exercise_2_6_5 (d : Chapter00.p006_l08 U) (c : Convex ℝ U) : p098_l96 U := by
  refine ⟨d,fun K hk => ⟨hull_bound_norm hk,fun x hx => ?_⟩⟩
  by_contra e
  obtain ⟨L,hL⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) c d.1 e
  have b (z) (hz : z ∈ U) : ‖Complex.exp (L z)‖ < ‖Complex.exp (L x)‖ := by
    rw [Complex.norm_exp,Complex.norm_exp,Real.exp_lt_exp]
    exact hL z hz
  exact lt_irrefl _ (hull_strict hk hx
    (show Differentiable ℂ (fun z => Complex.exp (L z)) by fun_prop) b)
abbrev ConvexHolomorphicHull := @exercise_2_6_5

theorem exercise_2_6_4 (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) (t : ∀ i, r i < 1) :
    definition_2_6_1 (UnitPolydisc n) {z | ∀ i, ‖z i‖ = r i} = {z | ∀ i, ‖z i‖ ≤ r i} ∧
    p098_l96 (UnitPolydisc n) := by
  refine ⟨Subset.antisymm ?_ ?_,exercise_2_6_5 ⟨isOpen_ball,isConnected_ball one_pos⟩
    (convex_ball _ _)⟩
  · intro x hx i
    exact hx.2 (fun z => z i) (by fun_prop) _ (fun z hz => (hz i).le)
  · intro x hx
    refine ⟨p013_l32.mpr fun i => (hx i).trans_lt (t i),fun f df M b => ?_⟩
    let u : Radius n := ⟨fun _ => 1,fun _ => one_pos⟩
    let D (z : Space n) (i : Fin n) := (r i : ℂ) * z i
    have d : Differentiable ℂ D := differentiable_pi.mpr fun i => by unfold D; fun_prop
    have q (z i) : ‖D z i‖ = r i * ‖z i‖ := by simp [D,abs_of_nonneg (hr i)]
    have s : MapsTo D (closure (definition_1_1_1 0 u)) (UnitPolydisc n) := by
      rw [closed_box]
      intro z hz
      apply p013_l32.mpr
      intro i
      rw [q]
      exact (mul_le_of_le_one_right (hr i) (by simpa [u] using hz i)).trans_lt (t i)
    have c := df.continuousOn.comp d.continuous.continuousOn s
    obtain ⟨w,hw,m⟩ := exercise_1_1_3 c
      (of_joint (box_open 0 u) (df.comp d.differentiableOn (s.mono_left subset_closure)))
    let y (i : Fin n) := x i / (r i : ℂ)
    have ey : D y = x := by
      funext i
      by_cases e : r i = 0
      · have a := hx i; rw [e, norm_le_zero_iff] at a; simp [D,y,a,e]
      · exact mul_div_cancel₀ _ (by exact_mod_cast e)
    have hy : y ∈ closure (definition_1_1_1 0 u) := by
      rw [closed_box]
      intro i
      simp only [mem_closedBall,Pi.zero_apply,dist_zero_right,y,u,norm_div,norm_real,
        Real.norm_eq_abs,abs_of_nonneg (hr i)]
      rcases (hr i).eq_or_lt with e|e
      · simp [← e]
      · exact (div_le_one e).mpr (hx i)
    rw [← ey]
    exact (m hy).trans (b _ (fun i => by rw [q,show ‖w i‖ = 1 by simpa [u] using hw i,mul_one]))
abbrev TorusFillsPolydisc := @exercise_2_6_4

theorem exercise_2_6_6 {I : Set (Fin n)} (hi : I.Nonempty) (hj : Iᶜ.Nonempty)
    {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    ¬ p098_l96 (p049_l09 I a b) := by
  intro h
  obtain ⟨i,ii⟩ := hi
  obtain ⟨j,jj⟩ := hj
  obtain ⟨r,hr,rl⟩ := exists_between (max_lt ha.2 hb.2)
  have ra := (le_max_left a b).trans_lt hr
  have rb := (le_max_right a b).trans_lt hr
  let K := {z : Space n | ∀ i, ‖z i‖ = r}
  have k : IsCompact K := by
    have e : K = Set.pi univ (fun _ => sphere (0 : ℂ) r) := by
      ext z; simp [K,Set.mem_pi,mem_sphere]
    rw [e]; exact isCompact_univ_pi fun _ => isCompact_sphere _ _
  have sub : K ⊆ p049_l09 I a b := fun z hz =>
    ⟨p013_l32.mpr fun l => (hz l).trans_lt rl,.inl fun l _ => ra.trans_eq (hz l).symm⟩
  have bnd := h.2 K (by rw [p090_l48,k.isClosed.closure_eq]; exact ⟨k,sub⟩)
  let x (t : ℝ) : Space n := Pi.single j (t : ℂ)
  have lin : Continuous x := by
    apply continuous_pi
    intro l
    by_cases e : l = j
    · subst l; simp [x]; fun_prop
    · simp [x,Pi.single_apply,e] <;> fun_prop
  have hit : x b ∈ p049_l09 I a b := by
    apply bnd.2
    apply mem_closure_iff_nhdsWithin_neBot.mpr
    have m : Tendsto x (𝓝[<] b) (𝓝[definition_2_6_1 (p049_l09 I a b) K] x b) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨lin.continuousAt.continuousWithinAt.tendsto,?_⟩
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb.1)] with t ht pt
      have bt (l) : ‖x t l‖ < b := by
        by_cases e : l = j
        · subst l; simpa [x,abs_of_pos pt] using (show t < b from ht)
        · simp [x,Pi.single_apply,e,hb.1]
      refine ⟨⟨p013_l32.mpr fun l => (bt l).trans hb.2,.inr fun l _ => bt l⟩,?_⟩
      intro f df M e
      obtain ⟨_,F,dF,eq⟩ := theorem_2_1_4 I a b ha hb df
      have m : x t ∈ definition_2_6_1 (UnitPolydisc n) K := by
        rw [(exercise_2_6_4 (fun _ : Fin n => r) (fun _ => (ha.1.trans ra).le) (fun _ => rl)).1]
        exact fun l => ((bt l).trans rb).le
      rw [← eq ⟨m.1,.inr fun l _ => bt l⟩]
      exact m.2 _ dF M fun z hz => by rw [eq (sub hz)]; exact e z hz
    exact m.neBot
  rcases hit.2 with h|h
  · have ne : i ≠ j := fun e => jj (e ▸ ii)
    simpa [x,Pi.single_apply,ne,not_lt.mpr ha.1.le] using h i ii
  · simpa [x,abs_of_pos hb.1] using h j jj
abbrev FigureNotHolomorphicallyConvex := @exercise_2_6_6

theorem exercise_2_6_7 (h : p098_l96 U) {f : Space n → ℂ}
    (df : DifferentiableOn ℂ f U) (ne : ¬ EqOn f 0 U) : p098_l96 (regularSet U f) := by
  have hf := of_joint h.1.1 df
  have e : (regularSet U f).Nonempty := by
    by_contra hn
    exact ne fun x hx => Classical.byContradiction fun he => hn ⟨x,hx,he⟩
  refine ⟨⟨(p041_l37 h.1 hf ne).1,e,exercise_1_6_5 h.1 hf⟩,fun K hk => ?_⟩
  have s : regularSet U f ⊆ U := inter_subset_left
  have v := (h.2 _ (hk.into s)).mono (hull_restrict s)
  refine ⟨v.1,fun x hx => ⟨v.2 hx,?_⟩⟩
  have d : DifferentiableOn ℂ (fun z => (f z)⁻¹) (regularSet U f) :=
    (df.mono s).inv (fun _ hz => hz.2)
  obtain ⟨M,b⟩ := hk.1.exists_bound_of_continuousOn (d.continuousOn.mono hk.2)
  have q (z) (hz : z ∈ definition_2_6_1 (regularSet U f) K) : 1 ≤ M * ‖f z‖ := by
    have l := hz.2 _ d M (fun y hy => b y (subset_closure hy))
    have k := mul_le_mul_of_nonneg_right l (norm_nonneg (f z))
    rwa [norm_inv,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1.2)] at k
  haveI : (𝓝[definition_2_6_1 (regularSet U f) K] x).NeBot :=
    mem_closure_iff_clusterPt.mp hx
  have t := (df.continuousOn x (v.2 hx)).mono
    (show definition_2_6_1 (regularSet U f) K ⊆ U from fun _ hz => s hz.1)
  have k : 1 ≤ M * ‖f x‖ :=
    ge_of_tendsto (tendsto_const_nhds.mul t.norm) (eventually_mem_nhdsWithin.mono q)
  intro he
  change f x = 0 at he
  simp [he] at k
  exact not_le_of_gt zero_lt_one k
abbrev HolomorphicDeleteZeroSet := @exercise_2_6_7

lemma hull_push {F : Space n → Space n} (m : MapsTo F U V)
    (d : DifferentiableOn ℂ F U) :
    MapsTo F (definition_2_6_1 U K) (definition_2_6_1 V (F '' K)) := by
  intro x hx
  exact ⟨m hx.1,fun f df M b => hx.2 _ (df.comp d m) M
    (fun _ hy => b _ (mem_image_of_mem F hy))⟩

lemma transport_hull {F G : Space n → Space n} (a : Chapter00.p006_l08 U)
    (b : p098_l96 V) (f : DifferentiableOn ℂ F U) (g : DifferentiableOn ℂ G V)
    (u : MapsTo F U V) (v : MapsTo G V U) (e : LeftInvOn G F U) : p098_l96 U := by
  refine ⟨a,fun K hk => ((b.2 _ (hk.image f.continuousOn u)).image g.continuousOn v).mono ?_⟩
  exact fun x hx => ⟨F x,hull_push u f hx,e hx.1⟩

theorem exercise_2_6_8 (h : p032_l27 U V) : p098_l96 U ↔ p098_l96 V := by
  obtain ⟨a,b,F,G,d,e,u,v,l,r⟩ := h
  have f := (map_iff a.1).mp d
  have g := (map_iff b.1).mp e
  exact ⟨fun k => transport_hull b k g f v u r,fun k => transport_hull a k f g u v l⟩
abbrev BiholomorphicHullConvexity := @exercise_2_6_8

theorem exercise_2_6_11 (a : p098_l96 U) (b : p098_l96 V) (hx : x ∈ U ∩ V) :
    p098_l96 (connectedComponentIn (U ∩ V) x) := by
  have s := connectedComponentIn_subset (U ∩ V) x
  have u := s.trans inter_subset_left
  have v := s.trans inter_subset_right
  refine ⟨⟨(a.1.1.inter b.1.1).connectedComponentIn,isConnected_connectedComponentIn_iff.mpr hx⟩,
    fun K hk => ?_⟩
  apply p090_l48.component _ (sep_subset _ _) hx
  exact ⟨hull_bound_norm hk,subset_inter ((a.2 _ (hk.into u)).mono (hull_restrict u)).2
    ((b.2 _ (hk.into v)).mono (hull_restrict v)).2⟩
abbrev HolomorphicHullIntersection := @exercise_2_6_11

theorem p100_l03 (n : ℕ) :
    p098_l96 (univ : Set (Space n)) ∧ definition_2_1_1 (univ : Set (Space n)) :=
  ⟨exercise_2_6_5 ⟨isOpen_univ,isConnected_univ⟩ convex_univ,
    exercise_2_1_7 ⟨isOpen_univ,isConnected_univ⟩ convex_univ⟩
abbrev EntireHolomorphicDomain := p100_l03

theorem exercise_2_6_14 (hx : x ∈ U) (outside : x ∉ definition_2_6_1 U K)
    {ε : ℝ} (he : 0 < ε) (B : ℝ) :
    ∃ f : Space n → ℂ, DifferentiableOn ℂ f U ∧ (∀ z ∈ K, ‖f z‖ ≤ ε) ∧ B ≤ ‖f x‖ := by
  have h : ¬ ∀ f : Space n → ℂ, DifferentiableOn ℂ f U →
      ∀ M : ℝ, (∀ y ∈ K, ‖f y‖ ≤ M) → ‖f x‖ ≤ M := fun t => outside ⟨hx,t⟩
  push Not at h
  obtain ⟨g,d,M,b,w⟩ := h
  by_cases e : K.Nonempty
  · obtain ⟨y,hy⟩ := e
    have hm := (norm_nonneg _).trans (b y hy)
    obtain ⟨r,rM,rx⟩ := exists_between w
    have hr := hm.trans_lt rM
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (B/ε) ((one_lt_div hr).mpr rx)
    refine ⟨fun z => (ε:ℂ) * (g z / (r:ℂ))^k,by fun_prop,?_,?_⟩
    · intro z hz
      rw [norm_mul,norm_pow,norm_div,norm_real,norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_pos he,abs_of_pos hr]
      exact mul_le_of_le_one_right he.le (pow_le_one₀ (by positivity)
        ((div_le_one hr).mpr ((b z hz).trans rM.le)))
    · rw [norm_mul,norm_pow,norm_div,norm_real,norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_pos he,abs_of_pos hr,mul_comm]
      exact ((div_lt_iff₀ he).mp hk).le
  · exact ⟨fun _ => (B:ℂ),differentiableOn_const _,fun z hz => (e ⟨z,hz⟩).elim,
      by simpa using le_abs_self B⟩
abbrev AmplifyHullSeparation := @exercise_2_6_14

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
