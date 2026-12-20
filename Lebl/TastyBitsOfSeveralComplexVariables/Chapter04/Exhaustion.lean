import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Local

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Set Function Filter Metric
open scoped ContDiff Topology
variable {n q : ℕ} {a : Space n} {U V : Set (Space n)}

theorem p144_l12 (h : p022_l06 a U) :
    ∃ r : ℕ → Radius n, (∀ k i, (r k).val i < (r (k+1)).val i) ∧
      U = ⋃ k, definition_1_1_1 a (r k) := by
  obtain ⟨D,rfl,d⟩ := h
  have e (i : Fin n) : ∃ r : ℕ → ℝ, (∀ k, 0 < r k) ∧ (∀ k, r k < r (k+1)) ∧
      (∀ k, ball (a i) (r k) ⊆ D i) ∧ ∀ z ∈ D i, ∀ᶠ k in atTop, dist z (a i) < r k := by
    rcases d i with y|⟨R,p,y⟩
    · rw [y]
      refine ⟨fun k => k+1,fun k => by positivity,fun k => by push_cast; linarith,
        fun _ => subset_univ _,fun z _ => ?_⟩
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
        (dist z (a i)))] with k hk using hk.trans (lt_add_one _)
    rw [y]
    let v (k : ℕ) : ℝ := R - R * (1 / ((k+1:ℕ) + 1 : ℝ))
    have bound (k) : v k < R := sub_lt_self _ (by positivity)
    have lim : Tendsto v atTop (𝓝 R) := by
      simpa [v] using (tendsto_const_nhds (x := R)).sub
        ((tendsto_const_nhds (x := R)).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)))
    refine ⟨v,fun k => sub_pos.mpr (mul_lt_of_lt_one_right p
      ((div_lt_iff₀ (by positivity)).mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]))),
      fun k => ?_,fun k => ball_subset_ball (bound k).le,
      fun z hz => lim.eventually (lt_mem_nhds (mem_ball.mp hz))⟩
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left
      (one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)) p) _
  choose r p m sub hit using e
  refine ⟨fun k => ⟨fun i => r i k,fun i => p i k⟩,fun k i => m i k,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨k,hk⟩ := (eventually_all.mpr fun i => hit i (z i) (hz i (mem_univ _))).exists
    exact mem_iUnion.mpr ⟨k,fun i => hk i⟩
  intro hz i _
  obtain ⟨k,hk⟩ := mem_iUnion.mp hz
  exact sub i k (hk i)
abbrev StrictProductExhaustion := @p144_l12

lemma solve_restrict {g : FormOne n} {f : Space n → ℂ} (d : Solves U g f) (sub : V ⊆ U) :
    Solves V g f := ⟨d.1.mono sub,fun i => (d.2 i).mono sub⟩

theorem p145_l04 {r s : Radius n} {f : Space n → ℂ} (h : ∀ i, s.val i < r.val i)
    (d : DifferentiableOn ℂ f (definition_1_1_1 a r)) {ε : ℝ} (p : 0 < ε) :
    ∃ S : Finset (MultiIndex n),
      let P := fun z => ∑ i ∈ S, p019_l30 (p022_l31 f a) a z i
      Differentiable ℂ P ∧ ∀ z ∈ definition_1_1_1 a s, ‖f z - P z‖ < ε := by
  have lim := (exercise_1_2_3 (ordinary a r) (of_joint (box_open a r) d)
    _ (inside_box a h) (compact_box a s)).1
  obtain ⟨S,t⟩ := (Metric.tendstoUniformlyOn_iff.mp
    (hasSumUniformlyOn_iff_tendstoUniformlyOn.mp lim) ε p).exists
  refine ⟨S,?_,fun z hz => by simpa only [dist_eq_norm] using t z (subset_closure hz)⟩
  unfold p019_l30 p018_l35
  fun_prop
abbrev FiniteTaylorCorrection := @p145_l04

lemma iterate_sections {A : Type*} {P : ℕ → A → Prop} {R : ℕ → A → A → Prop}
    (start : ∃ a, P 0 a) (step : ∀ k a, P k a → ∃ b, P (k+1) b ∧ R k a b) :
    ∃ f : ℕ → A, (∀ k, P k (f k)) ∧ ∀ k, R k (f k) (f (k+1)) := by
  classical
  obtain ⟨a,t⟩ := start
  let loop : ∀ k, {a // P k a} := Nat.rec ⟨a,t⟩ fun k b =>
    ⟨(step k _ b.property).choose,(step k _ b.property).choose_spec.1⟩
  exact ⟨fun k => (loop k).val,fun k => (loop k).property,
    fun k => (step k _ (loop k).property).choose_spec.2⟩

theorem p145_l10 {W : ℕ → Set (Space n)} (o : ∀ k, IsOpen (W k)) (m : Monotone W)
    {g : FormOne n} {f : ℕ → Space n → ℂ} (d : ∀ k, Solves (W k) g (f k))
    (small : ∀ k, ∀ z ∈ W k, ‖f (k+1) z - f k z‖ ≤ (1/2:ℝ)^k) :
    ∃ F, Solves (⋃ k, W k) g F ∧ ∀ k, TendstoUniformlyOn f F atTop (W k) := by
  let t (i) (z) := f (i+1) z - f i z
  let F (z) := (∑' i, t i z) + f 0 z
  have e (N) (z) : ∑ i ∈ Finset.range N, t i z = f N z - f 0 z := by
    induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; unfold t; ring
  have lim (k) : TendstoUniformlyOn f F atTop (W k) := by
    have h := tendstoUniformlyOn_tsum_nat_eventually (f := t) (s := W k) summable_geometric_two
      ((eventually_ge_atTop k).mono fun j hj z hz => small j z (m hj hz))
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε he] with j hj z hz
    have l := hj z hz
    rw [e,dist_eq_norm] at l
    rw [dist_eq_norm,show F z - f j z = (∑' i, t i z) - (f j z - f 0 z) by unfold F; ring]
    exact l
  have pass (k) : Solves (W k) g F := by
    let D (j : ℕ) (z) := f (j+k) z - f k z
    have hl : TendstoUniformlyOn D (fun z => F z - f k z) atTop (W k) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [(tendsto_add_atTop_nat k).eventually
        (Metric.tendstoUniformlyOn_iff.mp (lim k) ε hε)] with j hj z hz
      simpa only [D,dist_sub_right] using hj z hz
    have hd := joint (o k) (holo_limit (o k) hl.tendstoLocallyUniformlyOn
      fun j => of_joint (o k) (p145_l03 (o k)
        (solve_restrict (d (j+k)) (m (Nat.le_add_left k j))) (d k)))
    have tt := (p145_l08 (b := F) (K := ∅) (ε := 1) (o k) (d k) hd.neg
      (fun _ h => h.elim)).1
    simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using tt
  refine ⟨F,⟨fun z hz => ?_,fun i z hz => ?_⟩,lim⟩
  · obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    exact ((pass k).1.contDiffAt ((o k).mem_nhds hk)).contDiffWithinAt
  obtain ⟨k,hk⟩ := mem_iUnion.mp hz
  exact (pass k).2 i hk
abbrev GeometricPrimitiveLimit := @p145_l10

lemma primitive_one {r s : Radius n} (h : ∀ i, s.val i < r.val i) {g : FormOne n}
    (d : ∀ i, ContDiffOn ℝ ∞ (g i) (definition_1_1_1 a r))
    (c : Compatible (definition_1_1_1 a r) g) : ∃ f, Solves (definition_1_1_1 a s) g f := by
  obtain ⟨A,b,e⟩ := one_column d
  obtain ⟨B,t,u⟩ := lemma_4_4_7 h ((cycle_one (box_open _ _) b).mpr (by simp_rw [e]; exact c))
  exact ⟨B ∅,t.1 _,fun i x hx => by simpa [db_single,e] using u {i} hx⟩

theorem theorem_4_4_5_one (h : p022_l06 a U) : firstExact U := by
  obtain ⟨r,t,rfl⟩ := p144_l12 h
  let W (k) := definition_1_1_1 a (r k)
  have o (k) : IsOpen (W k) := box_open _ _
  have m : Monotone W := monotone_nat_of_le_succ fun k => subset_closure.trans (inside_box a (t k))
  intro g d c
  have localSol (k : ℕ) : ∃ f, Solves (W k) g f :=
    primitive_one (t k) (fun i => (d i).mono (subset_iUnion W _))
      (fun i j => (c i j).mono (subset_iUnion W _))
  let R (k : ℕ) (f b : Space n → ℂ) := ∀ z ∈ W k, ‖b z - f z‖ ≤ (1/2:ℝ)^k
  have step (k) (f) (d : Solves (W (k+1)) g f) :
      ∃ b, Solves (W (k+1+1)) g b ∧ R k f b := by
    obtain ⟨b,l⟩ := localSol (k+1+1)
    obtain ⟨S,p,z⟩ := p145_l04 (t k) (p145_l03 (o (k+1))
      (solve_restrict l (m (Nat.le_succ _))) d) (show 0 < (1/2:ℝ)^k by positivity)
    obtain ⟨d',t'⟩ := p145_l08 (o _) l p.differentiableOn z
    exact ⟨_,d',fun x hx => (t' x hx).le⟩
  obtain ⟨f,df,b⟩ := iterate_sections (P := fun k => Solves (W (k+1)) g) (R := R)
    (localSol 1) step
  obtain ⟨F,p,_⟩ := p145_l10 o m (fun k => solve_restrict (df k) (m (Nat.le_succ _))) b
  exact ⟨F,p⟩
abbrev GlobalProductOneFormSolution := @theorem_4_4_5_one

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
