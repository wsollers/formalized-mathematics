import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Regularity

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Complex Set Function Metric Filter
open scoped Topology Real ComplexConjugate
variable {n : ℕ} {a x : Space n} {r : Radius n} {f g : Space n → ℂ} {i : Fin n}

def p017_l17 (a : Space n) (r : Radius n) : Set (Space n) :=
  {z | ∀ i, z i ∈ sphere (a i) (r.val i)}
abbrev DistinguishedBoundary := @p017_l17

lemma closed_box : closure (definition_1_1_1 a r) =
    {z | ∀ i, z i ∈ closedBall (a i) (r.val i)} := by
  have e : definition_1_1_1 a r = univ.pi (fun i => ball (a i) (r.val i)) := by
    ext; simp [definition_1_1_1]
  rw [e, closure_pi_set]
  ext; simp [closure_ball _ (r.property _).ne']

lemma compact_box (a : Space n) (r : Radius n) :
    IsCompact (closure (definition_1_1_1 a r)) := by
  rw [closed_box]
  simpa [Set.pi] using (isCompact_univ_pi fun i => isCompact_closedBall (a i) (r.val i))

lemma change_coord (hx : x ∈ closure (definition_1_1_1 a r)) {w : ℂ}
    (hw : w ∈ closedBall (a i) (r.val i)) : update x i w ∈ closure (definition_1_1_1 a r) := by
  rw [closed_box] at hx ⊢
  intro j
  by_cases e : j = i
  · subst j; simpa
  · rw [update_of_ne e]; exact hx j

theorem exercise_1_1_1 (hc : ContinuousOn f (closure (definition_1_1_1 a r)))
    (hf : definition_1_1_2 (definition_1_1_1 a r) f)
    (hx : x ∈ closure (definition_1_1_1 a r)) (i : Fin n) :
    DiffContOnCl ℂ (slice f x i) (ball (a i) (r.val i)) := by
  have hr := r.property i
  let l := 𝓝[definition_1_1_1 a r] x
  haveI : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hd : ∀ᶠ y in l, DifferentiableOn ℂ (slice f y i) (ball (a i) (r.val i)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply slice_at hf
    intro j
    by_cases e : j = i
    · subst j; simpa
    · rw [update_of_ne e]; exact hy j
  have hlim : TendstoUniformlyOn (fun y => slice f y i) (slice f x i) l
      (ball (a i) (r.val i)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hm⟩ := Metric.uniformContinuousOn_iff.mp
      ((compact_box a r).uniformContinuousOn_of_continuous hc) ε hε
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)]
      with y hy hyδ
    intro w hw
    refine hm _ (change_coord hx (ball_subset_closedBall hw)) _
      (change_coord (subset_closure hy) (ball_subset_closedBall hw)) ((dist_pi_lt_iff hδ).mpr ?_)
    intro j
    by_cases e : j = i
    · subst j; simp [hδ]
    · rw [update_of_ne e, update_of_ne e, dist_comm]; exact (dist_pi_lt_iff hδ).mp hyδ j
  refine ⟨hlim.tendstoLocallyUniformlyOn.differentiableOn hd isOpen_ball, ?_⟩
  rw [closure_ball _ hr.ne']
  exact hc.comp (update_diff x i).continuous.continuousOn fun _ hw => change_coord hx hw
abbrev HolomorphicBoundarySlices := @exercise_1_1_1

-- Normalize at each circle. The head is the outermost integration variable.
def p015_l76 (a : Space n) (r : Radius n) (z : Space n) (f : Space n → ℂ) :
    List (Fin n) → Space n → ℂ
  | [], y => f y
  | i :: is, y => (2 * π * I : ℂ)⁻¹ *
      ∮ w in C(a i, r.val i), p015_l76 a r z f is (update y i w) / (w - z i)
abbrev ProductCauchyIntegral := @p015_l76

theorem exercise_1_1_2 (hc : ContinuousOn f (closure (definition_1_1_1 a r)))
    (hf : definition_1_1_2 (definition_1_1_1 a r) f) (hx : x ∈ definition_1_1_1 a r)
    (l : List (Fin n)) (hl : l.Nodup) :
    p015_l76 a r x f l x = f x := by
  suffices ∀ y ∈ closure (definition_1_1_1 a r), (∀ i ∈ l, y i = x i) →
      p015_l76 a r x f l y = f y from this x (subset_closure hx) (fun _ _ => rfl)
  induction l with
  | nil => exact fun _ _ _ => rfl
  | cons i is ih =>
    intro y hy he
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hh := Chapter00.p011_l04 (exercise_1_1_1 hc hf hy i) (hx i)
    have e : update y i (x i) = y := by rw [← he i (by simp), update_eq_self]
    rw [show slice f y i (x i) = f y by simp [slice, e]] at hh
    rw [p015_l76, hh]
    congr 1
    apply circleIntegral.integral_congr (r.property i).le
    intro w hw
    dsimp only
    rw [ih hl _ (change_coord hy (sphere_subset_closedBall hw)) (by
      intro j hj
      rw [update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)), he j (by simp [hj])])]
    rfl
abbrev CauchyOnAnyCoordinateList := @exercise_1_1_2

theorem theorem_1_1_4 (hc : ContinuousOn f (closure (definition_1_1_1 a r)))
    (hf : definition_1_1_2 (definition_1_1_1 a r) f) (hx : x ∈ definition_1_1_1 a r) :
    f x = p015_l76 a r x f (List.finRange n) x :=
  (exercise_1_1_2 hc hf hx _ (List.nodup_finRange n)).symm
abbrev CauchyOnPolydisc := @theorem_1_1_4

theorem exercise_1_1_3 (hc : ContinuousOn f (closure (definition_1_1_1 a r)))
    (hf : definition_1_1_2 (definition_1_1_1 a r) f) :
    ∃ z ∈ p017_l17 a r, IsMaxOn (norm ∘ f) (closure (definition_1_1_1 a r)) z := by
  let K := closure (definition_1_1_1 a r)
  have h (s : Finset (Fin n)) : ∃ z ∈ K, IsMaxOn (norm ∘ f) K z ∧
      ∀ j ∈ s, z j ∈ sphere (a j) (r.val j) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨z, hz, hm⟩ := (compact_box a r).exists_isMaxOn
        ⟨a, subset_closure (show a ∈ definition_1_1_1 a r from
          fun j => mem_ball_self (r.property j))⟩ hc.norm
      exact ⟨z, hz, hm, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨z, hz, hm, he⟩ := ih
      obtain ⟨w, hw, hw'⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
        ⟨a i, mem_ball_self (r.property i)⟩ (exercise_1_1_1 hc hf hz i)
      rw [frontier_ball _ (r.property i).ne'] at hw
      rw [closure_ball _ (r.property i).ne'] at hw'
      refine ⟨_, change_coord hz (sphere_subset_closedBall hw), (fun t ht => show ‖f t‖ ≤ ‖f (update z i w)‖ from (show ‖f t‖ ≤ ‖f z‖ from hm ht).trans ?_), ?_⟩
      · unfold K at hz; rw [closed_box] at hz
        simpa [slice] using hw' (hz i)
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using hw
        · rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
          exact he j hj
  obtain ⟨z, _, hm, he⟩ := h Finset.univ
  exact ⟨z, fun i => he i (Finset.mem_univ _), hm⟩
abbrev DistinguishedBoundaryMaximum := @exercise_1_1_3

theorem p017_l13 (hc : ContinuousOn f (closure (definition_1_1_1 a r)))
    (hc' : ContinuousOn g (closure (definition_1_1_1 a r)))
    (hf : definition_1_1_2 (definition_1_1_1 a r) f)
    (hg : definition_1_1_2 (definition_1_1_1 a r) g) (he : EqOn f g (p017_l17 a r)) :
    EqOn f g (closure (definition_1_1_1 a r)) := by
  have ho : IsOpen (definition_1_1_1 a r) := by
    simpa [Set.pi, definition_1_1_1] using isOpen_set_pi (finite_univ (α := Fin n))
      (s := fun i => ball (a i) (r.val i)) (fun _ _ => isOpen_ball)
  obtain ⟨z, hz, hm⟩ := exercise_1_1_3 (hc.sub hc')
    (of_joint ho ((joint ho hf).sub (joint ho hg)))
  intro x hx
  simpa [he hz,sub_eq_zero] using hm hx
abbrev DeterminationByTorus := @p017_l13

def p018_l04 (p : ℝ × ℝ) := p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)
abbrev SeparateRealExample := p018_l04

theorem exercise_1_1_5 :
    p018_l04 (0, 0) = 0 ∧ (∀ p, |p018_l04 p| ≤ 1 / 2) ∧
    (∀ b, Differentiable ℝ (fun a => p018_l04 (a, b))) ∧
    (∀ a, Differentiable ℝ (fun b => p018_l04 (a, b))) ∧
    ¬ ContinuousAt p018_l04 (0, 0) := by
  have hd (b : ℝ) : Differentiable ℝ (fun a => p018_l04 (a, b)) := by
    by_cases hb : b = 0
    · simp [p018_l04, hb]
    · unfold p018_l04
      apply Differentiable.div (by fun_prop) (by fun_prop)
      intro x; dsimp; positivity
  refine ⟨by simp [p018_l04], ?_, hd, ?_, ?_⟩
  · rintro ⟨a, b⟩
    by_cases h : a ^ 2 + b ^ 2 = 0
    · simp [p018_l04, h]
    have hp : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [p018_l04, abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
    constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
  · intro a; simpa [p018_l04, mul_comm, add_comm] using hd a
  · intro h
    have ht : Tendsto (fun t : ℝ => p018_l04 (t, t)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [ContinuousAt, p018_l04] using! h.tendsto.comp
        ((tendsto_id'.mpr nhdsWithin_le_nhds).prodMk_nhds (tendsto_id'.mpr nhdsWithin_le_nhds) :
          Tendsto (fun t : ℝ => (t, t)) (𝓝[≠] 0) (𝓝 (0, 0)))
    have hv : Tendsto (fun t : ℝ => p018_l04 (t, t)) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      simp only [p018_l04]
      field_simp
      <;> ring
    have e := tendsto_nhds_unique ht hv
    norm_num at e
abbrev RealSeparateButDiscontinuous := exercise_1_1_5

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
