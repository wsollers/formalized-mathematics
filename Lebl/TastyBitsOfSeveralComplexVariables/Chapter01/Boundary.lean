import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Cartan

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Function Set Metric Complex Filter
open scoped Topology
variable {n m : ℕ} {z : Space n}

lemma unit_eq (n) : UnitBall n =
    (euclid n).toHomeomorph ⁻¹' ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  Set.ext fun _ => mem_ball_euclid

lemma ball_closure : z ∈ closure (UnitBall n) ↔ p013_l45 z ≤ 1 := by
  rw [unit_eq, ← Homeomorph.preimage_closure, closure_ball _ one_ne_zero, mem_preimage,
    mem_closedBall_zero_iff]
  exact iff_of_eq (congrArg (· ≤ 1) (norm_euclid z))

theorem p034_l16 : z ∈ frontier (UnitBall n) ↔ p013_l45 z = 1 := by
  rw [unit_eq, ← Homeomorph.preimage_frontier, frontier_ball _ one_ne_zero, mem_preimage,
    mem_sphere, dist_zero_right]
  exact (norm_euclid z).congr_left
abbrev EuclideanUnitSphere := @p034_l16

theorem p039_l08 (n : ℕ) :
    p039_l04 (UnitBall n) ∧ Bornology.IsBounded (UnitBall n) ∧
    p039_l04 (UnitPolydisc n) ∧ Bornology.IsBounded (UnitPolydisc n) := by
  have h (k : ℕ) := p014_l24 (n := k) 1
  refine ⟨p039_l10 ⟨?_, (h n).1⟩, ?_, p039_l10 ⟨⟨isOpen_ball,
    (convex_ball _ _).isConnected ⟨0, mem_ball_self one_pos⟩⟩, (h n).2⟩, isBounded_ball⟩
  · rw [unit_eq]
    exact ⟨(euclid n).toHomeomorph.isOpen_preimage.mpr isOpen_ball,
      (euclid n).toHomeomorph.isConnected_preimage.mpr
        ((convex_ball _ _).isConnected ⟨0, mem_ball_self one_pos⟩)⟩
  · rw [unit_eq]
    exact ((euclid n).toHomeomorph.isCompact_preimage.mpr
      (isCompact_closedBall 0 1)).isBounded.subset (preimage_mono ball_subset_closedBall)
abbrev BoundedCircularModels := p039_l08

theorem exercise_1_1_4 (hz : z ∈ frontier (UnitBall n)) :
    ∃ f : Space n → ℂ, ContinuousOn f (closure (UnitBall n)) ∧
      definition_1_1_2 (UnitBall n) f ∧
      ∀ x ∈ closure (UnitBall n), x ≠ z → ‖f x‖ < ‖f z‖ := by
  have he : ‖euclid n z‖ = 1 := (norm_euclid z).trans (p034_l16.mp hz)
  obtain ⟨L, hL, hl⟩ := exists_dual_vector ℂ (euclid n z) (by rw [he]; norm_num)
  let f := fun x => L (euclid n x + euclid n z)
  have hd : Differentiable ℂ f := by unfold f; fun_prop
  refine ⟨f, hd.continuous.continuousOn, of_joint (p039_l08 n).1.1.1 hd.differentiableOn, ?_⟩
  intro x hx hne
  have hb := (norm_euclid x).trans_le (ball_closure.mp hx)
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr ((euclid n).injective.ne hne))
  have hs : ‖euclid n x + euclid n z‖ < 2 := by
    nlinarith [parallelogram_law_with_norm ℂ (euclid n x) (euclid n z),
      norm_nonneg (euclid n x)]
  exact (L.le_opNorm _).trans_lt (by
    rw [hL, one_mul, show f z = (2 : ℂ) by simp [f, hl, he]; ring]
    simpa using hs)
abbrev PeakAtEverySpherePoint := @exercise_1_1_4

theorem p017_l27 {x : Space 2} :
    x ∈ frontier (UnitPolydisc 2) ↔
      (‖x 0‖ = 1 ∧ ‖x 1‖ ≤ 1) ∨ (‖x 0‖ ≤ 1 ∧ ‖x 1‖ = 1) := by
  rw [frontier, isOpen_ball.interior_eq, closure_ball _ one_ne_zero, Set.mem_sdiff,
    p013_l32, mem_closedBall, dist_pi_le_iff one_pos.le]
  simp only [Fin.forall_fin_two, Pi.zero_apply, dist_zero_right]
  constructor
  · rintro ⟨⟨h, k⟩, e⟩
    rcases h.eq_or_lt with he | he
    · exact .inl ⟨he, k⟩
    · exact .inr ⟨h, k.eq_or_lt.resolve_right (fun hk => e ⟨he, hk⟩)⟩
  · rintro (⟨h, k⟩ | ⟨h, k⟩)
    · exact ⟨⟨h.le, k⟩, fun e => e.1.ne h⟩
    · exact ⟨⟨h, k.le⟩, fun e => e.2.ne k⟩
abbrev BidiscBoundaryFaces := @p017_l27

theorem p034_l12 {x : Space 2} (hx : x ∈ frontier (UnitPolydisc 2))
    (he : ¬ (‖x 0‖ = 1 ∧ ‖x 1‖ = 1)) :
    ∃ g, definition_1_4_5 g ∧ x ∈ g '' Chapter00.UnitDisc ∧
      MapsTo g Chapter00.UnitDisc (frontier (UnitPolydisc 2)) := by
  have h0 : (0 : ℂ) ∈ Chapter00.UnitDisc := mem_ball_self one_pos
  have h1 : (1/2 : ℂ) ∈ Chapter00.UnitDisc := by norm_num [Chapter00.p009_l21.1]
  rcases p017_l27.mp hx with ⟨h,k⟩ | ⟨h,k⟩
  · refine ⟨fun t => ![x 0, t], ⟨?_, 0, h0, 1/2, h1, ?_⟩, ⟨x 1,
      mem_ball_zero_iff.mpr (k.lt_of_ne fun e => he ⟨h,e⟩), ?_⟩, ?_⟩
    · apply differentiableOn_pi.mpr; intro i; fin_cases i <;> simp <;> fun_prop
    · intro e; have := congrFun e 1; norm_num at this
    · funext i; fin_cases i <;> simp
    · exact fun t ht => p017_l27.mpr (.inl ⟨h, (mem_ball_zero_iff.mp ht).le⟩)
  · refine ⟨fun t => ![t, x 1], ⟨?_, 0, h0, 1/2, h1, ?_⟩, ⟨x 0,
      mem_ball_zero_iff.mpr (h.lt_of_ne fun e => he ⟨e,k⟩), ?_⟩, ?_⟩
    · apply differentiableOn_pi.mpr; intro i; fin_cases i <;> simp <;> fun_prop
    · intro e; have := congrFun e 0; norm_num at this
    · funext i; fin_cases i <;> simp
    · exact fun t ht => p017_l27.mpr (.inr ⟨(mem_ball_zero_iff.mp ht).le, k⟩)
abbrev DiscsThroughBidiscFaces := @p034_l12

theorem exercise_1_4_2_c :
    ∃ g, definition_1_4_5 (n := 2) g ∧ g 0 = ![1,0] ∧
      (∀ t ∈ Chapter00.UnitDisc, g t ∉ UnitBall 2) ∧
      ∀ᶠ z in 𝓝 (![1,0] : Space 2), z ∈ g '' Chapter00.UnitDisc ∩ frontier (UnitBall 2) ↔
        (z 0).im = 0 ∧ (z 1).im = 0 ∧ (z 0).re ^ 2 + (z 1).re ^ 2 = 1 := by
  let g := fun t : ℂ => ![(1 - t^2)/(1+t^2), 2*t/(1+t^2)]
  have hn (t : ℂ) (ht : t ∈ Chapter00.UnitDisc) : 1+t^2 ≠ 0 := by
    intro e
    have h := pow_lt_one₀ (norm_nonneg t) (mem_ball_zero_iff.mp ht) (by norm_num : (2 : ℕ) ≠ 0)
    rw [← norm_pow, show t^2 = -1 by linear_combination e] at h
    simp at h
  have curve (t) (ht : t ∈ Chapter00.UnitDisc) :
      (g t 0).re ^ 2 + (g t 1).re ^ 2 - ((g t 0).im ^ 2 + (g t 1).im ^ 2) = 1 := by
    have e : g t 0 ^ 2 + g t 1 ^ 2 = 1 := by
      have h := hn t ht
      simp [g]; field_simp; ring
    have h := congrArg Complex.re e
    simp only [sq, add_re, mul_re, one_re] at h
    linarith
  have length (x : Space 2) :
      p013_l45 x ^ 2 = (x 0).re^2 + (x 1).re^2 + ((x 0).im^2 + (x 1).im^2) := by
    rw [p013_l45, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [Complex.sq_norm, normSq_apply]; ring
  refine ⟨g, ⟨?_, 0, mem_ball_self one_pos, 1/2, by norm_num [Chapter00.p009_l21.1], ?_⟩,
    by simp [g], ?_, ?_⟩
  · apply differentiableOn_pi.mpr
    intro i; fin_cases i <;> simp [g] <;> apply DifferentiableOn.div <;> first | exact hn | fun_prop
  · intro e; have := congrFun e 1; norm_num [g] at this
  · intro t ht h
    have hlt := mem_ball_zero_iff.mp (mem_ball_euclid.mp h)
    rw [norm_euclid] at hlt
    nlinarith [length (g t), curve t ht, sq_nonneg (g t 0).im, sq_nonneg (g t 1).im,
      show 0 ≤ p013_l45 (g t) from Real.sqrt_nonneg _]
  · have hb : ∀ᶠ z in 𝓝 (![1,0] : Space 2), ‖z 1‖ < ‖1 + z 0‖ :=
      (isOpen_lt (show Continuous (fun z : Space 2 => ‖z 1‖) by fun_prop)
        (show Continuous (fun z : Space 2 => ‖1 + z 0‖) by fun_prop)).mem_nhds (by norm_num)
    filter_upwards [hb] with z hz
    rw [mem_inter_iff, p034_l16]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩, h⟩
      have e := length (g t)
      rw [h] at e
      have h₁ := curve t ht
      have h₂ := sq_nonneg (g t 0).im
      have h₃ := sq_nonneg (g t 1).im
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · rintro ⟨h,k,e⟩
      have hq : z 0 ^ 2 + z 1 ^ 2 = 1 := by
        apply Complex.ext <;> simp [sq, h, k] <;> nlinarith
      have hp := (norm_nonneg _).trans_lt hz
      have hd := norm_pos_iff.mp hp
      let t := z 1 / (1 + z 0)
      have ht : t ∈ Chapter00.UnitDisc := mem_ball_zero_iff.mpr (by
        rw [show t = _ from rfl, norm_div, div_lt_one hp]; exact hz)
      refine ⟨⟨t, ht, ?_⟩, ?_⟩
      · have hh := hn t ht
        funext i; fin_cases i <;> simp [g] <;> field_simp <;> unfold t <;> field_simp
        · linear_combination -(1 + z 0) * hq
        · linear_combination -z 1 * hq
      · nlinarith [length z, show 0 ≤ p013_l45 z from Real.sqrt_nonneg _]
abbrev TangentialDiscWithRealArc := exercise_1_4_2_c

theorem exercise_1_4_8 [NeZero n] {F : Space n → Space m}
    (hc : ContinuousOn F (closure (UnitBall n))) (hf : definition_1_3_4 (UnitBall n) F)
    (hn : ¬ ∃ c, ∀ z ∈ closure (UnitBall n), F z = c)
    (h : ∀ z ∈ frontier (UnitBall n), p013_l45 (F z) = 1) :
    MapsTo F (UnitBall n) (UnitBall m) ∧ properOn (UnitBall n) (UnitBall m) F := by
  have hu := (p039_l08 n).1.1
  have hb := (p039_l08 n).2.1
  have hd : DiffContOnCl ℂ (euclid m ∘ F) (UnitBall n) :=
    ⟨(euclid m).differentiable.comp_differentiableOn ((map_iff hu.1).mp hf),
      (euclid m).continuous.comp_continuousOn hc⟩
  have bound (x) (hx : x ∈ UnitBall n) : p013_l45 (F x) ≤ 1 := by
    rw [← norm_euclid]
    exact norm_le_of_forall_mem_frontier_norm_le hb hd
      (fun z hz => (norm_euclid _).trans_le (h z hz).le) (subset_closure hx)
  have hm : MapsTo F (UnitBall n) (UnitBall m) := by
    intro x hx
    rw [mem_ball_euclid, mem_ball_zero_iff, norm_euclid]
    refine (bound x hx).lt_of_ne fun he => ?_
    have he' : EqOn F (fun _ => F x) (UnitBall n) :=
      fun y hy => exercise_1_3_7_a hu hf hx ((eventually_mem_set.mpr (hu.1.mem_nhds hx)).mono
        fun z hz => (bound z hz).trans_eq he.symm) y hy
    exact hn ⟨F x, fun _ hz => he'.of_subset_closure hc continuousOn_const subset_closure
      (Subset.refl _) hz⟩
  exact ⟨hm, (exercise_1_4_3 hu.1 (p039_l08 m).1.1.1 hb hc hm).mpr
    fun z hz => p034_l16.mpr (h z hz)⟩
abbrev SphereToSphereProper := @exercise_1_4_8

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
