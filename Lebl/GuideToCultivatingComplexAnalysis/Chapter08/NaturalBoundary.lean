import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.OpenSets

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Set Filter Metric Chapter02
open scoped Topology

private lemma innerNet {ε : ℝ} (e : 0 < ε) :
    ∃ T : Set ℂ, T.Finite ∧ (∀ x ∈ T, ‖x‖ < 1 ∧ 1-ε < ‖x‖) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∃ x ∈ T, dist z x < ε := by
  let C := sphere (0 : ℂ) 1
  have h (z : C) : ∃ x ∈ ball (0 : ℂ) 1, dist z.val x < ε := by
    apply Metric.mem_closure_iff.mp _ ε e
    rw [closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall z.property
  choose x a b using h
  obtain ⟨F,t⟩ := (isCompact_sphere (0 : ℂ) 1).elim_finite_subcover
    (fun z : C => ball (x z) ε) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,b ⟨z,hz⟩⟩)
  refine ⟨x '' (F : Set C),F.finite_toSet.image x,?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    have l := dist_triangle z.val (x z) 0
    rw [show dist z.val 0 = 1 from z.property,dist_zero_right] at l
    exact ⟨mem_ball_zero_iff.mp (a z),by linarith [b z]⟩
  intro z hz
  obtain ⟨w,hw,h⟩ := mem_iUnion₂.mp (t (show z ∈ C by simpa [C,mem_sphere] using hz))
  exact ⟨x w,mem_image_of_mem _ hw,h⟩

theorem p207_l35 : ∃ S : Set ℂ, S ⊆ ball 0 1 ∧ 0 ∉ S ∧ sparse (ball 0 1) S ∧
    ∀ z : ℂ, (∃ᶠ x in 𝓝[≠] z, x ∈ S) ↔ ‖z‖ = 1 := by
  let r := fun n : ℕ => 1 / (n+1 : ℝ)
  have l : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose T a b c using fun n => innerNet (show 0 < r n by unfold r; positivity)
  let S := ⋃ i, T i
  have s : S ⊆ ball 0 1 := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_ball_zero_iff.mpr (b i z hi).1
  have j : sparse (ball 0 1) S := by
    apply sparseOfCompact isOpen_ball
    intro K t k
    rcases K.eq_empty_or_nonempty with rfl|u
    · simp
    obtain ⟨w,hw,m⟩ := k.exists_isMaxOn u continuous_norm.continuousOn
    obtain ⟨N,h⟩ := eventually_atTop.mp (l.eventually
      (gt_mem_nhds (sub_pos.mpr (mem_ball_zero_iff.mp (t hw)))))
    apply ((finite_Iio N).biUnion (fun i _ => a i)).subset
    rintro z ⟨hz,hs⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    refine mem_iUnion₂.mpr ⟨i,mem_Iio.mpr (lt_of_not_ge fun v => ?_),hi⟩
    have q : ‖z‖ ≤ ‖w‖ := m hz
    linarith [(b i z hi).2,h i v]
  refine ⟨S,s,?_,j,fun z => ⟨fun f => ?_,fun hz h => ?_⟩⟩
  · intro q
    obtain ⟨i,hi⟩ := mem_iUnion.mp q
    have u := (b i 0 hi).2
    rw [norm_zero] at u
    have : r i ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    linarith
  · apply le_antisymm
    · by_contra! u
      exact f (((continuous_norm.continuousAt.eventually
        (lt_mem_nhds u)).filter_mono nhdsWithin_le_nhds).mono fun x hx t =>
          hx.not_ge (mem_ball_zero_iff.mp (s t)).le)
    exact le_of_not_gt fun u => f (j z (mem_ball_zero_iff.mpr u))
  obtain ⟨ε,e,t⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  obtain ⟨i,hi⟩ := (l.eventually (gt_mem_nhds e)).exists
  obtain ⟨x,hx,w⟩ := c i z hz
  exact t (show x ∈ ball z ε by rw [mem_ball,dist_comm]; exact w.trans hi)
    (show x ≠ z from fun q => (b i x hx).1.ne (by rwa [q])) (mem_iUnion.mpr ⟨i,hx⟩)
abbrev DiscreteDiscNets := p207_l35

theorem exercise_8_2_13 :
    ∃ f, Holomorphic f (ball 0 1) ∧ ∀ U : Set ℂ, IsOpen U → IsPreconnected U →
      ball 0 1 ⊂ U → ¬ ∃ g, Holomorphic g U ∧ EqOn g f (ball 0 1) := by
  classical
  obtain ⟨S,s,n,j,t⟩ := p207_l35
  let μ := fun z => if z ∈ S then 1 else 0
  have d : divisorData (ball 0 1) μ := fun z hz =>
    (j z hz).mono fun x hx => by simp [μ,hx]
  obtain ⟨f,a⟩ := theorem_8_2_7 isOpen_ball d
  refine ⟨f,a.1,?_⟩
  rintro U o c ⟨sub,strict⟩ ⟨g,b,m⟩
  have y := mem_ball_self (x := (0 : ℂ)) one_pos
  have v : ¬ EqOn g 0 U := by
    intro h
    have q := (a.zero isOpen_ball y).mp ((m y).symm.trans (h (sub y)))
    simp [μ,n] at q
  obtain ⟨w,hw,u⟩ := not_subset.mp strict
  obtain ⟨z,hz,e⟩ := c.intermediate_value (sub y) hw continuous_norm.continuousOn
    (show (1:ℝ) ∈ Icc ‖(0:ℂ)‖ ‖w‖ from ⟨by simp,le_of_not_gt (mt mem_ball_zero_iff.mpr u)⟩)
  apply (t z).mpr e
  filter_upwards [p200_l115 o c b v z hz] with x hx
  intro l
  exact hx ((m (s l)).trans ((a.zero isOpen_ball (s l)).mpr (by simp [μ,l])))
abbrev DiscNaturalBoundary := exercise_8_2_13

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
