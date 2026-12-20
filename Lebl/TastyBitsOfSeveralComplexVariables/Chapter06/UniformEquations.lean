import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.FiniteGeneration
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Varieties
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Metrizable.ContinuousMap

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Filter Metric Set
open scoped Topology
variable {n : ℕ} {p : Space n} {X Y : Set (Space n)}

lemma present (p : Space n) (J : Ideal (O p)) : ∃ k, Nonempty (Presentation p J (Fin k)) := by
  letI := theorem_6_4_1 p
  obtain ⟨k,a,h⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian J)
  choose f d e using fun i => represent (a i)
  rw [funext e] at h
  exact ⟨k,⟨⟨f,d,h⟩⟩⟩

-- For each holomorphic function vanishing on X we initially know about
-- vanishing on Y only on a ball whose radius can depend on the function.
-- Baire gives a radius common to the entire closed space on a smaller ball.
private lemma uniform_vanishing {r : ℝ} (hr : 0 < r)
    (l : VanishingIdeal p X ≤ VanishingIdeal p Y) :
    ∀ᶠ z in 𝓝 p, z ∈ Y → ∀ f : Space n → ℂ, ContinuousOn f (closedBall p r) →
      DifferentiableOn ℂ f (ball p r) → (∀ x ∈ ball p r, x ∈ X → f x = 0) → f z = 0 := by
  classical
  let K := closedBall p r
  let B := ball p r
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall p r)
  let E (f : C(K,ℂ)) (z : Space n) := if hz : z ∈ K then f ⟨z,hz⟩ else 0
  have lim {F : ℕ → C(K,ℂ)} {f : C(K,ℂ)} (t : Tendsto F atTop (𝓝 f)) :
      TendstoLocallyUniformlyOn (E ∘ F) (E f) atTop K := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    simpa [E,Function.comp_def] using ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp t
  let H := {f : C(K,ℂ) | DifferentiableOn ℂ (E f) B ∧ ∀ z ∈ B, z ∈ X → E f z = 0}
  have closed : IsClosed H := by
    refine isClosed_of_closure_subset fun f h => ?_
    obtain ⟨F,m,t⟩ := mem_closure_iff_seq_limit.mp h
    refine ⟨joint isOpen_ball (holo_limit isOpen_ball ((lim t).mono ball_subset_closedBall)
      fun i => of_joint isOpen_ball (m i).1),fun z hz x => ?_⟩
    exact tendsto_nhds_unique_of_eventuallyEq ((lim t).tendsto_at (ball_subset_closedBall hz))
      tendsto_const_nhds (Eventually.of_forall fun i => (m i).2 z hz x)
  have zero : (0 : C(K,ℂ)) ∈ H := by
    have z : E 0 = 0 := by funext x; simp [E]
    exact ⟨by rw [z]; exact differentiableOn_const _,fun x _ _ => by rw [z]; rfl⟩
  letI : Nonempty H := ⟨⟨0,zero⟩⟩
  letI : CompleteSpace H := closed.completeSpace_coe
  let W (j : ℕ) := ball p (1 / (j+1 : ℝ))
  let A (j : ℕ) := {f : H | ∀ z ∈ B, z ∈ W j → z ∈ Y → E f.val z = 0}
  have cl (j) : IsClosed (A j) := by
    refine isClosed_of_closure_subset fun f h => ?_
    obtain ⟨F,m,t⟩ := mem_closure_iff_seq_limit.mp h
    intro z hz w y
    have a := lim (continuous_subtype_val.continuousAt.tendsto.comp t)
    exact tendsto_nhds_unique_of_eventuallyEq (a.tendsto_at (ball_subset_closedBall hz))
      tendsto_const_nhds (Eventually.of_forall fun i => m i z hz w y)
  have cover : ⋃ j, A j = univ := by
    apply eq_univ_of_forall
    intro f
    have d : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ (E f.val) z :=
      (isOpen_ball.eventually_mem (mem_ball_self hr)).mono fun _ hx =>
        f.property.1.differentiableAt (isOpen_ball.mem_nhds hx)
    have a : germ p (E f.val) d ∈ VanishingIdeal p X :=
      mem_van.mpr ((isOpen_ball.eventually_mem (mem_ball_self hr)).mono fun _ hx =>
        f.property.2 _ hx)
    obtain ⟨s,sp,b⟩ := Metric.mem_nhds_iff.mp (mem_van.mp (l a))
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt sp
    exact mem_iUnion.mpr ⟨j,fun _ _ w => b (ball_subset_ball hj.le w)⟩
  obtain ⟨j,g,m⟩ := nonempty_interior_of_iUnion_of_closed cl cover
  filter_upwards [ball_mem_nhds p hr,ball_mem_nhds p (show 0 < 1/(j+1 : ℝ) by positivity)]
    with z hz w
  intro y f c d a
  let F : C(K,ℂ) := ⟨fun x => f x.val,continuousOn_iff_continuous_restrict.mp c⟩
  have eq (t : ℂ) (x) (b : x ∈ B) : E (g.val + t • F) x = E g.val x + t * f x := by
    simp [E,F,show x ∈ K from ball_subset_closedBall b]
  let L (t : ℂ) : H := ⟨g.val + t • F,by
    refine ⟨(g.property.1.add (d.const_mul t)).congr fun _ h => eq t _ h,?_⟩
    exact fun x h v => by rw [eq _ _ h,g.property.2 x h v,a x h v,mul_zero,add_zero]⟩
  have cont : Continuous L := by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_id.smul continuous_const)
  have t0 : L 0 = g := Subtype.ext (by simp [L])
  obtain ⟨t,tne,b⟩ := ((eventually_mem_nhdsWithin (a := (0:ℂ)) (s := {0}ᶜ)).and
    ((cont.continuousAt.eventually (isOpen_interior.eventually_mem
      (show L 0 ∈ interior (A j) by rw [t0]; exact m))).filter_mono nhdsWithin_le_nhds)).exists
  have h : E (g.val + t • F) z = 0 := interior_subset b z hz w y
  rw [eq _ _ hz,show E g.val z = 0 from interior_subset m z hz w y,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left tne

theorem exercise_6_5_2 {ι : Type} [Fintype ι] (h : EquationsAt p X)
    (A : Presentation p (VanishingIdeal p X) ι) : X =ᶠ[𝓝 p] PresentedZeros A := by
  obtain ⟨V,F,o,m,d,e⟩ := h
  obtain ⟨r,rp,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds m)
  filter_upwards [uniform_vanishing rp (exercise_6_5_3_inclusion A),
    (p183_l49 A X).mp le_rfl,o.mem_nhds m] with z a t v
  apply propext
  refine ⟨t,fun y => (e z v).mpr fun f hf => a y f ((d f hf).continuousOn.mono b)
    ((d f hf).mono (ball_subset_closedBall.trans b)) fun x hx u =>
      (e x (b (ball_subset_closedBall hx))).mp u f hf⟩
abbrev RecoverAnalyticSetGerm := @exercise_6_5_2

theorem exercise_6_5_3 (h : EquationsAt p X) :
    ∃ k, ∃ A : Presentation p (VanishingIdeal p X) (Fin k), PresentedZeros A =ᶠ[𝓝 p] X := by
  obtain ⟨k,⟨A⟩⟩ := present p (VanishingIdeal p X)
  exact ⟨k,A,(exercise_6_5_2 h A).symm⟩
abbrev ZeroGermOfVanishingIdeal := @exercise_6_5_3

theorem p184_l20 (h : EquationsAt p X) : FiniteCut p X := by
  obtain ⟨k,A,e⟩ := exercise_6_5_3 h
  exact ⟨k,A.f,A.d,e.symm.mono fun _ v => iff_of_eq v⟩
abbrev LocalFiniteEquations := @p184_l20

theorem p184_l37_injection (a : EquationsAt p X) (b : EquationsAt p Y) :
    (VanishingIdeal p X).IsRadical ∧
      (VanishingIdeal p X = VanishingIdeal p Y ↔ X =ᶠ[𝓝 p] Y) := by
  obtain ⟨k,A,e⟩ := exercise_6_5_3 a
  have radical := p184_l32_easy A
  rw [p183_l40 e] at radical
  refine ⟨radical,?_,p183_l40⟩
  intro h
  have t := exercise_6_5_2 a A
  let B : Presentation p (VanishingIdeal p Y) (Fin k) := ⟨A.f,A.d,A.span.trans h⟩
  have u := exercise_6_5_2 b B
  exact t.trans u.symm
abbrev AnalyticGermsInjectIntoRadicalIdeals := @p184_l37_injection

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
