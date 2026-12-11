import Kaplansky.SetTheoryAndMetricSpaces.Section5_3.CompactBasics
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_3
open Set Filter TopologicalSpace
open scoped Topology
universe u

theorem exercise_4 :
    (∀ (α : Type u) [MetricSpace α] (F : ℕ → α → ℝ) (f : α → ℝ),
      Continuous f → TendstoUniformly F f atTop →
      ∀ (s : ℕ → α) (x : α), Tendsto s atTop (nhds x) →
        Tendsto (fun n => F n (s n)) atTop (nhds (f x))) ∧
    (∀ (α : Type u) [MetricSpace α] [CompactSpace α] (F : ℕ → α → ℝ) (f : α → ℝ),
      (∀ n, Continuous (F n)) → Continuous f →
      (TendstoUniformly F f atTop ↔ ∀ (s : ℕ → α) (x : α), Tendsto s atTop (nhds x) →
        Tendsto (fun n => F n (s n)) atTop (nhds (f x)))) ∧
    (∃ F : ℕ → ℕ → ℝ, (∀ n, Continuous (F n)) ∧
      (∀ (s : ℕ → ℕ) (x : ℕ), Tendsto s atTop (nhds x) →
        Tendsto (fun n => F n (s n)) atTop (nhds 0)) ∧
      ¬ TendstoUniformly F (fun _ => 0) atTop) := by
  classical
  have forward (α : Type u) [MetricSpace α] (F : ℕ → α → ℝ) (f : α → ℝ)
      (hf : Continuous f) (hF : TendstoUniformly F f atTop) (s : ℕ → α) (x : α)
      (hs : Tendsto s atTop (nhds x)) : Tendsto (fun n => F n (s n)) atTop (nhds (f x)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have h1 := (Metric.tendstoUniformly_iff.mp hF) (ε / 2) (by linarith)
    have h2 := (Metric.tendsto_atTop.mp (hf.tendsto x |>.comp hs)) (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp h1
    obtain ⟨M, hM⟩ := h2
    refine ⟨max N M, fun n hn => ?_⟩
    have a := hN n (le_trans (le_max_left _ _) hn) (s n)
    have b := hM n (le_trans (le_max_right _ _) hn)
    simp only [Function.comp_apply] at b
    have c := dist_triangle (F n (s n)) (f (s n)) (f x)
    rw [dist_comm (F n (s n)) (f (s n))] at c
    linarith
  refine ⟨forward, ?_, ?_⟩
  · intro α _ _ F f _ hf
    constructor
    · exact forward α F f hf
    · intro h
      by_contra hn
      have hb : ∃ ε > (0 : ℝ), ∃ᶠ n in atTop, ∃ x, ε ≤ dist (f x) (F n x) := by
        simpa only [Metric.tendstoUniformly_iff, not_forall, Classical.not_imp,
          not_eventually, not_lt, exists_prop] using hn
      obtain ⟨ε, hε, hb⟩ := hb
      obtain ⟨φ, hφ, hbφ⟩ := extraction_of_frequently_atTop hb
      choose s hs using hbφ
      obtain ⟨x, ψ, hψ, hx⟩ := CompactSpace.tendsto_subseq s
      let θ : ℕ → ℕ := φ ∘ ψ
      have hθ : StrictMono θ := hφ.comp hψ
      let t : ℕ → α := s ∘ ψ
      let z : ℕ → α := fun n => if h : ∃ k, θ k = n then t h.choose else x
      have hzθ (k : ℕ) : z (θ k) = t k := by
        dsimp [z]
        split_ifs with h
        · exact congrArg t (hθ.injective h.choose_spec)
        · exact (h ⟨k, rfl⟩).elim
      have hz : Tendsto z atTop (nhds x) := by
        apply Metric.tendsto_atTop.mpr
        intro δ hδ
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx δ hδ
        refine ⟨θ N, fun n hn => ?_⟩
        dsimp [z]
        split_ifs with he
        · have hk : N ≤ he.choose := hθ.le_iff_le.mp (by rwa [he.choose_spec])
          exact hN he.choose hk
        · simpa using hδ
      have hdiag := (h z x hz).comp hθ.tendsto_atTop
      have hlim : Tendsto (fun n => dist (f (t n)) (F (θ n) (t n))) atTop (nhds 0) := by
        simpa only [t, Function.comp_apply, hzθ, dist_self] using (hf.tendsto x |>.comp hx).dist hdiag
      have hbad : ∀ n, ε ≤ dist (f (t n)) (F (θ n) (t n)) := fun n => hs (ψ n)
      exact hε.not_ge (ge_of_tendsto hlim (Eventually.of_forall hbad))
  · let F : ℕ → ℕ → ℝ := fun n x => if x = n then 1 else 0
    refine ⟨F, fun _ => continuous_of_discreteTopology, ?_, ?_⟩
    · intro s x hs
      have he : ∀ᶠ n in atTop, s n = x := hs (isOpen_discrete {x} |>.mem_nhds (mem_singleton x))
      have hz : ∀ᶠ n in atTop, F n (s n) = 0 := (he.and (eventually_gt_atTop x)).mono (by
        intro n hn
        simp only [F, hn.1, if_neg (Nat.ne_of_lt hn.2)])
      exact tendsto_const_nhds.congr' (hz.mono (fun _ h => h.symm))
    · intro h
      have he := (Metric.tendstoUniformly_iff.mp h) (1 / 2) (by norm_num)
      obtain ⟨n, hn⟩ := he.exists
      have hbad := hn n
      norm_num [F, Real.dist_eq] at hbad
abbrev UniformConvergenceDiagonalCriterion := exercise_4

end Kaplansky.SetTheoryAndMetricSpaces.Section5_3
