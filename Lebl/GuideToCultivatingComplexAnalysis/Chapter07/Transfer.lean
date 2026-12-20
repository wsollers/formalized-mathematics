import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Flux

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Complex Filter Chapter02 InnerProductSpace
open scoped Topology ComplexConjugate
variable {U V : Set ℂ} {u : ℂ → ℝ}

theorem p181_l50 {r : ℝ} (a : 0 < r) {n : ℕ} {x y : ℂ} (p : ℕ → ℂ)
    (s : ∀ i ≤ n, ball (p i) (2*r) ⊆ U)
    (t : ∀ i < n, (ball (p i) r ∩ ball (p (i+1)) r).Nonempty)
    (l : x ∈ ball (p 0) r) (b : y ∈ ball (p n) r) (h : positiveClass U u) :
    u x ≤ 3^(2*(n+1))*u y := by
  have j (i) (hi : i ≤ n) : u x ≤ 3^(2*i+1)*u (p i) := by
    induction i with
    | zero => simpa using (p181_l25 a (s 0 hi) l h).2
    | succ i ih =>
      obtain ⟨w,d,e⟩ := t i hi
      have m := (p181_l25 a (s i (Nat.le_of_succ_le hi)) d h).1
      have k := (p181_l25 a (s _ hi) e h).2
      rw [show 2*(i+1)+1 = (2*i+1)+2 by omega,pow_add,mul_assoc]
      exact (ih (Nat.le_of_succ_le hi)).trans
        (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  rw [show 2*(n+1) = (2*n+1)+1 by omega,pow_succ,mul_assoc]
  exact (j n le_rfl).trans
    (mul_le_mul_of_nonneg_left (p181_l25 a (s n le_rfl) b h).1 (by positivity))
abbrev ExplicitDiscChain := @p181_l50

theorem p184_l25 {p : ℂ} {n : ℤ} {f : ℂ → ℂ} (d : HarmonicAt u p)
    (e : ∀ᶠ z in 𝓝[≠] p, Real.log ‖f z‖ = u z + n * poleLog p z) :
    (n < 0 → ∀ᶠ z in 𝓝[≠] p, 0 < Real.log ‖f z‖) ∧
    (0 < n → ∀ᶠ z in 𝓝[≠] p, Real.log ‖f z‖ < 0) := by
  have c : Tendsto u (𝓝[≠] p) (𝓝 (u p)) := d.1.continuousAt.continuousWithinAt.tendsto
  constructor
  · intro h
    have j : (n:ℝ) < 0 := by exact_mod_cast h
    filter_upwards [e,c.eventually (lt_mem_nhds (sub_lt_self (u p) one_pos)),
      (logDown p).eventually (eventually_lt_atBot ((1-u p)/n))] with z k l m
    rw [k]; linarith [(lt_div_iff_of_neg j).mp m]
  intro h
  have j : 0 < (n:ℝ) := by exact_mod_cast h
  filter_upwards [e,c.eventually (gt_mem_nhds (lt_add_one (u p))),
    (logDown p).eventually (eventually_lt_atBot ((-1-u p)/n))] with z k l m
  rw [k]; linarith [(lt_div_iff₀ j).mp m]
abbrev LogOrderSigns := @p184_l25

theorem p186_l10 {F G : ℂ → ℂ} (o : IsOpen U) (v : IsOpen V)
    (s : MapsTo conj V V) (d : Holomorphic F U) (D : Holomorphic G V)
    (m : MapsTo F U V) (M : MapsTo G V U) (i : LeftInvOn G F U) (j : LeftInvOn F G V)
    (k : ContinuousOn u (U ∩ {z | 0 ≤ (F z).im}))
    (h : Harmonic u (U ∩ {z | 0 < (F z).im}))
    (b : ∀ z ∈ U, (F z).im = 0 → u z = 0) :
    ∃ w, Harmonic w U ∧ EqOn w u (U ∩ {z | 0 ≤ (F z).im}) := by
  have C : ContinuousOn (u ∘ G) (V ∩ {z | 0 ≤ z.im}) :=
    k.comp ((proposition_2_1_3 D).mono inter_subset_left)
      (fun z hz => ⟨M hz.1,by simpa [j hz.1] using hz.2⟩)
  have l : Harmonic (u ∘ G) (V ∩ {z | 0 < z.im}) :=
    exercise_7_1_4_a (V := U ∩ {z | 0 < (F z).im}) (v.inter (isOpen_lt continuous_const continuous_im))
      (fun z hz => D z hz.1) (fun z hz => ⟨M hz.1,by simpa [j hz.1] using hz.2⟩) h
  obtain ⟨H,E⟩ := theorem_7_3_3 v s C l
    (fun z hz y => b _ (M hz) (by rwa [j hz]))
  exact ⟨_,exercise_7_1_4_a o d m H,fun z hz =>
    (E (show F z ∈ V ∩ {w | 0 ≤ w.im} from ⟨m hz.1,hz.2⟩)).trans (congrArg u (i hz.1))⟩
abbrev FlattenedReflection := @p186_l10

theorem p194_l19 {F G : ℂ → ℂ} (o : IsOpen U) (d : Holomorphic F U)
    (c : ContinuousOn F (closure U)) (m : MapsTo F U (ball 0 1))
    (M : MapsTo F (closure U) (closedBall 0 1)) (a : MapsTo F (frontier U) (sphere 0 1))
    (k : ContinuousOn G (sphere 0 1)) (b : MapsTo G (sphere 0 1) (frontier U))
    (e : LeftInvOn G F (frontier U)) (h : ContinuousOn u (frontier U)) :
    Dirichlet U u (extension 0 1 (u ∘ G) ∘ F) := by
  obtain ⟨H,C,E⟩ := theorem_7_2_3 (h.comp k b)
  exact ⟨h,C.comp c M,exercise_7_1_4_a o d m H,
    fun _ hz => (E (a hz)).trans (congrArg u (e hz))⟩
abbrev PullBackDiscSolution := @p194_l19

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
