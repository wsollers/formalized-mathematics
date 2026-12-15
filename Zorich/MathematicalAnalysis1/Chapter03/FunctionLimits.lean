import Zorich.MathematicalAnalysis1.Chapter03.Existence
import Mathlib.Data.Real.Sign
import Mathlib.Analysis.Normed.Ring.Lemmas

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set
variable {E : Set ℝ} {a A B : ℝ} {f g : ℝ → ℝ}

abbrev approach (s : Set ℝ) (x : ℝ) := 𝓝[s \ {x}] x
abbrev accum (s : Set ℝ) (x : ℝ) := (approach s x).NeBot

-- 127:48-128:7 definition CauchyFunctionLimit | On the deleted domain, require a genuine accumulation point.
theorem definition_3_2_1 : (AccPt a (𝓟 E) ∧ Tendsto f (approach E a) (𝓝 A)) ↔
    accum E a ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ E, 0 < |x-a| → |x-a| < δ → |f x-A| < ε := by
  simp only [accPt_principal_iff_nhdsWithin,accum,approach,Metric.tendsto_nhdsWithin_nhds,
    Real.dist_eq,Set.mem_sdiff,mem_singleton_iff,abs_pos,sub_ne_zero,and_imp]

-- 128:8-21 example DampedOscillation | The center need not be in the domain; the tolerance itself works as radius.
theorem example_3_2_1 :
    Tendsto (fun x : ℝ => x*Real.sin (1/x)) (𝓝[≠] 0) (𝓝 0) ∧
    ∀ x : ℝ, |x*Real.sin (1/x)| ≤ |x| := by
  have k (x : ℝ) : |x*Real.sin (1/x)| ≤ |x| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  refine ⟨Metric.tendsto_nhdsWithin_nhds.mpr fun ε h => ⟨ε,h,fun x _ t => ?_⟩,k⟩
  simpa [Real.dist_eq] using (k x).trans_lt (by simpa [Real.dist_eq] using t : |x| < ε)

-- 128:22-32 definition DeletedNeighborhood | Intersect an open interval through a with the domain before or after deletion.
def definition_3_2_2 (s : Set ℝ) (x l r : ℝ) := (s ∩ Ioo l r,(s \ {x}) ∩ Ioo l r)

-- 128:33-33 claim NonemptyDeleted | Every interval through an accumulation point meets the deleted domain.
theorem p128_l33 (h : AccPt a (𝓟 E)) {l r : ℝ} (u : l < a) (v : a < r) :
    (definition_3_2_2 E a l r).2.Nonempty := by
  obtain ⟨x,⟨i,j⟩,k⟩ := accPt_iff_nhds.mp h _ (Ioo_mem_nhds u v)
  exact ⟨x,⟨j,k⟩,i⟩

-- 128:34-129:7 claim BallInclusion | Image containment for every target radius is equivalent to convergence.
theorem p128_l34 : Tendsto f (approach E a) (𝓝 A) ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      f '' ((E \ {a}) ∩ Metric.ball a δ) ⊆ Metric.ball A ε := by
  simp only [approach,Metric.tendsto_nhdsWithin_nhds,Set.image_subset_iff,subset_def,Set.mem_image,
    mem_preimage,mem_inter_iff,Metric.mem_ball,and_imp]
  constructor <;> intro h ε he <;> obtain ⟨δ,hδ,k⟩ := h ε he <;> refine ⟨δ,hδ,?_⟩
  · rintro _ ⟨x, ⟨hx, hd⟩, rfl⟩; exact k hx hd
  · intro x hx hd; exact k _ ⟨x, ⟨hx, hd⟩, rfl⟩

-- 129:8-35 definition NeighborhoodLimit | Full topological version of the image test.
theorem definition_3_2_3 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {x : X} {y : Y} {u : X → Y} :
    Tendsto u (𝓝[s \ {x}] x) (𝓝 y) ↔
      ∀ V ∈ 𝓝 y, ∃ U ∈ 𝓝 x, u '' (U ∩ (s \ {x})) ⊆ V := by
  simp only [tendsto_def,mem_nhdsWithin_iff_exists_mem_nhds_inter,image_subset_iff]

-- 130:26-36 example OneSidedSigns | Opposite half-lines give different constant limits.
theorem example_3_2_4 : Tendsto Real.sign (𝓝[<] 0) (𝓝 (-1)) ∧
    Tendsto Real.sign (𝓝[>] 0) (𝓝 1) :=
  ⟨tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x h using (Real.sign_of_neg h).symm),
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x h using (Real.sign_of_pos h).symm)⟩

-- 129:37-130:13 example NoSignLimit | Two points inside every deleted ball defeat any proposed value.
theorem example_3_2_2 : (¬ ∃ x, Tendsto Real.sign (𝓝[≠] 0) (𝓝 x)) ∧
    ∀ A δ : ℝ, 0 < δ → ∃ x : ℝ, 0 < |x| ∧ |x| < δ ∧ 1/2 ≤ |Real.sign x-A| := by
  constructor
  · rintro ⟨x,h⟩
    have u := tendsto_nhds_unique (h.mono_left (nhdsLT_le_nhdsNE 0)) example_3_2_4.1
    have v := tendsto_nhds_unique (h.mono_left (nhdsWithin_mono 0
      (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ e => ne_of_gt e))) example_3_2_4.2
    linarith
  intro y d p
  rcases le_total 0 y with k|k
  · refine ⟨-(d/2),?_,?_,?_⟩ <;>
      simp [abs_of_pos (half_pos p),Real.sign_of_neg (neg_neg_of_pos (half_pos p)),le_abs] <;>
      first | linarith | right; linarith
  · refine ⟨d/2,?_,?_,?_⟩ <;>
      simp [abs_of_pos (half_pos p),Real.sign_of_pos (half_pos p),le_abs] <;>
      first | linarith | left; linarith

-- 130:14-16 claim FullDeletedDomain | A domain containing a deleted neighborhood gives the unrestricted punctured filter.
theorem p130_l14 (h : E ∈ 𝓝[≠] a) : approach E a = 𝓝[≠] a := by
  exact nhdsWithin_inter_of_mem h

-- 130:17-24 example AbsoluteSign | Punctured limit one, despite the zero value at the center.
theorem example_3_2_3 : Tendsto (fun x => |Real.sign x|) (𝓝[≠] 0) (𝓝 1) ∧ |Real.sign 0| = 0 := by
  refine ⟨tendsto_const_nhds.congr' ?_,by simp⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  rcases Real.sign_apply_eq_of_ne_zero x hx with h|h <;> simp [h]

def probe (c : ℝ) (n : ℕ) := 1/(c+rank n*(2*Real.pi))
def wave (x : ℝ) := Real.sin (1/x)
lemma probeLimit (c : ℝ) : Tendsto (probe c) atTop (𝓝[≠] 0) := by
  have t : Tendsto (fun n => c+rank n*(2*Real.pi)) atTop atTop :=
    tendsto_atTop_add_const_left atTop c (rankTop.atTop_mul_const (by positivity))
  refine tendsto_nhdsWithin_iff.mpr ⟨by change Tendsto (fun n => 1/_) _ _; simpa [probe,one_div,Pi.inv_def] using t.inv_tendsto_atTop,?_⟩
  exact (t.eventually (eventually_gt_atTop 0)).mono fun n h => (one_div_pos.mpr h).ne'

lemma waveValue {c : ℝ} (hc : -Real.pi ≤ c) (n : ℕ) :
    wave (probe c n) = Real.sin c := by
  have h : 1 ≤ rank n := by unfold rank; simp
  have k : 0 < c+rank n*(2*Real.pi) := by nlinarith [Real.pi_pos]
  rw [wave,probe,one_div,one_div,inv_inv,show rank n = ((n+1:ℕ):ℝ) by simp [rank],
    Real.sin_add_nat_mul_two_pi]

-- 130:37-48 example ReciprocalSine | Both phase probes tend to the same puncture and have incompatible values.
theorem example_3_2_5 : ¬ ∃ A, Tendsto wave (𝓝[≠] 0) (𝓝 A) := by
  rintro ⟨y,t⟩
  have h (c : ℝ) (hc : -Real.pi ≤ c) : y = Real.sin c :=
    tendsto_nhds_unique (t.comp (probeLimit c))
      (tendsto_const_nhds.congr fun n => (waveValue hc n).symm)
  have u := h (Real.pi/2) (by linarith [Real.pi_pos])
  have v := h (-(Real.pi/2)) (by linarith [Real.pi_pos])
  rw [Real.sin_pi_div_two] at u
  rw [Real.sin_neg,Real.sin_pi_div_two] at v
  linarith

-- 130:49-131:19 example PhaseRestrictions | The two specified ranges accumulate at zero with constant restricted images.
theorem example_3_2_6 :
    (accum (range (probe (-(Real.pi/2)))) 0 ∧
      Tendsto wave (approach (range (probe (-(Real.pi/2)))) 0) (𝓝 (-1))) ∧
    (accum (range (probe (Real.pi/2))) 0 ∧
      Tendsto wave (approach (range (probe (Real.pi/2))) 0) (𝓝 1)) := by
  have t (c : ℝ) (p : -Real.pi ≤ c) : accum (range (probe c)) 0 ∧
      Tendsto wave (approach (range (probe c)) 0) (𝓝 (Real.sin c)) := by
    have h := tendsto_nhdsWithin_iff.mp (probeLimit c)
    have u : Tendsto (probe c) atTop (approach (range (probe c)) 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h.1,h.2.mono fun n k => ⟨mem_range_self n,k⟩⟩
    refine ⟨u.neBot,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨n,rfl⟩ := hx.1
    exact (waveValue p n).symm
  simpa using And.intro (t (-(Real.pi/2)) (by linarith [Real.pi_pos]))
    (t (Real.pi/2) (by linarith [Real.pi_pos]))

-- 131:23-49 proposition HeineTest | Select bad points within reciprocal radii for the converse.
theorem proposition_3_2_1 (ha : accum E a) :
    Tendsto f (approach E a) (𝓝 A) ↔
    ∀ x : ℕ → ℝ, (∀ n, x n ∈ E \ {a}) → Tendsto x atTop (𝓝 a) → Tendsto (f ∘ x) atTop (𝓝 A) := by
  constructor
  · exact fun h x d t => h.comp (tendsto_nhdsWithin_iff.mpr ⟨t,.of_forall d⟩)
  intro h
  by_contra k
  rw [approach,Metric.tendsto_nhdsWithin_nhds] at k
  push Not at k
  obtain ⟨ε,p,w⟩ := k
  choose x d u v using fun n => w (1/rank n) (one_div_pos.mpr (rank_pos n))
  have t : Tendsto x atTop (𝓝 a) := tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds example_3_1_1.1
      (fun _ => dist_nonneg) (fun n => (u n).le))
  obtain ⟨n,b⟩ := (Metric.tendsto_nhds.mp (h x d t) ε p).exists
  exact (v n).not_gt b

abbrev CauchyFunctionLimit := @definition_3_2_1
abbrev DampedOscillation := @example_3_2_1
abbrev DeletedNeighborhood := @definition_3_2_2
abbrev NonemptyDeleted := @p128_l33
abbrev BallInclusion := @p128_l34
abbrev NeighborhoodLimit := @definition_3_2_3
abbrev OneSidedSigns := @example_3_2_4
abbrev NoSignLimit := @example_3_2_2
abbrev FullDeletedDomain := @p130_l14
abbrev AbsoluteSign := @example_3_2_3
abbrev ReciprocalSine := @example_3_2_5
abbrev PhaseRestrictions := @example_3_2_6
abbrev HeineTest := @proposition_3_2_1

end
end Zorich.MathematicalAnalysis1.Chapter03
