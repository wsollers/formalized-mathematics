import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Smooth
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Tangent
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Filter Set Metric Chapter01 Chapter02 Complex
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def smoothSliceDefiner (g : ℝ → ℝ) (x : E × ℂ) :=
  x.2.im - g (‖x.1‖ ^ 2 + x.2.re ^ 2)

def smoothSlice (E : Type) [NormedAddCommGroup E] (g : ℝ → ℝ) (s : ℝ) :=
  {x : E × ℂ | smoothSliceDefiner g x = 0 ∧ x.2 = s}

private lemma regularSlices {g : ℝ → ℝ} (smooth : ContDiff ℝ ∞ g) :
    definition_2_2_1 ∞ {x : E × ℂ | smoothSliceDefiner g x = 0} := by
  have d : ContDiff ℝ ∞ (smoothSliceDefiner g : E × ℂ → ℝ) := by
    unfold smoothSliceDefiner
    exact (imCLM.contDiff.comp contDiff_snd).sub (smooth.comp
      ((contDiff_fst.norm_sq ℂ).add ((reCLM.contDiff.comp contDiff_snd).pow 2)))
  intro p hp
  refine ⟨_,hp,univ,univ_mem,isOpen_univ,d.contDiffOn,fun x _ => ⟨?_,Iff.rfl⟩⟩
  let L (t : ℝ) := x + t • ((0:E),I)
  have line : HasDerivAt L ((0:E),I) 0 := by
    simpa [L] using ((hasDerivAt_id' (0 : ℝ)).smul_const ((0:E),I)).const_add x
  have identity : smoothSliceDefiner g ∘ L = fun t => smoothSliceDefiner g x + t := by
    funext t
    simp [L,smoothSliceDefiner,Complex.real_smul]
    ring
  have jet := (d.differentiable (by simp) (L 0)).hasFDerivAt.comp_hasDerivAt 0 line
  rw [identity, show L 0 = x by simp [L]] at jet
  have value := jet.unique ((hasDerivAt_id' (0:ℝ)).const_add (smoothSliceDefiner g x))
  intro zero
  simp [zero] at value


omit [InnerProductSpace ℂ E] in
private lemma sliceIdentity {g : ℝ → ℝ} (flat : ∀ t, 0 ≤ t → (g t = 0 ↔ t ≤ 1))
    {s : ℝ} (hs : s ^ 2 ≤ 1) :
    smoothSlice E g s = closedBall (0:E) (Real.sqrt (1 - s^2)) ×ˢ {(s:ℂ)} := by
  ext ⟨z,w⟩
  change (_ ∧ w = (s:ℂ)) ↔ (_ ∧ w = (s:ℂ))
  by_cases same : w = (s:ℂ)
  · subst w
    simp only [smoothSliceDefiner,ofReal_im,ofReal_re,zero_sub,neg_eq_zero,
      flat _ (by positivity : 0 ≤ ‖z‖^2 + s^2),mem_closedBall,dist_zero_right,
      Real.le_sqrt (norm_nonneg _) (sub_nonneg.mpr hs),and_true,le_sub_iff_add_le]
  · simp [same]

private lemma localSlice (s : ℂ) (r : ℝ) :
    Subvariety (ball (0:E) r ×ˢ univ) (ball (0:E) r ×ˢ {s}) := by
  refine ⟨isOpen_ball.prod isOpen_univ,Set.prod_mono Subset.rfl (subset_univ _),?_⟩
  intro p hp
  refine ⟨_,{fun x : E × ℂ => x.2 - s},isOpen_ball.prod isOpen_univ,hp,?_,?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst f
    exact (differentiable_snd.sub_const _).differentiableOn
  · intro x hx
    simp [hx.1, sub_eq_zero]

private lemma sliceDiameter [Nontrivial E] (s : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    diam (closedBall (0:E) r ×ˢ {s}) = 2*r := by
  let L (z : E) := (z,s)
  have iso : Isometry L := Isometry.of_dist_eq fun _ _ => by
    simp [L,Prod.dist_eq,dist_nonneg]
  have image : L '' closedBall 0 r = closedBall (0:E) r ×ˢ {s} := by
    ext ⟨x,y⟩
    simp [L,eq_comm]
  rw [← image,iso.diam_image,diam_closedBall_eq _ hr]


private lemma noLargerSlice [Nontrivial E] {g : ℝ → ℝ}
    (flat : ∀ t, 0 ≤ t → (g t = 0 ↔ t ≤ 1))
    {U : Set (E × ℂ)} (u : U ∈ 𝓝 ((0:E),(1:ℂ))) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (0,(s:ℂ)) ∈ U ∧
      ¬ ∃ Y, Subvariety U Y ∧ Y ⊆ {x | smoothSliceDefiner g x = 0} ∧
        ∀ᶠ z in 𝓝 (0:E), (z,(s:ℂ)) ∈ Y := by
  obtain ⟨r,h,b⟩ := Metric.mem_nhds_iff.mp u
  have c : ContinuousAt (fun s : ℝ => 1 - s^2) 1 := by fun_prop
  obtain ⟨s,j,a,v,w⟩ := ((eventually_mem_nhdsWithin (s := Iio (1:ℝ)) (a := 1)).and
    (((eventually_gt_nhds (show 0 < (1:ℝ) from one_pos)).and
     ((eventually_mem_set.mpr (ball_mem_nhds (1:ℝ) h)).and
      (c.eventually (gt_mem_nhds (show (1:ℝ)-1^2 < (r/2)^2 by nlinarith))))).filter_mono
        nhdsWithin_le_nhds)).exists
  have lt : s < 1 := j
  let L (z : E) := (z,(s:ℂ))
  have l : MapsTo L (ball 0 r) U := by
    intro z hz
    apply b
    rw [mem_ball,Prod.dist_eq]
    exact max_lt hz (by
      simpa [L,dist_eq_norm_sub,← Complex.ofReal_one,← Complex.ofReal_sub] using mem_ball.mp v)
  refine ⟨s,a,lt,l (mem_ball_self h),?_⟩
  rintro ⟨Y,t,q,e⟩
  obtain ⟨W,k,o,y⟩ := _root_.mem_nhds_iff.mp (inter_mem e (ball_mem_nhds (0:E) h))
  have all := exercise_6_5_5 ⟨isOpen_ball,isConnected_ball h⟩
    (show DifferentiableOn ℂ L (ball 0 r) by unfold L; fun_prop) l t o ⟨0,y⟩
    (fun _ i => (k i).2) (fun _ i => (k i).1)
  obtain ⟨z,norm⟩ := exists_norm_eq E (half_pos h).le
  have member := q (all (show z ∈ ball 0 r by simpa [mem_ball,norm] using half_lt_self h))
  have zero : g (‖z‖^2 + s^2) = 0 := by
    simpa [L,smoothSliceDefiner] using member
  have bad := (flat _ (by positivity)).mp zero
  rw [norm] at bad
  linarith


/-- Example 6.8.7 in every positive horizontal dimension. The local
variety is the open horizontal ball in the coordinate plane w = s. -/
theorem example_6_8_7_general (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Nontrivial E] (g : ℝ → ℝ) (smooth : ContDiff ℝ ∞ g)
    (flat : ∀ t, 0 ≤ t → (g t = 0 ↔ t ≤ 1)) :
    let M := {x : E × ℂ | smoothSliceDefiner g x = 0}
    definition_2_2_1 ∞ M ∧ ((0:E),(1:ℂ)) ∈ M ∧
    (∀ s : ℝ, 0 < s → s < 1 →
      let r := Real.sqrt (1-s^2)
      (∀ᶠ z in 𝓝 (0:E), (z,(s:ℂ)) ∈ M) ∧
      Subvariety (ball (0:E) r ×ˢ univ) (ball (0:E) r ×ˢ {(s:ℂ)}) ∧
      smoothSlice E g s = closure (ball (0:E) r ×ˢ {(s:ℂ)}) ∧
      diam (smoothSlice E g s) = 2*r) ∧
    Tendsto (fun s => diam (smoothSlice E g s)) (𝓝[<] (1:ℝ)) (𝓝 0) ∧
    ∀ U ∈ 𝓝 ((0:E),(1:ℂ)), ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (0,(s:ℂ)) ∈ U ∧
      ¬ ∃ Y, Subvariety U Y ∧ Y ⊆ M ∧ ∀ᶠ z in 𝓝 (0:E), (z,(s:ℂ)) ∈ Y := by
  intro M
  have diameter (s : ℝ) (a : 0 < s) (b : s < 1) :
      diam (smoothSlice E g s) = 2 * Real.sqrt (1-s^2) := by
    rw [sliceIdentity flat (by nlinarith)]
    exact sliceDiameter _ (Real.sqrt_nonneg _)
  refine ⟨regularSlices smooth,?_,?_,?_,fun _ h => noLargerSlice flat h⟩
  · simp [M,smoothSliceDefiner,(flat 1 one_pos.le).mpr le_rfl]
  · intro s a b r
    have pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
    have eq : smoothSlice E g s = closedBall (0:E) r ×ˢ {(s:ℂ)} :=
      sliceIdentity flat (by nlinarith)
    refine ⟨?_,localSlice _ _,?_,diameter s a b⟩
    · filter_upwards [ball_mem_nhds (0:E) pos] with z hz
      have member : (z,(s:ℂ)) ∈ smoothSlice E g s := by
        rw [eq]
        exact ⟨ball_subset_closedBall hz,rfl⟩
      exact member.1
    · rw [eq,closure_prod_eq,closure_ball _ pos.ne',closure_singleton]
  · have limit : Tendsto (fun s : ℝ => 2 * Real.sqrt (1-s^2)) (𝓝[<] 1) (𝓝 0) := by
      simpa using (show Continuous (fun s : ℝ => 2 * Real.sqrt (1-s^2)) by
        fun_prop).continuousWithinAt (s := Iio 1) (x := 1) |>.tendsto
    exact limit.congr' (((eventually_gt_nhds (one_pos : (0:ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.mono fun s hs => (diameter s hs.1 hs.2).symm)
abbrev ShrinkingSmoothHypersurfaceSlices := example_6_8_7_general


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
