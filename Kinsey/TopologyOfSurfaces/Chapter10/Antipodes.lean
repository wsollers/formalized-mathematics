import Kinsey.TopologyOfSurfaces.Chapter10.Fields
import Kinsey.TopologyOfSurfaces.Chapter07.Involutions
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter01 Chapter07 Complex Set Metric
noncomputable section

def definition_10_7 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : X → X) (b : Y → Y) (f : X → Y) :=
  Continuous f ∧ ∀ x, f (a x) = b (f x)
abbrev PreservesAntipodes := @definition_10_7

def turn (x : Globe) : Globe :=
  ⟨(I*x.val.1,x.val.2),by
    change normSq (I*x.val.1) + x.val.2^2 = 1
    rw [normSq_mul,normSq_I,one_mul]
    exact x.property⟩

theorem figure_10_5 : definition_10_7 opposite opposite turn := by
  refine ⟨((continuous_const.mul continuous_subtype_val.fst).prodMk
    continuous_subtype_val.snd).subtype_mk _,fun x => Subtype.ext ?_⟩
  exact Prod.ext (mul_neg _ _) rfl
abbrev QuarterTurnAboutPolarAxis := figure_10_5

theorem theorem_10_8 (f : Globe → Circle) :
    ¬ definition_10_7 opposite Neg.neg f := by
  rintro ⟨hc,ho⟩
  let d (z : ℂ) : ℂ := f (cap 1 (by norm_num) z)
  have hd : Continuous d := continuous_subtype_val.comp (hc.comp (cap_continuous _ _))
  obtain ⟨L,hL⟩ := lift_log 0 d hd (fun _ => Circle.coe_ne_zero _)
  have hc' : Continuous (fun z : Circle => (L z).im) :=
    continuous_im.comp (L.continuous.comp continuous_subtype_val)
  obtain ⟨z,_,e⟩ := p012_l23 _ hc'
  have odd : d (↑(-z) : ℂ) = -d z := by
    unfold d
    rw [cap_rim,cap_rim,show equator (-z) = opposite (equator z) by
      apply Subtype.ext; simp [equator,opposite],ho,Circle.coe_neg]
  have h : exp (L z - L (↑(-z) : ℂ)) = -1 := by
    rw [exp_sub,hL,hL,odd,div_neg,div_self]
    exact fun he => exp_ne_zero _ ((hL z).trans he)
  have hi : (L z - L (↑(-z) : ℂ)).im = 0 := sub_eq_zero.mpr e
  have hr := congrArg Complex.re h
  rw [exp_re,hi,Real.cos_zero,mul_one,neg_re,one_re] at hr
  linarith [Real.exp_pos (L z - L (↑(-z) : ℂ)).re]
abbrev NoOddSphereToCircle := theorem_10_8

theorem p211_l34 (f : Globe → ℂ) (h : definition_10_7 opposite Neg.neg f)
    (hn : ∀ x, f x ≠ 0) :
    ∃ g : Globe → Circle, definition_10_7 opposite Neg.neg g ∧
      ∀ x, (g x : ℂ) = ‖f x‖⁻¹ • f x := by
  let g (x) : Circle := ⟨‖f x‖⁻¹ • f x,mem_sphere_zero_iff_norm.mpr
    (norm_smul_inv_norm (𝕜 := ℝ) (hn x))⟩
  refine ⟨g,⟨((h.1.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hn x)).smul h.1).subtype_mk _,
    fun x => Circle.coe_injective ?_⟩,fun _ => rfl⟩
  simp [g,h.2 x]
abbrev OddNormalization := p211_l34

theorem corollary_10_9 (f : Globe → ℂ) (h : definition_10_7 opposite Neg.neg f) :
    ∃ x, f x = 0 := by
  by_contra hn
  obtain ⟨g,hg,_⟩ := p211_l34 f h (fun x hx => hn ⟨x,hx⟩)
  exact theorem_10_8 g hg
abbrev OddPlaneFieldHasZero := corollary_10_9

theorem p212_l06 (f : Globe → ℂ) (h : Continuous f) :
    definition_10_7 opposite Neg.neg (fun x => f x - f (opposite x)) := by
  refine ⟨h.sub (h.comp anti_cont),fun x => ?_⟩
  change f (opposite x) - f (opposite (opposite x)) = -(f x - f (opposite x))
  rw [show opposite (opposite x) = x from anti_twice x,neg_sub]
abbrev OddAntipodalDifference := p212_l06

theorem corollary_10_10 (f : Globe → ℂ) (h : Continuous f) :
    ∃ x, f x = f (opposite x) := by
  obtain ⟨x,hx⟩ := corollary_10_9 _ (p212_l06 f h)
  exact ⟨x,sub_eq_zero.mp hx⟩
abbrev AntipodalPlaneCoincidence := corollary_10_10

theorem exercise_10_5 (f g : Globe → ℝ) (hf : Continuous f) (hg : Continuous g) :
    ∃ x, f x = f (opposite x) ∧ g x = g (opposite x) := by
  let u (x : Globe) : ℂ := f x + g x * I
  have hu : Continuous u := by unfold u; fun_prop
  obtain ⟨x,hx⟩ := corollary_10_10 u hu
  exact ⟨x,by simpa [u] using congrArg Complex.re hx,
    by simpa [u] using congrArg Complex.im hx⟩
abbrev PairRealObservations := exercise_10_5

theorem corollary_10_12 {T : Type*} (temp press : T → Globe → ℝ)
    (ht : ∀ t, Continuous (temp t)) (hp : ∀ t, Continuous (press t)) :
    ∀ t, ∃ x, temp t x = temp t (opposite x) ∧ press t x = press t (opposite x) :=
  fun t => exercise_10_5 _ _ (ht t) (hp t)
abbrev SimultaneousWeatherCoincidence := @corollary_10_12

theorem p212_l13 (A : Set Globe) (ha : IsClosed A) :
    Continuous (fun x => infDist x A) ∧ (∀ x, 0 ≤ infDist x A) ∧
      (A.Nonempty → ∀ x, x ∈ A ↔ infDist x A = 0) :=
  ⟨continuous_infDist_pt _,fun _ => infDist_nonneg,fun h _ => ha.mem_iff_infDist_zero h⟩
abbrev ClosedSetDistance := p212_l13

-- Errata Kinsey-014: `exercise_10_5` gives the one pair that the proof needs.
theorem p212_l16_counterexample (x : Globe) :
    IsClosed ({x} : Set Globe) ∧ infDist x {x} ≠ infDist (opposite x) {x} := by
  refine ⟨isClosed_singleton,?_⟩
  rw [infDist_singleton,infDist_singleton,dist_self]
  exact (dist_pos.mpr (opposite_ne x)).ne
abbrev DistanceIsNotGenerallyEven := p212_l16_counterexample

theorem corollary_10_11 (A B D : Set Globe) (ha : IsClosed A) (hb : IsClosed B)
    (_hd : IsClosed D) (cover : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ D) :
    ∃ x, (x ∈ A ∧ opposite x ∈ A) ∨ (x ∈ B ∧ opposite x ∈ B) ∨
      (x ∈ D ∧ opposite x ∈ D) := by
  obtain ⟨x,h,k⟩ := exercise_10_5 _ _ (continuous_infDist_pt A) (continuous_infDist_pt B)
  have same {S : Set Globe} (hs : IsClosed S) (e : infDist x S = infDist (opposite x) S) :
      x ∈ S ↔ opposite x ∈ S := by
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp
    · rw [hs.mem_iff_infDist_zero hne,hs.mem_iff_infDist_zero hne,e]
  have a := same ha h
  have b := same hb k
  have l := cover x
  have r := cover (opposite x)
  exact ⟨x,by tauto⟩
abbrev ThreeClosedSetsForceAPair := corollary_10_11

theorem exercise_10_3 (S : Set ℂ) : ¬ Nonempty (Globe ≃ₜ S) := by
  rintro ⟨e⟩
  obtain ⟨x,h⟩ := corollary_10_10 _ (continuous_subtype_val.comp e.continuous)
  exact opposite_ne x (e.injective (Subtype.ext h.symm))
abbrev NoPlanarCopyOfTheSphere := exercise_10_3

theorem exercise_10_4 (f : ℂ × ℝ → ℂ) (hf : Continuous f) : ¬ Function.Injective f := by
  intro hi
  obtain ⟨x,h⟩ := corollary_10_10 (fun x => f x.val) (hf.comp continuous_subtype_val)
  exact opposite_ne x (Subtype.ext (hi h.symm))
abbrev ThreeSpaceDoesNotInjectContinuouslyIntoPlane := exercise_10_4

end
end Kinsey.TopologyOfSurfaces.Chapter10
