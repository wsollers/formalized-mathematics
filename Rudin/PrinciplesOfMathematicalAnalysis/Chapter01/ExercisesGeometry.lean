import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.Exercises02
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Connected
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
open scoped RealInnerProductSpace

noncomputable def exercise_1_16_locus {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin k)) := {z | ‖z-x‖ = r ∧ ‖z-y‖ = r}
noncomputable abbrev EqualDistanceLocus := @exercise_1_16_locus

theorem helper_equal_distance_coordinates {k : ℕ} (x y z : EuclideanSpace ℝ (Fin k))
    (r : ℝ) (hr : 0 ≤ r) :
    z ∈ exercise_1_16_locus x y r ↔
      inner ℝ (y-x) (z - (1/2 : ℝ) • (x+y)) = 0 ∧
      ‖z - (1/2 : ℝ) • (x+y)‖ ^ 2 = r^2 - ‖y-x‖^2/4 := by
  let u := z - (1/2 : ℝ) • (x+y)
  let v := (1/2 : ℝ) • (y-x)
  have hx : z-x = u+v := by dsimp [u,v]; module
  have hy : z-y = u-v := by dsimp [u,v]; module
  have hv : ‖v‖^2 = ‖y-x‖^2/4 := by simp [v,norm_smul]; ring
  have hi : inner ℝ u v = (1/2 : ℝ) * inner ℝ (y-x) u := by
    dsimp [v]
    rw [real_inner_smul_right,real_inner_comm]
  have hp := norm_add_sq_real u v
  have hm := norm_sub_sq_real u v
  change (‖z-x‖=r ∧ ‖z-y‖=r) ↔ _
  rw [hx,hy]
  change _ ↔ inner ℝ (y-x) u = 0 ∧ ‖u‖^2 = _
  rw [hv,hi] at hp hm
  constructor
  · rintro ⟨h1,h2⟩
    rw [h1] at hp; rw [h2] at hm
    constructor <;> nlinarith
  · rintro ⟨hi0,hu⟩
    rw [hi0,hu] at hp hm
    constructor
    · nlinarith [norm_nonneg (u+v)]
    · nlinarith [norm_nonneg (u-v)]
abbrev EqualDistanceLocusCenteredCoordinates := @helper_equal_distance_coordinates

theorem exercise_1_16_none {k : ℕ} (x y : EuclideanSpace ℝ (Fin k))
    (r : ℝ) (hr : 0 < r) (h : 2*r < ‖y-x‖) : exercise_1_16_locus x y r = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨_,he⟩ := (helper_equal_distance_coordinates x y z r hr.le).mp hz
  nlinarith [sq_nonneg ‖z - (1/2 : ℝ) • (x+y)‖,norm_nonneg (y-x)]
abbrev EqualDistanceLocusEmptyBelowHalfSeparation := @exercise_1_16_none

theorem exercise_1_16_singleton {k : ℕ} (x y : EuclideanSpace ℝ (Fin k))
    (r : ℝ) (hr : 0 < r) (h : 2*r = ‖y-x‖) :
    exercise_1_16_locus x y r = {(1/2 : ℝ) • (x+y)} := by
  ext z
  rw [helper_equal_distance_coordinates x y z r hr.le, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_,he⟩
    have hz : ‖z - (1/2 : ℝ) • (x+y)‖ = 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  · rintro rfl
    simp only [sub_self,inner_zero_right,norm_zero,zero_pow (by decide : 2 ≠ 0),true_and]
    nlinarith
abbrev EqualDistanceLocusSingletonAtHalfSeparation := @exercise_1_16_singleton

theorem helper_positive_radius_sphere_infinite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 1 < Module.finrank ℝ E)
    (r : ℝ) (hr : 0 < r) : (Metric.sphere (0 : E) r).Infinite := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hrank : 1 < Module.rank ℝ E := by rw [← Module.finrank_eq_rank]; exact_mod_cast hdim
  apply (isPreconnected_sphere hrank (0 : E) r).infinite_of_nontrivial
  obtain ⟨v,hv⟩ := exists_norm_eq E hr.le
  refine ⟨v, by simpa using hv, -v, by simpa using hv, ?_⟩
  intro he
  have hv0 : v=0 := by
    have htwo : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rw 1 [he]; exact neg_add_cancel v
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  rw [hv0,norm_zero] at hv
  linarith
abbrev PositiveRadiusSphereInfiniteAboveDimensionOne := @helper_positive_radius_sphere_infinite

theorem helper_perpendicular_dimension {k : ℕ} (x y : EuclideanSpace ℝ (Fin k))
    (hxy : x ≠ y) : Module.finrank ℝ (ℝ ∙ (y-x))ᗮ + 1 = k := by
  have h := (ℝ ∙ (y-x)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (sub_ne_zero.mpr hxy.symm)] at h
  simpa [finrank_euclideanSpace,add_comm] using h
abbrev PerpendicularBisectorDimension := @helper_perpendicular_dimension

theorem exercise_1_16_infinite {k : ℕ} (hk : 3 ≤ k) (x y : EuclideanSpace ℝ (Fin k))
    (hxy : x ≠ y) (r : ℝ) (hr : 0 < r) (h : ‖y-x‖ < 2*r) :
    (exercise_1_16_locus x y r).Infinite := by
  let S := (ℝ ∙ (y-x))ᗮ
  let R := Real.sqrt (r^2 - ‖y-x‖^2/4)
  have hdim : 1 < Module.finrank ℝ S := by have := helper_perpendicular_dimension x y hxy; dsimp [S]; omega
  have hpos : 0 < r^2 - ‖y-x‖^2/4 := by nlinarith [norm_nonneg (y-x)]
  have hR : 0 < R := Real.sqrt_pos.mpr hpos
  have hinf := helper_positive_radius_sphere_infinite (E := S) hdim R hR
  let f : S → EuclideanSpace ℝ (Fin k) := fun u => u.val + (1/2 : ℝ) • (x+y)
  have hf : Function.Injective f := by intro u v huv; exact Subtype.ext (add_right_cancel huv)
  apply (hinf.image hf.injOn).mono
  rintro z ⟨u,hu,rfl⟩
  rw [helper_equal_distance_coordinates x y (f u) r hr.le]
  have hp : inner ℝ (y-x) u.val = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp u.property
  have hu' : ‖u.val‖=R := by simpa using hu
  dsimp [f]
  rw [add_sub_cancel_right]
  exact ⟨hp, by rw [hu']; exact Real.sq_sqrt hpos.le⟩
abbrev EqualDistanceLocusInfiniteInDimensionAtLeastThree := @exercise_1_16_infinite

theorem exercise_1_16_plane (x y : EuclideanSpace ℝ (Fin 2)) (hxy : x ≠ y)
    (r : ℝ) (hr : 0 < r) (h : ‖y-x‖ < 2*r) :
    ∃ p q, p ≠ q ∧ exercise_1_16_locus x y r = {p,q} := by
  let S := (ℝ ∙ (y-x))ᗮ
  let m := (1/2 : ℝ) • (x+y)
  let R := Real.sqrt (r^2 - ‖y-x‖^2/4)
  have hdim : Module.finrank ℝ S = 1 := by have := helper_perpendicular_dimension x y hxy; dsimp [S]; omega
  letI : Nontrivial S := Module.nontrivial_of_finrank_pos (R := ℝ) (M := S) (by omega)
  have hpos : 0 < r^2 - ‖y-x‖^2/4 := by nlinarith [norm_nonneg (y-x)]
  have hR : 0 < R := Real.sqrt_pos.mpr hpos
  obtain ⟨v,hv⟩ := exists_norm_eq S hR.le
  have hv0 : v ≠ 0 := by intro he; rw [he,norm_zero] at hv; linarith
  have hvm : inner ℝ (y-x) v.val = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  have hvsq : ‖v.val‖^2 = r^2 - ‖y-x‖^2/4 := by
    change ‖v‖^2 = _; rw [hv]; exact Real.sq_sqrt hpos.le
  refine ⟨v.val+m,-v.val+m,?_,?_⟩
  · intro he
    have hvn : v = -v := Subtype.ext (add_right_cancel he)
    have htwo : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rw 1 [hvn]; exact neg_add_cancel v
    exact hv0 ((smul_eq_zero.mp htwo).resolve_left (by norm_num))
  · ext z
    rw [helper_equal_distance_coordinates x y z r hr.le]
    constructor
    · rintro ⟨hperp,hnorm⟩
      let u : S := ⟨z-m,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hperp⟩
      obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv0).mp hdim u
      have hu : ‖u‖=R := by
        have hs := Real.sq_sqrt hpos.le
        change ‖z-m‖=R
        nlinarith [norm_nonneg (z-m)]
      have hcn : |c|=1 := by
        have ht := congrArg norm hc
        rw [norm_smul,Real.norm_eq_abs,hv,hu] at ht
        nlinarith
      have hcases : c=1 ∨ c= -1 := by
        have hs := sq_abs c
        rw [hcn] at hs
        have : c^2 = (1 : ℝ)^2 := by nlinarith
        exact sq_eq_sq_iff_eq_or_eq_neg.mp this
      rcases hcases with rfl | rfl
      · left
        have he := congrArg Subtype.val hc
        change (1 : ℝ) • v.val = z-m at he
        simpa only [one_smul,sub_eq_iff_eq_add] using he.symm
      · right; exact Set.mem_singleton_iff.mpr (by
          have he := congrArg Subtype.val hc
          change (-1 : ℝ) • v.val = z-m at he
          simpa only [neg_one_smul,sub_eq_iff_eq_add] using he.symm)
    · rintro (rfl | hz)
      · simpa [m] using And.intro hvm hvsq
      · rw [Set.mem_singleton_iff] at hz; subst z
        simpa [m] using And.intro hvm hvsq
abbrev EqualDistanceLocusHasTwoPointsInPlane := @exercise_1_16_plane

theorem exercise_1_16_line (x y : EuclideanSpace ℝ (Fin 1)) (hxy : x ≠ y)
    (r : ℝ) (hr : 0 < r) (h : 2*r ≠ ‖y-x‖) : exercise_1_16_locus x y r = ∅ := by
  have hdim : Module.finrank ℝ (ℝ ∙ (y-x))ᗮ = 0 := by
    have := helper_perpendicular_dimension x y hxy; omega
  have hbot : (ℝ ∙ (y-x))ᗮ = ⊥ := Submodule.finrank_eq_zero.mp hdim
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hperp,hnorm⟩ := (helper_equal_distance_coordinates x y z r hr.le).mp hz
  have hm : z-(1/2 : ℝ) • (x+y) = 0 := by
    have ht := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hperp
    simpa [hbot] using ht
  rw [hm,norm_zero] at hnorm
  have he : 2*r=‖y-x‖ := by nlinarith [norm_nonneg (y-x)]
  exact h he
abbrev EqualDistanceLocusOnLineOnlyAtHalfSeparation := @exercise_1_16_line

theorem exercise_1_17 {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    ‖x+y‖^2 + ‖x-y‖^2 = 2*‖x‖^2 + 2*‖y‖^2 := by
  nlinarith [norm_add_sq_real x y,norm_sub_sq_real x y]
abbrev EuclideanParallelogramIdentity := @exercise_1_17

theorem exercise_1_18 {k : ℕ} (hk : 2 ≤ k) (x : EuclideanSpace ℝ (Fin k)) :
    ∃ y : EuclideanSpace ℝ (Fin k), y ≠ 0 ∧ inner ℝ x y = 0 := by
  by_cases hx : x=0
  · subst x
    letI : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
    obtain ⟨y,hy⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin k))
    exact ⟨y,hy,by simp⟩
  · have hdim : 0 < Module.finrank ℝ (ℝ ∙ x)ᗮ := by
      have h := (ℝ ∙ x).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton hx,finrank_euclideanSpace_fin] at h
      omega
    letI : Nontrivial (ℝ ∙ x)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (M := (ℝ ∙ x)ᗮ) hdim
    obtain ⟨y,hy⟩ := exists_ne (0 : (ℝ ∙ x)ᗮ)
    exact ⟨y.val,fun he => hy (Subtype.ext he),Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property⟩
abbrev NonzeroPerpendicularVectorExists := @exercise_1_18

theorem exercise_1_18_line (x : EuclideanSpace ℝ (Fin 1)) :
    (∃ y : EuclideanSpace ℝ (Fin 1), y ≠ 0 ∧ inner ℝ x y = 0) ↔ x=0 := by
  constructor
  · rintro ⟨y,hy,hxy⟩
    have h : x 0 * y 0 = 0 := by simpa [PiLp.inner_apply,mul_comm] using hxy
    have hy0 : y 0 ≠ 0 := by intro h; apply hy; ext i; fin_cases i; exact h
    have hx0 := (mul_eq_zero.mp h).resolve_right hy0
    ext i; fin_cases i; exact hx0
  · rintro rfl
    obtain ⟨y,hy⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 1))
    exact ⟨y,hy,by simp⟩
abbrev PerpendicularVectorOnLineExistsOnlyAtOrigin := @exercise_1_18_line

noncomputable def exercise_1_19_center {k : ℕ} (a b : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) := (4/3 : ℝ) • b - (1/3 : ℝ) • a
noncomputable abbrev ApolloniusSphereCenter := @exercise_1_19_center

theorem helper_apollonius_squared_identity {k : ℕ} (a b x : EuclideanSpace ℝ (Fin k)) :
    ‖x-a‖^2 - 4*‖x-b‖^2 = -3*‖x-exercise_1_19_center a b‖^2 + (4/3 : ℝ)*‖b-a‖^2 := by
  simp only [exercise_1_19_center, ← real_inner_self_eq_norm_sq, inner_sub_left,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm a x,real_inner_comm b x,real_inner_comm a b]
  ring
abbrev ApolloniusSquaredDistanceIdentity := @helper_apollonius_squared_identity

theorem helper_exercise_1_19_nonnegative_radius {k : ℕ} (a b x : EuclideanSpace ℝ (Fin k)) :
    ‖x-a‖ = 2*‖x-b‖ ↔ ‖x-exercise_1_19_center a b‖ = (2/3 : ℝ)*‖b-a‖ := by
  have h := helper_apollonius_squared_identity a b x
  constructor <;> intro he <;> nlinarith [norm_nonneg (x-a),norm_nonneg (x-b),
    norm_nonneg (x-exercise_1_19_center a b),norm_nonneg (b-a)]
abbrev ApolloniusLocusWithNonnegativeRadius := @helper_exercise_1_19_nonnegative_radius

theorem helper_exercise_1_19_distinct_centers {k : ℕ} (a b : EuclideanSpace ℝ (Fin k))
    (hab : a ≠ b) : ∃ c : EuclideanSpace ℝ (Fin k), ∃ r : ℝ,
      0 < r ∧ 3 • c = 4 • b - a ∧ 3*r=2*‖b-a‖ ∧
      ∀ x, ‖x-a‖ = 2*‖x-b‖ ↔ ‖x-c‖=r := by
  refine ⟨exercise_1_19_center a b,(2/3 : ℝ)*‖b-a‖,?_,?_,?_,?_⟩
  · exact mul_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
  · dsimp [exercise_1_19_center]; module
  · ring
  · exact helper_exercise_1_19_nonnegative_radius a b
abbrev ApolloniusSphereForDistinctCenters := @helper_exercise_1_19_distinct_centers

theorem helper_exercise_1_19_equal_centers_counterexample :
    ¬ ∃ c : ℝ, ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, |x| = 2*|x| ↔ |x-c|=r := by
  rintro ⟨c,r,hr,h⟩
  have h1 : |c+r|=2*|c+r| := (h (c+r)).mpr (by rw [add_sub_cancel_left,abs_of_pos hr])
  have h2 : |c-r|=2*|c-r| := (h (c-r)).mpr (by
    have he : c-r-c = -r := by ring
    rw [he,abs_neg,abs_of_pos hr])
  have hz1 : c+r=0 := abs_eq_zero.mp (by linarith)
  have hz2 : c-r=0 := abs_eq_zero.mp (by linarith)
  linarith
abbrev PositiveApolloniusRadiusFailsForEqualCenters := @helper_exercise_1_19_equal_centers_counterexample

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
