import Kinsey.TopologyOfSurfaces.Chapter11.HandledIndex
import Kinsey.TopologyOfSurfaces.Chapter11.SphereCharts

/-! The index sum on the unit sphere, read as the winding number on the rim of
the disc left when a small cap without zeros is removed. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter10 Counting Metric Set Filter Topology
noncomputable section

variable {m N : ℕ} {M : Set (Point N)}

/-- When all zeros lie in a round disc of one chart, the winding number on its
rim is the index sum. -/
theorem disc_total (h : SmoothSubmanifold (m+1+1) M) {v : M → Point N} (hv : TangentVectorField h v)
    (fin : {p | v p = 0}.Finite) (τ : Window (m+1+1) M) {R : ℝ} (hR : 0 ≤ R)
    (far : ∀ p, v p = 0 → p ∈ τ.map '' ball 0 R) : round (τ.pull v) 0 R = total h v := by
  classical
  have fin' : {y | τ.pull v y = 0}.Finite := by
    refine (fin.preimage τ.opened.injective.injOn).subset fun y hy => ?_
    exact (τ.pull_zero y (hv.2 _)).mp hy
  have mem (y) : τ.pull v y = 0 ↔ y ∈ fin'.toFinset := fin'.mem_toFinset.symm
  have far' : Far (τ.pull v) R := fun y hy => by
    obtain ⟨z,hz,e⟩ := far _ ((τ.pull_zero y (hv.2 _)).mp hy)
    rw [← τ.opened.injective e]
    exact mem_ball_zero_iff.mp hz
  rw [zeros_counted _ (τ.pull_cont hv.1) fin'.toFinset rfl mem hR far',
    total_eq h hv (Z := fin'.toFinset.image τ.map) fun p hp => ?_,
    Finset.sum_image fun _ _ _ _ e => τ.opened.injective e]
  · exact Finset.sum_congr rfl fun y _ => (site_eq h hv τ y (lone_of fin _)).symm
  · obtain ⟨y,-,rfl⟩ := far p hp
    exact Finset.mem_image.mpr ⟨y,(mem y).mp ((τ.pull_zero y (hv.2 _)).mpr hp),rfl⟩

/-- The index sum on the unit sphere is two. -/
theorem round_total {v : UnitTwoSphere → Point 3} (hv : TangentVectorField sphere_smooth v)
    (hi : IsolatedZeros v) : total sphere_smooth v = 2 :=
  sphere_total sphere_smooth Chapter04.globeCoordinates.symm hv hi

/-- Figure 11.22 (p. 237, PDF 243). There is a point `y` where the field does not
vanish. Around each such `y` there are caps `U`, as small as desired, which are
round discs about the origin in the projection from `-y`, while what is left of
the sphere is a round disc in the projection from `y`. The two discs have the
same rim. Read on the first disc the field winds zero times around the rim, and
on the second disc twice. All zeros lie in the second disc and their indices add
up to this number. -/
theorem figure_11_22 {v : UnitTwoSphere → Point 3} (hv : TangentVectorField sphere_smooth v)
    (hi : IsolatedZeros v) : (∃ y, v y ≠ 0) ∧
      ∀ y, v y ≠ 0 → ∀ O ∈ 𝓝 y, ∃ r : ℝ, 0 < r ∧ ∃ U : Set UnitTwoSphere,
        IsOpen U ∧ y ∈ U ∧ U ⊆ O ∧
        U = (stereo (-y)).map '' ball 0 r ∧ Uᶜ = (stereo y).map '' closedBall 0 (4/r) ∧
        frontier U = (stereo (-y)).map '' sphere 0 r ∧
        frontier U = (stereo y).map '' sphere 0 (4/r) ∧
        round (m := 0) ((stereo (-y)).pull v) 0 r = 0 ∧
        round (m := 0) ((stereo y).pull v) 0 (4/r) = 2 ∧
        ∃ Z : Finset UnitTwoSphere, (∀ p, p ∈ Z ↔ v p = 0) ∧ (∀ p ∈ Z, p ∉ U) ∧
          ∑ p ∈ Z, site sphere_smooth v p = 2 := by
  have fin : {p | v p = 0}.Finite := exercise_11_19 hv hi
  constructor
  · by_contra k
    push Not at k
    have all : (univ : Set UnitTwoSphere).Finite := fin.subset fun p _ => k p
    let W := stereo ⟨EuclideanSpace.single 0 1,by simp⟩
    have : (univ : Set (Point 2)).Finite :=
      (all.preimage (f := W.map) W.opened.injective.injOn).subset fun _ _ => trivial
    exact Set.infinite_univ this
  · intro y hy O hO
    let σ := stereo (-y)
    have at' : σ.map 0 = y := (stereo_zero _).trans (neg_neg y)
    have near : ∀ᶠ p in 𝓝 y, p ∈ O ∧ v p ≠ 0 :=
      (eventually_mem_set.mpr hO).and (hv.1.continuousAt.eventually_ne hy)
    rw [← at'] at near
    obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (σ.opened.continuous.continuousAt near)
    have rest := stereo_rest y hr
    have cap : frontier (σ.map '' ball 0 r) = σ.map '' sphere 0 r := by
      have c : closure (ball (0 : Point 2) r) = closedBall 0 r := closure_ball _ hr.ne'
      have k := image_closure_of_isCompact (s := ball (0 : Point 2) r) (f := σ.map)
        (by rw [c]; exact isCompact_closedBall _ _) σ.opened.continuous.continuousOn
      rw [(σ.opened.isOpenMap _ isOpen_ball).frontier_eq,← k,c,← image_sdiff σ.opened.injective,
        closedBall_sdiff_ball]
    have off (p) (hp : v p = 0) : p ∉ σ.map '' ball 0 r := by
      rintro ⟨z,hz,rfl⟩
      exact (sub (ball_subset_closedBall hz)).2 hp
    have tot : round (m := 0) ((stereo y).pull v) 0 (4/r) = 2 := by
      rw [disc_total sphere_smooth hv fin (stereo y) (by positivity) fun p hp => ?_,
        round_total hv hi]
      have a : p ∈ (stereo y).map '' closedBall 0 (4/r) := rest.ge (off p hp)
      rw [← ball_union_sphere,image_union] at a
      refine a.resolve_right fun b => ?_
      obtain ⟨z,hz,rfl⟩ := (stereo_rim y hr).le b
      exact (sub (sphere_subset_closedBall hz)).2 hp
    refine ⟨r,hr,σ.map '' ball 0 r,σ.opened.isOpenMap _ isOpen_ball,
      ⟨0,mem_ball_self hr,at'⟩,?_,rfl,rest.symm,cap,cap.trans (stereo_rim y hr).symm,?_,tot,
      fin.toFinset,fun p => fin.mem_toFinset,fun p hp => off p (fin.mem_toFinset.mp hp),?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact (sub (ball_subset_closedBall hz)).1
    · refine round_free (m := 0) (σ.pull_cont hv.1) hr.le fun z hz e => ?_
      exact (sub hz).2 ((σ.pull_zero z (hv.2 _)).mp e)
    · rw [← total_eq sphere_smooth hv fun p hp => fin.mem_toFinset.mpr hp]
      exact round_total hv hi
abbrev SphereIndexCount := @figure_11_22

end
end Kinsey.TopologyOfSurfaces.Chapter11
