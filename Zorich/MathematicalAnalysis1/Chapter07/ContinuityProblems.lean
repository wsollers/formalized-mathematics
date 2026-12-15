import Zorich.MathematicalAnalysis1.Chapter07.Spheres

namespace Zorich.MathematicalAnalysis1.Chapter07
noncomputable section
open Filter Topology Set Metric Bornology
open scoped ENNReal
variable {m n : ℕ} {g : Point m → ℝ}

-- 446:5-6 exercise OpenStrictSublevel | Strict sublevel sets of continuous scalar functions are open.
theorem exercise_7_2_1_a (h : Continuous g) (c : ℝ) : IsOpen {x | g x < c} :=
  isOpen_lt h continuous_const

-- 446:7-7 exercise ClosedWeakSublevel | The weak sublevel set is closed.
theorem exercise_7_2_1_b (h : Continuous g) (c : ℝ) : IsClosed {x | g x ≤ c} :=
  isClosed_le h continuous_const

-- 446:8-8 exercise ClosedFiber | Every level set is closed.
theorem exercise_7_2_1_c (h : Continuous g) (c : ℝ) : IsClosed {x | g x = c} :=
  isClosed_eq h continuous_const

-- 446:9-9 exercise CoerciveLevels | Growth to positive infinity, not just escape in magnitude, makes sublevels and fibers compact.
theorem exercise_7_2_1_d (h : Continuous g) (t : Tendsto g (cobounded (Point m)) atTop)
    (c : ℝ) : IsCompact {x | g x ≤ c} ∧ IsCompact {x | g x = c} := by
  have b : IsBounded {x | g x ≤ c} := by
    rw [isBounded_def]
    exact mem_of_superset (t.eventually (eventually_gt_atTop c)) fun x hx => (show ¬g x ≤ c from not_le.mpr (show c < g x from hx))
  exact ⟨proposition_7_1_5.mpr ⟨exercise_7_2_1_b h c,b⟩,
    proposition_7_1_5.mpr ⟨exercise_7_2_1_c h c,b.subset fun _ hx => le_of_eq hx⟩⟩

-- 446:10-10 exercise ClosedOscillationLevels | For an arbitrary scalar function every oscillation superlevel is closed, including an infinite threshold.
theorem exercise_7_2_1_e (g : Point m → ℝ) (ε : ℝ≥0∞) :
    IsClosed {x | ε ≤ oscillation g x} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  have t : oscillation g x < ε := lt_of_not_ge hx
  simp only [oscillation,iInf_lt_iff] at t
  obtain ⟨S,s,h⟩ := t
  obtain ⟨U,k,o,u⟩ := _root_.mem_nhds_iff.mp (mem_map.mp s)
  refine mem_of_superset (o.mem_nhds u) fun y hy => (show ¬ε ≤ oscillation g y from not_le.mpr ?_)
  exact (biInf_le Metric.ediam (show S ∈ (𝓝 y).map g from
    mem_map.mpr (mem_of_superset (o.mem_nhds hy) k))).trans_lt h

-- 446:11-12 exercise OpenPreimageTest | Continuity is equivalent to openness of every open inverse image.
theorem exercise_7_2_2 (f : Point m → Point n) :
    Continuous f ↔ ∀ U, IsOpen U → IsOpen (f ⁻¹' U) := continuous_def

-- 446:13-15 exercise ConnectedImage | Map each connecting path into the image, without any nonemptiness requirement.
theorem exercise_7_2_3_a {E : Set (Point m)} {f : Point m → Point n}
    (h : definition_7_2_9 E) (c : ContinuousOn f E) : definition_7_2_9 (f '' E) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (h x hx y hy).map_continuousOn c

-- 446:16-16 exercise UnionWithCommonPoint | Join through a common point in an arbitrary indexed union.
theorem exercise_7_2_3_b {ι : Type*} (E : ι → Set (Point m))
    (h : ∀ i, definition_7_2_9 (E i)) (p : ∃ x, ∀ i, x ∈ E i) :
    definition_7_2_9 (⋃ i, E i) := by
  obtain ⟨z,hz⟩ := p
  intro x hx y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  exact ((h i x hi z (hz i)).mono (subset_iUnion E i)).trans
    ((h j z (hz j) y hj).mono (subset_iUnion E j))

-- 446:17-17 exercise ClosedHemisphere | Join each member to the last positive unit vector by normalizing its chord; this also works for the one-point hemisphere.
theorem exercise_7_2_3_c (j : ℕ) :
    definition_7_2_9 {x : Point (j+1) | (∑ i, (x i)^2) = 1 ∧ 0 ≤ x (Fin.last j)} := by
  let i := Fin.last j
  let e := EuclideanSpace.single i (1 : ℝ)
  let H := {x : Point (j+1) | (∑ l, (x l)^2) = 1 ∧ 0 ≤ x i}
  have path (x : Point (j+1)) (hx : x ∈ H) : JoinedIn H x e := by
    have nx : ‖x‖ = 1 := by
      have a := (EuclideanSpace.real_norm_sq_eq x).trans hx.1
      nlinarith [norm_nonneg x]
    let u := fun t : ℝ => t • e + (1-t) • x
    have coord (t : ℝ) : u t i = t + (1-t) * x i := by simp [u,e]
    have nz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : u t ≠ 0 := by
      rcases ht.1.eq_or_lt with h|h
      · rw [← h,show u 0 = x by simp [u]]
        exact norm_ne_zero_iff.mp (by rw [nx]; norm_num)
      have l : 0 < u t i := by
        rw [coord]
        exact add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.mpr ht.2) hx.2)
      intro k
      simp [k] at l
    have c : Continuous u := by unfold u; fun_prop
    refine p443_l41.mpr ⟨fun t => ‖u t‖⁻¹ • u t,
      (c.norm.continuousOn.inv₀ (fun t ht => norm_ne_zero_iff.mpr (nz t ht))).smul
        c.continuousOn,by simp [u,nx],by simp [u,e],?_⟩
    intro t ht
    constructor
    · rw [← EuclideanSpace.real_norm_sq_eq]
      dsimp only
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz t ht)),one_pow]
    change 0 ≤ ‖u t‖⁻¹ * u t i
    rw [coord]
    exact mul_nonneg (by positivity) (add_nonneg ht.1 (mul_nonneg (sub_nonneg.mpr ht.2) hx.2))
  exact fun x hx y hy => (path x hx).trans (path y hy).symm

-- 446:18-18 counterexample ZeroSphereSeparation | In dimension one both signs belong to the level, but the intermediate value zero does not.
theorem exercise_7_2_3_d_obstruction :
    ¬ definition_7_2_9 {x : Point 1 | ∑ i, (x i)^2 = 1} := by
  let x := EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)
  let y := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  intro h
  have hx : ∑ i, (x i)^2 = 1 := by norm_num [x]
  have hy : ∑ i, (y i)^2 = 1 := by norm_num [y]
  have iv := global_7_2_d h (example_7_2_6 (0 : Fin 1)).1.continuousOn
    (x := x) (y := y) hx hy
  obtain ⟨z,hz,e⟩ := iv (mem_uIcc_of_le (show x 0 ≤ 0 by norm_num [x])
    (show (0 : ℝ) ≤ y 0 by norm_num [y]))
  change ∑ i, (z i)^2 = 1 at hz
  change z 0 = 0 at e
  simp [e] at hz

-- 446:18-18 correction UnitSpherePaths | The unit sphere is path connected when the ambient dimension exceeds one.
theorem exercise_7_2_3_d_corrected (hm : 1 < m) :
    definition_7_2_9 {x : Point m | ∑ i, (x i)^2 = 1} := by
  have h := p445_l40 hm (show (0:ℝ) ≤ 1 by norm_num)
  rw [(example_7_2_12 m zero_le_one).1,one_pow] at h
  exact h

-- 446:19-20 exercise ConnectedRealInterval | The order interval classification includes all four finite endpoint choices, four rays, the whole line and the vacuous empty case.
theorem exercise_7_2_3_e {E : Set ℝ} (h : definition_7_2_9 E) :
    OrdConnected E ∧ E ∈ ({Icc (sInf E) (sSup E),Ico (sInf E) (sSup E),
      Ioc (sInf E) (sSup E),Ioo (sInf E) (sSup E),Ici (sInf E),Ioi (sInf E),
      Iic (sSup E),Iio (sSup E),univ,∅} : Set (Set ℝ)) := by
  have c : IsPreconnected E := by
    rcases E.eq_empty_or_nonempty with e|n
    · rw [e]; exact isPreconnected_empty
    exact ((p443_l40 E).mpr ⟨n,h⟩).isConnected.2
  exact ⟨c.ordConnected,c.mem_intervals⟩

-- 446:21-23 exercise PathMeetsFrontier | An arbitrary path from an interior point to an exterior point must have a boundary point in its support.
theorem exercise_7_2_3_f {M : Set (Point m)} {α β : ℝ} (h : α ≤ β) (u : ℝ → Point m)
    (c : ContinuousOn u (Icc α β)) (p : u α ∈ interior M) (q : u β ∈ interior Mᶜ) :
    (u '' Icc α β ∩ frontier M).Nonempty := by
  by_contra e
  have s : u '' Icc α β ⊆ interior M ∪ interior Mᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun x hx hf => e ⟨x,hx,hf⟩
  have t := isPreconnected_Icc.image u c
  obtain ⟨z,_,i,j⟩ := t _ _ isOpen_interior isOpen_interior s
    ⟨u α,mem_image_of_mem _ (left_mem_Icc.mpr h),p⟩
    ⟨u β,mem_image_of_mem _ (right_mem_Icc.mpr h),q⟩
  exact (interior_subset j) (interior_subset i)

abbrev OpenStrictSublevel := @exercise_7_2_1_a
abbrev ClosedWeakSublevel := @exercise_7_2_1_b
abbrev ClosedFiber := @exercise_7_2_1_c
abbrev CoerciveLevels := @exercise_7_2_1_d
abbrev ClosedOscillationLevels := @exercise_7_2_1_e
abbrev OpenPreimageTest := @exercise_7_2_2
abbrev ConnectedImage := @exercise_7_2_3_a
abbrev UnionWithCommonPoint := @exercise_7_2_3_b
abbrev ClosedHemisphere := @exercise_7_2_3_c
abbrev ZeroSphereSeparation := @exercise_7_2_3_d_obstruction
abbrev UnitSpherePaths := @exercise_7_2_3_d_corrected
abbrev ConnectedRealInterval := @exercise_7_2_3_e
abbrev PathMeetsFrontier := @exercise_7_2_3_f

end
end Zorich.MathematicalAnalysis1.Chapter07
