import Kinsey.TopologyOfSurfaces.Chapter05.LineDrawings

/-! The third example of Figure 4.4: a globe with three great circles, its center and three axes.
The drawing can be read as the curves alone, as the sphere with its axes, or as the solid ball cut
into eight pieces. Each reading is a complex. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Chapter02 Set Function Topology Metric
noncomputable section

/-- The center, and the two ends of each of the three axes. -/
abbrev Pole := Option (Fin 3 × Bool)

/-- No axis has both ends in the set. -/
def NoAxis (s : Finset Pole) : Prop := ∀ i, ¬(some (i,true) ∈ s ∧ some (i,false) ∈ s)

instance (s) : Decidable (NoAxis s) := by unfold NoAxis; infer_instance

lemma NoAxis.sub {s t : Finset Pole} (h : NoAxis s) (k : t ⊆ s) : NoAxis t :=
  fun i a => h i ⟨k a.1,k a.2⟩

/-- The sum of the absolute values of the coordinates. -/
def size (y : Point 3) : ℝ := ∑ i, |y i|

private lemma size_nonneg (y : Point 3) : 0 ≤ size y := Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma size_zero {y : Point 3} : size y = 0 ↔ y = 0 := by
  constructor
  · intro h
    ext i
    exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp h i (Finset.mem_univ i))
  · rintro rfl; simp [size]

private lemma size_smul {c : ℝ} (hc : 0 ≤ c) (y : Point 3) : size (c • y) = c * size y := by
  simp only [size,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hc,Finset.mul_sum]

private lemma size_cont : Continuous size :=
  continuous_finsetSum _ fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs

/-- Push a point outward, so that the octahedron becomes the round ball. -/
def swell (y : Point 3) : Point 3 := (size y / ‖y‖) • y

/-- The inverse of `swell`. -/
def flatten (z : Point 3) : Point 3 := (‖z‖ / size z) • z

private lemma swell_norm (y : Point 3) : ‖swell y‖ = size y := by
  by_cases h : y = 0
  · subst h; simp [swell,size]
  · rw [swell,norm_smul,Real.norm_of_nonneg (div_nonneg (size_nonneg y) (norm_nonneg y)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

private lemma flatten_size (z : Point 3) : size (flatten z) = ‖z‖ := by
  by_cases h : z = 0
  · subst h; simp [flatten,size]
  · rw [flatten,size_smul (div_nonneg (norm_nonneg z) (size_nonneg z)),
      div_mul_cancel₀ _ (size_zero.not.mpr h)]

private lemma flatten_swell (y : Point 3) : flatten (swell y) = y := by
  by_cases h : y = 0
  · subst h; simp [flatten,swell]
  have a := norm_ne_zero_iff.mpr h
  have b := size_zero.not.mpr h
  rw [flatten,swell_norm,swell,size_smul (div_nonneg (size_nonneg y) (norm_nonneg y)),smul_smul]
  have : size y / (size y / ‖y‖ * size y) * (size y / ‖y‖) = 1 := by field_simp
  rw [this,one_smul]

private lemma swell_flatten (z : Point 3) : swell (flatten z) = z := by
  by_cases h : z = 0
  · subst h; simp [flatten,swell]
  have a := norm_ne_zero_iff.mpr h
  have b := size_zero.not.mpr h
  rw [swell,flatten_size,flatten,norm_smul,
    Real.norm_of_nonneg (div_nonneg (norm_nonneg z) (size_nonneg z)),smul_smul]
  have : ‖z‖ / (‖z‖ / size z * ‖z‖) * (‖z‖ / size z) = 1 := by field_simp
  rw [this,one_smul]

private lemma swell_cont : Continuous swell := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases h : y = 0
  · subst h
    have z : swell 0 = 0 := by simp [swell]
    unfold ContinuousAt
    rw [z]
    refine squeeze_zero_norm (fun y => (swell_norm y).le) ?_
    have := size_cont.tendsto 0
    rwa [size_zero.mpr rfl] at this
  · exact (size_cont.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr h)).smul
      continuousAt_id

/-- The coordinates of a weighted sum of poles. -/
def coordinates (x : Pole → ℝ) : Point 3 := WithLp.toLp 2 fun i => x (some (i,true)) - x (some (i,false))

private lemma coordinates_cont : Continuous coordinates :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => (continuous_apply _).sub (continuous_apply _))

/-- The weights of a point of the octahedron. -/
def weights (y : Point 3) : Pole → ℝ
  | none => 1 - size y
  | some (i,true) => max (y i) 0
  | some (i,false) => max (-y i) 0

private lemma coordinates_weights (y : Point 3) : coordinates (weights y) = y := by
  ext i
  change max (y i) 0 - max (-y i) 0 = y i
  rcases le_total 0 (y i) with h | h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring

private lemma pole_sum (x : Pole → ℝ) :
    ∑ v, x v = x none + ∑ i, (x (some (i,true)) + x (some (i,false))) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]

private lemma weights_simplex {y : Point 3} (h : size y ≤ 1) : weights y ∈ stdSimplex ℝ Pole := by
  refine ⟨?_,?_⟩
  · rintro (_ | ⟨i,_ | _⟩)
    · exact sub_nonneg.mpr h
    · exact le_max_right _ _
    · exact le_max_right _ _
  · rw [pole_sum]
    change 1 - size y + ∑ i, (max (y i) 0 + max (-y i) 0) = 1
    have : ∑ i, (max (y i) 0 + max (-y i) 0) = size y := Finset.sum_congr rfl fun i _ => by
      rcases le_total 0 (y i) with h | h
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h,add_zero]
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h,zero_add]
    rw [this]; ring

private lemma weights_coordinates {x : Pole → ℝ} (hx : x ∈ stdSimplex ℝ Pole) {s : Finset Pole}
    (hs : NoAxis s) (off : ∀ v, v ∉ s → x v = 0) : weights (coordinates x) = x := by
  have one (i) : x (some (i,true)) = 0 ∨ x (some (i,false)) = 0 := by
    by_cases a : some (i,true) ∈ s
    · exact .inr (off _ fun b => hs i ⟨a,b⟩)
    · exact .inl (off _ a)
  have at' (i) : coordinates x i = x (some (i,true)) - x (some (i,false)) := rfl
  have sum : size (coordinates x) = ∑ i, (x (some (i,true)) + x (some (i,false))) :=
    Finset.sum_congr rfl fun i _ => by
      rw [at']
      rcases one i with h | h
      · rw [h,zero_sub,abs_neg,zero_add,abs_of_nonneg (hx.1 _)]
      · rw [h,sub_zero,add_zero,abs_of_nonneg (hx.1 _)]
  funext v
  rcases v with _ | ⟨i,_ | _⟩
  · change 1 - size (coordinates x) = _
    have := (pole_sum x).symm.trans hx.2
    rw [sum]; linarith
  · change max (-coordinates x i) 0 = _
    rw [at',neg_sub]
    have p := hx.1 (some (i,true))
    have q := hx.1 (some (i,false))
    rcases one i with h | h
    · rw [h,sub_zero,max_eq_left q]
    · rw [h,zero_sub,max_eq_right (neg_nonpos.mpr p)]
  · change max (coordinates x i) 0 = _
    rw [at']
    have p := hx.1 (some (i,true))
    have q := hx.1 (some (i,false))
    rcases one i with h | h
    · rw [h,zero_sub,max_eq_right (neg_nonpos.mpr q)]
    · rw [h,sub_zero,max_eq_left p]

/-- The point of the round ball with given weights. -/
def onGlobe (x : Pole → ℝ) : Point 3 := swell (coordinates x)

open scoped Classical in
/-- The smallest piece containing a point: the center if the point is inside the sphere, and the
end of an axis for each nonzero coordinate. -/
def support (z : Point 3) : Finset Pole :=
  (if ‖z‖ < 1 then {none} else ∅) ∪
    (Finset.univ.filter fun i => z i ≠ 0).image fun i => some (i,decide (0 < z i))

private lemma support_none {z : Point 3} : none ∈ support z ↔ ‖z‖ < 1 := by
  by_cases h : ‖z‖ < 1 <;> simp [support,h]

private lemma support_up {z : Point 3} {i} : some (i,true) ∈ support z ↔ 0 < z i := by
  by_cases h : ‖z‖ < 1 <;> simp [support,h] <;> exact fun k => k.ne'

private lemma support_down {z : Point 3} {i} : some (i,false) ∈ support z ↔ z i < 0 := by
  by_cases h : ‖z‖ < 1 <;> simp [support,h] <;>
    exact ⟨fun k => lt_of_le_of_ne k.2 k.1,fun k => ⟨k.ne,k.le⟩⟩

private lemma support_axis (z : Point 3) : NoAxis (support z) :=
  fun _ h => lt_asymm (support_up.mp h.1) (support_down.mp h.2)

private lemma support_nonempty (z : Point 3) : (support z).Nonempty := by
  by_cases h : ∀ i, z i = 0
  · have : z = 0 := by ext i; exact h i
    exact ⟨none,support_none.mpr (by rw [this]; simp)⟩
  · push Not at h
    obtain ⟨i,h⟩ := h
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨_,support_down.mpr h⟩
    · exact ⟨_,support_up.mpr h⟩

private lemma support_card (z : Point 3) :
    (support z).card = (if ‖z‖ < 1 then 1 else 0) + (Finset.univ.filter fun i => z i ≠ 0).card := by
  classical
  rw [support,Finset.card_union_of_disjoint,Finset.card_image_of_injective]
  · split_ifs <;> rfl
  · exact fun i j h => congrArg Prod.fst (Option.some.inj h)
  · split_ifs
    · simp
    · exact Finset.disjoint_empty_left _

private lemma weights_support {z : Point 3} (hz : ‖z‖ ≤ 1) (v : Pole) :
    weights (flatten z) v ≠ 0 ↔ v ∈ support z := by
  have sign (i) : ∃ c : ℝ, 0 < c ∧ flatten z i = c * z i ∨ z i = 0 ∧ flatten z i = 0 := by
    by_cases h : z = 0
    · exact ⟨1,.inr ⟨by simp [h],by simp [h,flatten]⟩⟩
    · exact ⟨_,.inl ⟨div_pos (norm_pos_iff.mpr h) ((size_nonneg z).lt_of_ne' (size_zero.not.mpr h)),rfl⟩⟩
  rcases v with _ | ⟨i,_ | _⟩
  · rw [support_none]
    change 1 - size (flatten z) ≠ 0 ↔ _
    rw [flatten_size,sub_ne_zero]
    exact ⟨fun h => lt_of_le_of_ne hz h.symm,fun h => h.ne'⟩
  · rw [support_down]
    change max (-flatten z i) 0 ≠ 0 ↔ _
    rw [Ne,max_eq_right_iff,not_le,neg_pos]
    obtain ⟨c,⟨hc,h⟩ | ⟨h,k⟩⟩ := sign i
    · rw [h]; exact ⟨fun k => by by_contra n; exact absurd k (not_lt.mpr (mul_nonneg hc.le (not_lt.mp n))),
        fun k => mul_neg_of_pos_of_neg hc k⟩
    · rw [h,k]
  · rw [support_up]
    change max (flatten z i) 0 ≠ 0 ↔ _
    rw [Ne,max_eq_right_iff,not_le]
    obtain ⟨c,⟨hc,h⟩ | ⟨h,k⟩⟩ := sign i
    · rw [h]; exact mul_pos_iff_of_pos_left hc
    · rw [h,k]

/-- The curved pieces of the ball. -/
def globeCells : Cells (Finset Pole) (Point 3) := (flatCells Pole).push onGlobe

/-- Every family of pieces without opposite poles is a complex, and its space consists of the
points whose smallest piece is in the family. -/
theorem globe_complex {K : Set (Finset Pole)} (hK : Family K) (na : ∀ s ∈ K, NoAxis s) :
    CellComplex globeCells K ∧
    Realization globeCells K = {z | ‖z‖ ≤ 1 ∧ support z ∈ K} := by
  have back {x : Pole → ℝ} (hx : x ∈ stdSimplex ℝ Pole) {s} (hs : s ∈ K) (off : ∀ v, v ∉ s → x v = 0) :
      weights (flatten (onGlobe x)) = x := by
    rw [onGlobe,flatten_swell]
    exact weights_coordinates hx (na s hs) off
  have cont : Continuous onGlobe := swell_cont.comp coordinates_cont
  have inj : InjOn onGlobe (Realization (flatCells Pole) K) := by
    rw [flat_fills hK]
    rintro x ⟨hx,s,hs,ox⟩ y ⟨hy,t,ht,oy⟩ k
    rw [← back hx hs ox,← back hy ht oy,k]
  have p := push_complex (flat_complex hK) (flat_compact K hK) cont.continuousOn inj
  refine ⟨p.1,p.2.trans ?_⟩
  rw [flat_fills hK]
  ext z
  constructor
  · rintro ⟨x,⟨hx,s,hs,ox⟩,rfl⟩
    have b := back hx hs ox
    have le : ‖onGlobe x‖ ≤ 1 := by
      have c : 1 - size (coordinates x) = x none :=
        congrFun (weights_coordinates hx (na s hs) ox) none
      have := hx.1 none
      rw [onGlobe,swell_norm]; linarith
    refine ⟨le,hK.2 s hs _ (fun v hv => ?_) (support_nonempty _)⟩
    have := (weights_support le v).mpr hv
    rw [b] at this
    by_contra n
    exact this (ox v n)
  · rintro ⟨hz,hs⟩
    refine ⟨weights (flatten z),⟨weights_simplex ((flatten_size z).trans_le hz),_,hs,fun v hv => ?_⟩,?_⟩
    · by_contra n
      exact hv ((weights_support hz v).mp n)
    · rw [onGlobe,coordinates_weights,swell_flatten]

/-- The center, the poles, the radii and the arcs. -/
def globeCurves : Set (Finset Pole) := {s | s.Nonempty ∧ NoAxis s ∧ s.card ≤ 2}

/-- The curves together with the eight curved triangles on the sphere. -/
def globeShell : Set (Finset Pole) := {s | s.Nonempty ∧ NoAxis s ∧ (s.card ≤ 2 ∨ none ∉ s)}

/-- All pieces, including the eight solid ones. -/
def globeSolid : Set (Finset Pole) := {s | s.Nonempty ∧ NoAxis s}

private lemma curves_family : Family globeCurves :=
  ⟨fun _ h => h.1,fun _ h _ k n => ⟨n,h.2.1.sub k,(Finset.card_le_card k).trans h.2.2⟩⟩
private lemma shell_family : Family globeShell :=
  ⟨fun _ h => h.1,fun _ h _ k n => ⟨n,h.2.1.sub k,
    h.2.2.imp (Finset.card_le_card k).trans fun a b => a (k b)⟩⟩
private lemma solid_family : Family globeSolid :=
  ⟨fun _ h => h.1,fun _ h _ k n => ⟨n,h.2.sub k⟩⟩

/-- The three axes inside the ball. -/
def axes : Set (Point 3) := {z | ‖z‖ ≤ 1 ∧ ∃ i, ∀ j, j ≠ i → z j = 0}

/-- The three great circles in the coordinate planes. -/
def greatCircles : Set (Point 3) := {z | ‖z‖ = 1 ∧ ∃ i, z i = 0}

private lemma few_one {z : Point 3} :
    (Finset.univ.filter fun i => z i ≠ 0).card ≤ 1 ↔ ∃ i, ∀ j, j ≠ i → z j = 0 := by
  rw [Finset.card_le_one_iff_subset_singleton]
  refine exists_congr fun i => ?_
  simp only [Finset.subset_iff,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  exact forall_congr' fun j => not_imp_comm

private lemma few_two {z : Point 3} :
    (Finset.univ.filter fun i => z i ≠ 0).card ≤ 2 ↔ ∃ i, z i = 0 := by
  constructor
  · intro h
    by_contra n
    push Not at n
    rw [Finset.filter_true_of_mem fun i _ => n i] at h
    simp at h
  · rintro ⟨i,h⟩
    have : (Finset.univ.filter fun i => z i ≠ 0) ⊆ Finset.univ.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨fun e => (Finset.mem_filter.mp hj).2 (e ▸ h),Finset.mem_univ j⟩
    exact (Finset.card_le_card this).trans (by simp)

private lemma curve_points {z : Point 3} (hz : ‖z‖ ≤ 1) :
    (support z).card ≤ 2 ↔ z ∈ greatCircles ∪ axes := by
  rw [support_card]
  by_cases h : ‖z‖ < 1
  · rw [if_pos h]
    have : 1 + (Finset.univ.filter fun i => z i ≠ 0).card ≤ 2 ↔
      (Finset.univ.filter fun i => z i ≠ 0).card ≤ 1 := by omega
    rw [this,few_one]
    exact ⟨fun k => .inr ⟨hz,k⟩,fun k => k.elim (fun k => absurd k.1 h.ne) fun k => k.2⟩
  · rw [if_neg h,zero_add]
    refine ⟨fun k => .inl ⟨le_antisymm hz (not_lt.mp h),few_two.mp k⟩,fun k => k.elim
      (fun k => few_two.mpr k.2) fun k => (few_one.mpr k.2).trans Nat.one_le_ofNat⟩

private lemma globe_count (K : Set (Finset Pole)) [DecidablePred (· ∈ K)] (k : ℕ) :
    cellCount globeCells K k = (Finset.univ.filter fun s : Finset Pole => s ∈ K ∧ s.card - 1 = k).card := by
  refine cell_count _ fun s => ?_
  rw [Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_univ _,h⟩,fun h => h.2⟩

instance : DecidablePred (· ∈ globeCurves) := fun s =>
  inferInstanceAs (Decidable (s.Nonempty ∧ NoAxis s ∧ s.card ≤ 2))
instance : DecidablePred (· ∈ globeShell) := fun s =>
  inferInstanceAs (Decidable (s.Nonempty ∧ NoAxis s ∧ (s.card ≤ 2 ∨ none ∉ s)))
instance : DecidablePred (· ∈ globeSolid) := fun s =>
  inferInstanceAs (Decidable (s.Nonempty ∧ NoAxis s))

/-- Figure 4.4, right, read as curves: three great circles and three axes. -/
theorem figure_4_4_curves :
    CellComplex globeCells globeCurves ∧ Realization globeCells globeCurves = greatCircles ∪ axes ∧
    cellCount globeCells globeCurves 0 = 7 ∧ cellCount globeCells globeCurves 1 = 18 ∧
    cellCount globeCells globeCurves 2 = 0 := by
  have h := globe_complex curves_family fun _ h => h.2.1
  refine ⟨h.1,h.2.trans (ext fun z => ⟨fun k => (curve_points k.1).mp k.2.2.2,fun k => ?_⟩),?_,?_,?_⟩
  · have hz : ‖z‖ ≤ 1 := k.elim (fun k => k.1.le) fun k => k.1
    exact ⟨hz,support_nonempty z,support_axis z,(curve_points hz).mpr k⟩
  all_goals rw [globe_count]; decide +kernel

/-- Figure 4.4, right, read as a sphere with its axes: the great circles cut the sphere into eight
curved triangles. -/
theorem figure_4_4_shell :
    CellComplex globeCells globeShell ∧
    Realization globeCells globeShell = sphere (0 : Point 3) 1 ∪ axes ∧
    cellCount globeCells globeShell 0 = 7 ∧ cellCount globeCells globeShell 1 = 18 ∧
    cellCount globeCells globeShell 2 = 8 ∧ cellCount globeCells globeShell 3 = 0 := by
  have h := globe_complex shell_family fun _ h => h.2.1
  refine ⟨h.1,h.2.trans (ext fun z => ⟨fun k => ?_,fun k => ?_⟩),?_,?_,?_,?_⟩
  · rcases k.2.2.2 with c | c
    · exact ((curve_points k.1).mp c).imp (fun c => mem_sphere_zero_iff_norm.mpr c.1) id
    · exact .inl (mem_sphere_zero_iff_norm.mpr (le_antisymm k.1 (not_lt.mp (support_none.not.mp c))))
  · rcases k with k | k
    · have e := mem_sphere_zero_iff_norm.mp k
      exact ⟨e.le,support_nonempty z,support_axis z,.inr (support_none.not.mpr (not_lt.mpr e.ge))⟩
    · exact ⟨k.1,support_nonempty z,support_axis z,.inl ((curve_points k.1).mpr (.inr k))⟩
  all_goals rw [globe_count]; decide +kernel

/-- Figure 4.4, right, read as a solid ball in eight pieces. -/
theorem figure_4_4_solid :
    CellComplex globeCells globeSolid ∧
    Realization globeCells globeSolid = closedBall (0 : Point 3) 1 ∧
    cellCount globeCells globeSolid 0 = 7 ∧ cellCount globeCells globeSolid 1 = 18 ∧
    cellCount globeCells globeSolid 2 = 20 ∧ cellCount globeCells globeSolid 3 = 8 := by
  have h := globe_complex solid_family fun _ h => h.2
  refine ⟨h.1,h.2.trans (ext fun z => ⟨fun k => mem_closedBall_zero_iff.mpr k.1,fun k =>
    ⟨mem_closedBall_zero_iff.mp k,support_nonempty z,support_axis z⟩⟩),?_,?_,?_,?_⟩
  all_goals rw [globe_count]; decide +kernel

/-- Figure 4.4: the graph, the open book and the globe are complexes, in every reading of the
globe. Their spaces are described in `figure_4_4_deer`, `figure_4_4_book`, `figure_4_4_curves`,
`figure_4_4_shell` and `figure_4_4_solid`. -/
theorem figure_4_4 :
    (CellComplex (drawnCells (planePoint deerPoint)) (graphSets deerEdge) ∧
      Realization (drawnCells (planePoint deerPoint)) (graphSets deerEdge) =
        ⋃ i, segment ℝ (planePoint deerPoint (deerEdge i).1) (planePoint deerPoint (deerEdge i).2)) ∧
    (CellComplex bookCells (graphSets pageEdge ×ˢ univ) ∧
      Realization bookCells (graphSets pageEdge ×ˢ univ) =
        (⋃ i, segment ℝ (planePoint pagePoint 0) (planePoint pagePoint (pageEdge i).2)) ×ˢ
          Icc (-1) 1) ∧
    (CellComplex globeCells globeCurves ∧
      Realization globeCells globeCurves = greatCircles ∪ axes) ∧
    (CellComplex globeCells globeShell ∧
      Realization globeCells globeShell = sphere (0 : Point 3) 1 ∪ axes) ∧
    (CellComplex globeCells globeSolid ∧
      Realization globeCells globeSolid = closedBall (0 : Point 3) 1) :=
  ⟨⟨figure_4_4_deer.1,figure_4_4_deer.2.1⟩,⟨figure_4_4_book.1,figure_4_4_book.2.1⟩,
    ⟨figure_4_4_curves.1,figure_4_4_curves.2.1⟩,⟨figure_4_4_shell.1,figure_4_4_shell.2.1⟩,
    figure_4_4_solid.1,figure_4_4_solid.2.1⟩

abbrev DeerBookAndGlobe := figure_4_4

end
end Kinsey.TopologyOfSurfaces.Chapter05
