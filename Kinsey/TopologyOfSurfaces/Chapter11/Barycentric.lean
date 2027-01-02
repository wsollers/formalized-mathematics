import Kinsey.TopologyOfSurfaces.Chapter04.StarCharts
import Kinsey.TopologyOfSurfaces.Chapter05.SimplexCells

/-! A motion of a triangulated space that keeps every simplex in itself. Its
fixed points are the centers of the vertices, edges and triangles. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Flowing
open Set Topology Chapter04 Chapter05
noncomputable section

variable {V : Type*} [Fintype V]

def square (f : V → ℝ) : ℝ := ∑ v, f v ^ 2

/-- Large coordinates grow and small ones shrink. -/
def shift (s : ℝ) (f : V → ℝ) (v : V) : ℝ := f v * (1+s*f v) / (1+s*square f)

lemma square_nonneg (f : V → ℝ) : 0 ≤ square f := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma bottom {s : ℝ} (hs : 0 ≤ s) (f : V → ℝ) : 0 < 1+s*square f := by
  have := mul_nonneg hs (square_nonneg f)
  linarith

lemma shift_change {s : ℝ} (hs : 0 ≤ s) (f : V → ℝ) (v : V) :
    shift s f v - f v = s * (f v * (f v - square f)) / (1+s*square f) := by
  have := (bottom hs f).ne'
  unfold shift
  field_simp
  ring

lemma shift_sum {s : ℝ} (hs : 0 ≤ s) {f : V → ℝ} (one : ∑ v, f v = 1) : ∑ v, shift s f v = 1 := by
  unfold shift
  rw [← Finset.sum_div]
  have : ∑ v, f v * (1+s*f v) = 1+s*square f := by
    rw [square,Finset.mul_sum]
    nth_rw 2 [← one]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [this,div_self (bottom hs f).ne']

variable {I X : Type*} [DecidableEq V] [TopologicalSpace X] (T : Triangulation I V X)

lemma coordinate_sum (x : X) : ∑ v, coordinate T x v = 1 := by
  obtain ⟨i,p,hp⟩ := covered T x
  rw [← coordinate_total T ⟨p,hp⟩]
  exact (Finset.sum_subset (Finset.subset_univ _) fun v _ h => coordinate_off T ⟨p,hp⟩ h).symm

lemma coordinate_le (x : X) (v : V) : coordinate T x v ≤ 1 := by
  rw [← coordinate_sum T x]
  exact Finset.single_le_sum (f := coordinate T x) (fun v _ => coordinate_nonneg T x v)
    (Finset.mem_univ v)

lemma square_le (x : X) : square (coordinate T x) ≤ 1 := by
  rw [← coordinate_sum T x]
  exact Finset.sum_le_sum fun v _ => by
    nlinarith [coordinate_nonneg T x v,coordinate_le T x v]

lemma map_cont [CompactSpace X] {Z : Type*} [TopologicalSpace Z] {f : Z → X}
    (h : ∀ v, Continuous fun z => coordinate T (f z) v) : Continuous f := by
  have e : IsClosedEmbedding (coordinate T) :=
    (continuous_pi fun v => coordinate_cont T v).isClosedEmbedding fun _ _ => coordinate_inj T
  exact e.isInducing.continuous_iff.mpr (continuous_pi h)

/-- Points whose coordinates are close are close. -/
lemma coordinate_control {X : Type*} [MetricSpace X] [CompactSpace X] (T : Triangulation I V X)
    {δ : ℝ} (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧
      ∀ x y, (∀ v, |coordinate T x v - coordinate T y v| < η) → dist x y < δ := by
  have e : IsClosedEmbedding (coordinate T) :=
    (continuous_pi fun v => coordinate_cont T v).isClosedEmbedding fun _ _ => coordinate_inj T
  let j := e.isEmbedding.toHomeomorph
  haveI : CompactSpace (range (coordinate T)) := j.compactSpace
  obtain ⟨η,hη,k⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous j.symm.continuous) δ hδ
  refine ⟨η,hη,fun x y h => ?_⟩
  have : dist (j x) (j y) < η := (dist_pi_lt_iff hη).mpr h
  have := k this
  rwa [j.symm_apply_apply,j.symm_apply_apply] at this

lemma shift_onto {s : ℝ} (hs : 0 ≤ s) (x : X) :
    ∃ y, coordinate T y = shift s (coordinate T x) := by
  obtain ⟨i,p,hp⟩ := covered T x
  have off (v) (h : v ∉ T.labels i) : shift s (coordinate T x) v = 0 := by
    rw [shift,coordinate_off T ⟨p,hp⟩ h,zero_mul,zero_div]
  obtain ⟨y,-,e⟩ := coordinate_onto T i (shift s (coordinate T x)) (fun v => by
    have := coordinate_nonneg T x v
    exact div_nonneg (mul_nonneg this (by positivity)) (bottom hs _).le) off (by
      rw [Finset.sum_subset (Finset.subset_univ _) fun v _ h => off v h]
      exact shift_sum hs (coordinate_sum T x))
  exact ⟨y,e⟩

def flow {s : ℝ} (hs : 0 ≤ s) (x : X) : X := (shift_onto T hs x).choose

lemma flow_at {s : ℝ} (hs : 0 ≤ s) (x : X) :
    coordinate T (flow T hs x) = shift s (coordinate T x) := (shift_onto T hs x).choose_spec

lemma flow_cont [CompactSpace X] {s : ℝ} (hs : 0 ≤ s) : Continuous (flow T hs) := by
  refine map_cont T fun v => ?_
  simp_rw [flow_at]
  unfold shift
  have c := coordinate_cont T v
  have q : Continuous fun x => square (coordinate T x) :=
    continuous_finsetSum _ fun v _ => (coordinate_cont T v).pow 2
  exact (c.mul (continuous_const.add (continuous_const.mul c))).div
    (continuous_const.add (continuous_const.mul q)) fun x => (bottom hs _).ne'

/-- Equal weight on the vertices of a simplex. -/
def even (s : Finset V) (v : V) : ℝ := if v ∈ s then (s.card : ℝ)⁻¹ else 0

lemma even_sum {s : Finset V} (h : s.Nonempty) : ∑ v, even s v = 1 := by
  unfold even
  rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h.card_pos.ne')]

lemma even_onto {s : Finset V} (h : Simplex T.labels s) : ∃ x, coordinate T x = even s := by
  obtain ⟨ne,i,hi⟩ := h
  have off (v) (k : v ∉ T.labels i) : even s v = 0 := if_neg fun a => k (hi a)
  obtain ⟨y,-,e⟩ := coordinate_onto T i (even s) (fun v => by unfold even; split_ifs <;> positivity)
    off (by
      rw [Finset.sum_subset (Finset.subset_univ _) fun v _ h => off v h]
      exact even_sum ne)
  exact ⟨y,e⟩

def center {s : Finset V} (h : Simplex T.labels s) : X := (even_onto T h).choose

lemma center_at {s : Finset V} (h : Simplex T.labels s) : coordinate T (center T h) = even s :=
  (even_onto T h).choose_spec

lemma even_mem {s : Finset V} (h : s.Nonempty) (v : V) : 0 < even s v ↔ v ∈ s := by
  unfold even
  have : (0:ℝ) < s.card := Nat.cast_pos.mpr h.card_pos
  split_ifs with k
  · exact iff_of_true (inv_pos.mpr this) k
  · exact iff_of_false (lt_irrefl _) k

lemma center_inj {s t : Finset V} (hs : Simplex T.labels s) (ht : Simplex T.labels t)
    (e : center T hs = center T ht) : s = t := by
  ext v
  rw [← even_mem hs.1,← even_mem ht.1,← center_at T hs,← center_at T ht,e]

theorem fixed {s : ℝ} (hs : 0 < s) (x : X) :
    flow T hs.le x = x ↔ ∃ t, ∃ h : Simplex T.labels t, center T h = x := by
  constructor
  · intro e
    let f := coordinate T x
    have two (v) : f v = 0 ∨ f v = square f := by
      have k := congrFun (congrArg (coordinate T) e) v
      rw [flow_at] at k
      have d := shift_change hs.le f v
      have z : s * (f v * (f v - square f)) / (1+s*square f) = 0 := by rw [← d]; exact sub_eq_zero.mpr k
      rcases div_eq_zero_iff.mp z with a | a
      · rcases mul_eq_zero.mp a with b | b
        · exact (hs.ne' b).elim
        · rcases mul_eq_zero.mp b with c | c
          · exact Or.inl c
          · exact Or.inr (sub_eq_zero.mp c)
      · exact ((bottom hs.le f).ne' a).elim
    let t := Finset.univ.filter fun v => f v ≠ 0
    have mt (v) : v ∈ t ↔ f v ≠ 0 := by simp [t]
    have one : ∑ v, f v = 1 := coordinate_sum T x
    have tot : (t.card : ℝ) * square f = 1 := by
      rw [← one,← Finset.sum_subset (Finset.subset_univ t) fun v _ h => not_not.mp fun k => h ((mt v).mpr k),
        Finset.sum_congr rfl fun v hv => (two v).resolve_left ((mt v).mp hv),Finset.sum_const,nsmul_eq_mul]
    have ne : t.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro e
      rw [e] at tot
      simp at tot
    obtain ⟨i,p,hp⟩ := covered T x
    have hi : t ⊆ T.labels i := fun v hv => by
      by_contra k
      exact (mt v).mp hv (coordinate_off T ⟨p,hp⟩ k)
    refine ⟨t,⟨ne,i,hi⟩,coordinate_inj T ?_⟩
    rw [center_at]
    funext v
    unfold even
    split_ifs with k
    · exact (eq_inv_of_mul_eq_one_right tot).symm.trans ((two v).resolve_left ((mt v).mp k)).symm
    · exact (not_not.mp fun a => k ((mt v).mpr a)).symm
  · rintro ⟨t,h,rfl⟩
    refine coordinate_inj T ?_
    rw [flow_at,center_at]
    funext v
    rw [← sub_eq_zero,shift_change hs.le]
    have c : (t.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.1.card_pos.ne'
    have q : square (even t) = (t.card : ℝ)⁻¹ := by
      unfold square even
      simp_rw [ite_pow,zero_pow two_ne_zero]
      rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
      field_simp
    rw [q]
    unfold even
    split_ifs <;> simp

/-- For small parameters the motion is small. -/
theorem flow_near {X : Type*} [MetricSpace X] [CompactSpace X] (T : Triangulation I V X)
    {δ : ℝ} (hδ : 0 < δ) : ∃ s : ℝ, ∃ hs : 0 < s, ∀ x, dist (flow T hs.le x) x < δ := by
  obtain ⟨η,hη,k⟩ := coordinate_control T hδ
  refine ⟨η/2,half_pos hη,fun x => k _ _ fun v => ?_⟩
  rw [flow_at,shift_change (half_pos hη).le,abs_div,abs_of_pos (bottom (half_pos hη).le _),
    div_lt_iff₀ (bottom (half_pos hη).le _),abs_mul,abs_of_pos (half_pos hη),abs_mul]
  have a := coordinate_nonneg T x v
  have b := coordinate_le T x v
  have c := square_nonneg (coordinate T x)
  have d := square_le T x
  have e : |coordinate T x v - square (coordinate T x)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have f : |coordinate T x v| * |coordinate T x v - square (coordinate T x)| ≤ 1 :=
    mul_le_one₀ (by rwa [abs_of_nonneg a]) (abs_nonneg _) e
  have g := mul_nonneg (half_pos hη).le c
  nlinarith

end
end Kinsey.TopologyOfSurfaces.Chapter11.Flowing
