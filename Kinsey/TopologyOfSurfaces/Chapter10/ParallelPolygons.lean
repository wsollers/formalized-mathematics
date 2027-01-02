import Kinsey.TopologyOfSurfaces.Chapter10.PolygonSides
import Kinsey.TopologyOfSurfaces.Chapter10.JordanBoundary

/-! Polygons parallel to a simple closed polygon: every side is moved by the same signed distance.
For small distances the moved polygon misses the old one and runs on one side of it. -/

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Set Metric Complex Topology Filter Rays
noncomputable section
namespace Parallels

/-! ### Two products of plane vectors -/

def dot (a b : ℂ) : ℝ := a.re*b.re+a.im*b.im

lemma cross_add (a b c : ℂ) : cross a (b+c) = cross a b+cross a c := by simp [cross]; ring
lemma cross_sub (a b c : ℂ) : cross a (b-c) = cross a b-cross a c := by simp [cross]; ring
lemma cross_smul (a b : ℂ) (r : ℝ) : cross a (r • b) = r*cross a b := by simp [cross]; ring
lemma cross_self (a : ℂ) : cross a a = 0 := by simp [cross]; ring
lemma cross_swap (a b : ℂ) : cross b a = -cross a b := by simp [cross]; ring
lemma dot_add (a b c : ℂ) : dot a (b+c) = dot a b+dot a c := by simp [dot]; ring
lemma dot_sub (a b c : ℂ) : dot a (b-c) = dot a b-dot a c := by simp [dot]; ring
lemma dot_smul (a b : ℂ) (r : ℝ) : dot a (r • b) = r*dot a b := by simp [dot]; ring

lemma split_unit {d : ℂ} (hd : dot d d = 1) (z : ℂ) : z = dot d z • d + cross d z • (Complex.I*d) := by
  unfold dot at hd
  apply Complex.ext <;> simp [dot,cross]
  · linear_combination -z.re*hd
  · linear_combination -z.im*hd

lemma along_unit {d z : ℂ} (hd : dot d d = 1) (h : cross d z = 0) : z = dot d z • d := by
  have := split_unit hd z
  rwa [h,zero_smul,add_zero] at this

lemma corner_apart {A B W y : ℂ} {δ : ℝ} (hA : dot A A = 1) (hB : dot B B = 1)
    (wA : cross A W = 1) (wB : cross B W = 1) (h0 : δ ≠ 0) (h1 : cross A y = δ)
    (h2 : dot A y ≤ δ*dot A W) (h3 : cross B y = 0) (h4 : 0 ≤ dot B y) : False := by
  have e := along_unit hB h3
  have f : y - δ • W = dot A (y-δ • W) • A :=
    along_unit hA (by rw [cross_sub,cross_smul,wA,h1]; ring)
  have p : dot A (y-δ • W) ≤ 0 := by rw [dot_sub,dot_smul]; linarith
  have g := congrArg (cross A) e
  have k := congrArg (cross B) f
  rw [cross_smul,h1] at g
  rw [cross_smul,cross_sub,cross_smul,wB,h3,cross_swap A B] at k
  generalize dot A (y-δ • W) = a at *
  generalize dot B y = b at *
  generalize cross A B = c at *
  have q : (b-a)*c = 0 := by linear_combination -g-k
  rcases mul_eq_zero.mp q with q|q
  · have : b = 0 := by linarith
    subst this; exact h0 (by rw [g]; ring)
  · exact h0 (by rw [g,q,mul_zero])

/-- A ray leaving a corner off both sides meets one of the two moved sides. -/
lemma corner_entry {A B W u : ℂ} (hA : dot A A = 1) (hB : dot B B = 1) (q : 1+dot A B ≠ 0)
    (wA : cross A W = 1) (wB : cross B W = 1) (h1 : ¬ (cross A u = 0 ∧ dot A u ≤ 0))
    (h2 : ¬ (cross B u = 0 ∧ 0 ≤ dot B u)) :
    (cross A u ≠ 0 ∧ ∀ δ, 0 < δ/cross A u → dot A ((δ/cross A u) • u) ≤ δ*dot A W) ∨
    (cross B u ≠ 0 ∧ ∀ δ, 0 < δ/cross B u → δ*dot B W ≤ dot B ((δ/cross B u) • u)) := by
  by_cases hk : cross A B = 0
  · have e := along_unit hA hk
    have s : dot A B*dot A B = 1 := by
      have := congrArg (dot B) e
      rw [dot_smul,hB] at this
      have c : dot B A = dot A B := by simp [dot]; ring
      rw [c] at this; exact this.symm
    have one : dot A B = 1 := by
      have : (dot A B-1)*(1+dot A B) = 0 := by linear_combination s
      have := (mul_eq_zero.mp this).resolve_right q; linarith
    rw [one,one_smul] at e; subst e
    have a0 : cross B u ≠ 0 := fun h => (le_total (dot B u) 0).elim (fun k => h1 ⟨h,k⟩) fun k => h2 ⟨h,k⟩
    have back (δ : ℝ) : δ = δ/cross B u*cross B u := (div_mul_cancel₀ _ a0).symm
    rcases le_total (dot B u) (cross B u*dot B W) with h|h
    · refine .inl ⟨a0,fun δ hδ => ?_⟩
      rw [dot_smul]; nth_rw 2 [back δ]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hδ.le
    · refine .inr ⟨a0,fun δ hδ => ?_⟩
      rw [dot_smul]; nth_rw 1 [back δ]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hδ.le
  · rcases le_total 0 ((cross B u-cross A u)/cross A B) with g|g
    · have a0 : cross A u ≠ 0 := by
        intro h
        have e := congrArg (cross B) (along_unit hA h)
        rw [cross_smul,cross_swap A B] at e
        rw [h,e] at g
        have : (dot A u*-cross A B-0)/cross A B = -dot A u := by field_simp; ring
        rw [this] at g; exact h1 ⟨h,by linarith⟩
      refine .inl ⟨a0,fun δ hδ => ?_⟩
      have back : δ/cross A u*cross A u = δ := div_mul_cancel₀ _ a0
      generalize δ/cross A u = s at *
      have f : s • u - δ • W = dot A (s • u-δ • W) • A :=
        along_unit hA (by rw [cross_sub,cross_smul,cross_smul,wA]; linarith)
      have k := congrArg (cross B) f
      rw [cross_smul,cross_sub,cross_smul,cross_smul,wB,cross_swap A B] at k
      have val : dot A (s • u-δ • W) = -(s*((cross B u-cross A u)/cross A B)) := by
        field_simp; linear_combination k-back
      rw [dot_sub,dot_smul A W] at val
      have := mul_nonneg hδ.le g; linarith
    · have b0 : cross B u ≠ 0 := by
        intro h
        have e := congrArg (cross A) (along_unit hB h)
        rw [cross_smul] at e
        rw [h,e] at g
        have : (0-dot B u*cross A B)/cross A B = -dot B u := by field_simp; ring
        rw [this] at g; exact h2 ⟨h,by linarith⟩
      refine .inr ⟨b0,fun δ hδ => ?_⟩
      have back : δ/cross B u*cross B u = δ := div_mul_cancel₀ _ b0
      generalize δ/cross B u = s at *
      have f : s • u - δ • W = dot B (s • u-δ • W) • B :=
        along_unit hB (by rw [cross_sub,cross_smul,cross_smul,wB]; linarith)
      have k := congrArg (cross A) f
      rw [cross_smul,cross_sub,cross_smul,cross_smul,wA] at k
      have val : dot B (s • u-δ • W) = -(s*((cross B u-cross A u)/cross A B)) := by
        field_simp; linear_combination -k+back
      rw [dot_sub,dot_smul B W] at val
      have := mul_nonpos_of_nonneg_of_nonpos hδ.le g; linarith

/-! ### Moving the sides -/

variable {n : ℕ} (v : Fin n → ℂ)

/-- One side of the polygon. -/
abbrev side (i : Fin n) : Set ℂ := segment ℝ (v i) (v (finRotate n i))

def len (i : Fin n) : ℝ := ‖v (finRotate n i)-v i‖
def heading (i : Fin n) : ℂ := (len v i)⁻¹ • (v (finRotate n i)-v i)
/-- How a corner moves when both of its sides move to the left by one unit. -/
def drift (i : Fin n) : ℂ :=
  (1+dot (heading v ((finRotate n).symm i)) (heading v i))⁻¹ •
    (Complex.I*(heading v ((finRotate n).symm i)+heading v i))
/-- The polygon with every side moved to the left by `δ`. -/
def shift (δ : ℝ) (i : Fin n) : ℂ := v i+δ • drift v i

lemma shift_zero : shift v 0 = v := by funext i; simp [shift]

variable {v}

lemma len_pos (h : SimplePolygon v) (i) : 0 < len v i := norm_pos_iff.mpr (sub_ne_zero.mpr (h.moves i))

lemma next_corner (h : SimplePolygon v) (i) : v (finRotate n i) = v i+len v i • heading v i := by
  rw [heading,smul_inv_smul₀ (len_pos h i).ne',add_sub_cancel]

lemma heading_unit (h : SimplePolygon v) (i) : dot (heading v i) (heading v i) = 1 := by
  have p := len_pos h i
  have q : dot (v (finRotate n i)-v i) (v (finRotate n i)-v i) = len v i^2 := by
    rw [len,← normSq_eq_norm_sq,normSq_apply]; rfl
  have c (r : ℝ) (a : ℂ) : dot (r • a) (r • a) = r^2*dot a a := by simp [dot]; ring
  rw [heading,c,q]; field_simp

lemma base_side (h : SimplePolygon v) {i} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ len v i) :
    v i+t • heading v i ∈ side v i := by
  rw [side,segment_eq_image']
  refine ⟨t/len v i,⟨by have := len_pos h i; positivity,(div_le_one (len_pos h i)).mpr h1⟩,?_⟩
  simp only [heading,smul_smul]; rfl

lemma not_back (h : SimplePolygon v) (i) : 1+dot (heading v i) (heading v (finRotate n i)) ≠ 0 := by
  intro q
  have hA := heading_unit h i
  have hB := heading_unit h (finRotate n i)
  have pA := len_pos h i
  have pB := len_pos h (finRotate n i)
  have e : heading v (finRotate n i) = -heading v i := by
    unfold dot at q hA hB
    have s : ((heading v i).re+(heading v (finRotate n i)).re)^2+
        ((heading v i).im+(heading v (finRotate n i)).im)^2 = 0 := by linear_combination 2*q+hA+hB
    apply Complex.ext
    · rw [neg_re]; nlinarith [sq_nonneg ((heading v i).re+(heading v (finRotate n i)).re),
        sq_nonneg ((heading v i).im+(heading v (finRotate n i)).im)]
    · rw [neg_im]; nlinarith [sq_nonneg ((heading v i).re+(heading v (finRotate n i)).re),
        sq_nonneg ((heading v i).im+(heading v (finRotate n i)).im)]
  have d0 : heading v i ≠ 0 := by intro k; rw [k] at hA; simp [dot] at hA
  obtain ⟨t,t0,tA,tB⟩ : ∃ t, 0 < t ∧ t < len v i ∧ t < len v (finRotate n i) := by
    obtain ⟨t,a,b⟩ := exists_between (lt_min pA pB); exact ⟨t,a,lt_min_iff.mp b⟩
  have on_ : v (finRotate n i)+t • heading v (finRotate n i) ∈ side v i := by
    have := base_side h (i := i) (t := len v i-t) (by linarith) (by linarith)
    rw [next_corner h i,e]
    convert this using 1
    module
  have ne : i ≠ finRotate n i := fun k => h.moves i (congrArg v k).symm
  rcases h.meet i _ ne ⟨on_,base_side h t0.le tB.le⟩ with k|k
  · rw [next_corner h i,e] at k
    have : (len v i-t) • heading v i = 0 := by
      have e : (len v i-t) • heading v i = v i+len v i • heading v i+t • -heading v i-v i := by module
      rw [e,k,sub_self]
    exact (smul_ne_zero (by linarith) d0) this
  · rw [mem_singleton_iff,e,add_eq_left,smul_neg,neg_eq_zero] at k
    exact smul_ne_zero t0.ne' d0 k

lemma drift_left (h : SimplePolygon v) (i) : cross (heading v i) (drift v (finRotate n i)) = 1 := by
  have q := not_back h i
  have c (a b : ℂ) : cross a (Complex.I*(a+b)) = dot a a+dot a b := by simp [cross,dot]; ring
  rw [drift,Equiv.symm_apply_apply,cross_smul,c,heading_unit h,inv_mul_cancel₀ q]

lemma drift_right (h : SimplePolygon v) (i) : cross (heading v i) (drift v i) = 1 := by
  obtain ⟨j,rfl⟩ := (finRotate n).surjective i
  have q := not_back h j
  have c (a b : ℂ) : cross b (Complex.I*(a+b)) = dot b b+dot a b := by simp [cross,dot]; ring
  rw [drift,Equiv.symm_apply_apply,cross_smul,c,heading_unit h,inv_mul_cancel₀ q]

/-- The length of a moved side. -/
def reachOf (v : Fin n → ℂ) (δ : ℝ) (i : Fin n) : ℝ :=
  len v i+δ*(dot (heading v i) (drift v (finRotate n i))-dot (heading v i) (drift v i))

lemma shift_next (h : SimplePolygon v) (δ i) :
    shift v δ (finRotate n i) = shift v δ i+reachOf v δ i • heading v i := by
  have e := along_unit (z := drift v (finRotate n i)-drift v i) (heading_unit h i)
    (by rw [cross_sub,drift_left h,drift_right h,sub_self])
  rw [dot_sub] at e
  have e : drift v (finRotate n i) = drift v i+
      (dot (heading v i) (drift v (finRotate n i))-dot (heading v i) (drift v i)) • heading v i := by
    rw [← e]; abel
  unfold shift reachOf
  rw [next_corner h i]
  nth_rw 1 [e]
  module

lemma on_side (h : SimplePolygon v) {δ : ℝ} {i} (pos : 0 < reachOf v δ i) {z : ℂ} :
    z ∈ side (shift v δ) i ↔ cross (heading v i) (z-v i) = δ ∧
      δ*dot (heading v i) (drift v i) ≤ dot (heading v i) (z-v i) ∧
      dot (heading v i) (z-v i) ≤ len v i+δ*dot (heading v i) (drift v (finRotate n i)) := by
  have u := heading_unit h i
  rw [side,segment_eq_image',shift_next h]
  simp only [add_sub_cancel_left,mem_image]
  constructor
  · rintro ⟨t,⟨t0,t1⟩,rfl⟩
    have e : shift v δ i+t • reachOf v δ i • heading v i-v i =
        δ • drift v i+(t*reachOf v δ i) • heading v i := by unfold shift; module
    rw [e,cross_add,cross_smul,cross_smul,drift_right h,cross_self,dot_add,dot_smul,dot_smul,u]
    have a := mul_nonneg t0 pos.le
    have b := mul_le_mul_of_nonneg_right t1 pos.le
    refine ⟨by ring,by linarith,?_⟩
    have : reachOf v δ i = len v i+δ*(dot (heading v i) (drift v (finRotate n i))-
      dot (heading v i) (drift v i)) := rfl
    nlinarith
  · rintro ⟨a,b,c⟩
    refine ⟨(dot (heading v i) (z-v i)-δ*dot (heading v i) (drift v i))/reachOf v δ i,
      ⟨div_nonneg (by linarith) pos.le,(div_le_one pos).mpr (by unfold reachOf; linarith)⟩,?_⟩
    have e := along_unit (z := z-v i-δ • drift v i) u
      (by rw [cross_sub,cross_smul,drift_right h,a]; ring)
    rw [dot_sub,dot_smul] at e
    rw [smul_smul,div_mul_cancel₀ _ pos.ne',← e]
    unfold shift; module

lemma reach_pos (h : SimplePolygon v) : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ i, 0 < reachOf v δ i := by
  refine eventually_all.mpr fun i => ?_
  have c : Continuous fun δ => reachOf v δ i := by unfold reachOf; fun_prop
  refine c.continuousAt.eventually_const_lt ?_
  simpa [reachOf] using len_pos h i

lemma on_base (h : SimplePolygon v) {i} {z : ℂ} :
    z ∈ side v i ↔ cross (heading v i) (z-v i) = 0 ∧ 0 ≤ dot (heading v i) (z-v i) ∧
      dot (heading v i) (z-v i) ≤ len v i := by
  have := on_side h (δ := 0) (i := i) (z := z) (by simpa [reachOf] using len_pos h i)
  simpa [shift_zero] using this

/-! ### The moved polygon misses the old one -/

lemma corner_index (h : SimplePolygon v) {i j} (hj : v j ∈ side v i) : j = i ∨ j = finRotate n i := by
  by_cases e : i = j
  · exact .inl e.symm
  · rcases h.meet i j e ⟨hj,left_mem_segment ℝ _ _⟩ with k|k
    · exact .inl (h.corners k)
    · exact .inr (h.corners k)

lemma sides_apart (h : SimplePolygon v) {i j} (ne : i ≠ j) (a : j ≠ finRotate n i) (b : i ≠ finRotate n j) :
    Disjoint (side v i) (side v j) := by
  refine disjoint_left.mpr fun z hi hj => ?_
  rcases h.meet i j ne ⟨hi,hj⟩ with rfl|k
  · rcases corner_index h hj with k|k
    exacts [ne k,b k]
  · rw [mem_singleton_iff] at k
    subst k
    rcases corner_index h hj with k|k
    · exact a k.symm
    · exact ne ((finRotate n).injective k)

lemma side_compact (w : Fin n → ℂ) (i) : IsCompact (side w i) := by
  rw [side,segment_eq_image']; exact isCompact_Icc.image (by fun_prop)

lemma misses (h : SimplePolygon v) :
    ∀ᶠ δ in 𝓝 (0:ℝ), δ ≠ 0 → Disjoint (trace (shift v δ)) (trace v) := by
  have far : ∀ i j, Disjoint (side v i) (side v j) →
      ∀ᶠ δ in 𝓝 (0:ℝ), Disjoint (side (shift v δ) i) (side v j) := by
    intro i j d
    have op : IsOpen (side v j)ᶜ := (side_compact v j).isClosed.isOpen_compl
    let f (p : ℝ × ℝ) : ℂ := shift v p.1 i+p.2 • (shift v p.1 (finRotate n i)-shift v p.1 i)
    have cf : Continuous f := by unfold f shift; fun_prop
    have k := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0:ℝ)) (K := Icc (0:ℝ) 1)
      (P := fun δ t => f (δ,t) ∈ (side v j)ᶜ) fun t ht => by
        refine cf.continuousAt.preimage_mem_nhds (op.mem_nhds fun m => ?_)
        refine disjoint_left.mp d ?_ m
        unfold f; rw [shift_zero,side,segment_eq_image']
        exact ⟨t,ht,rfl⟩
    filter_upwards [k] with δ hδ
    refine disjoint_left.mpr fun z hz hj => ?_
    rw [side,segment_eq_image'] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    exact hδ t ht hj
  have all : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ i j, Disjoint (side v i) (side v j) →
      Disjoint (side (shift v δ) i) (side v j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases d : Disjoint (side v i) (side v j)
    · filter_upwards [far i j d] with δ k _ using k
    · exact .of_forall fun _ k => (d k).elim
  filter_upwards [all,reach_pos h] with δ hδ pos n0
  refine disjoint_left.mpr fun z hz hv => ?_
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp hv
  obtain ⟨i1,i2,i3⟩ := (on_side h (pos i)).mp hi
  obtain ⟨j1,j2,j3⟩ := (on_base h).mp hj
  by_cases e : i = j
  · subst e; exact n0 (i1.symm.trans j1)
  by_cases a : j = finRotate n i
  · subst a
    have s : z-v i = len v i • heading v i+(z-v (finRotate n i)) := by rw [next_corner h i]; abel
    rw [s,cross_add,cross_smul,cross_self] at i1
    rw [s,dot_add,dot_smul,heading_unit h] at i3
    exact corner_apart (heading_unit h i) (heading_unit h _) (drift_left h i) (drift_right h _) n0
      (by linarith) (by linarith) j1 j2
  by_cases b : i = finRotate n j
  · subst b
    have s : z-v j = len v j • heading v j+(z-v (finRotate n j)) := by rw [next_corner h j]; abel
    rw [s,cross_add,cross_smul,cross_self] at j1
    rw [s,dot_add,dot_smul,heading_unit h] at j3
    have cn (a b : ℂ) : cross (-a) b = -cross a b := by simp [cross]; ring
    have cm (a b : ℂ) : cross a (-b) = -cross a b := by simp [cross]; ring
    have dn (a b : ℂ) : dot (-a) b = -dot a b := by simp [dot]; ring
    have dm (a b : ℂ) : dot a (-b) = -dot a b := by simp [dot]; ring
    refine corner_apart (A := -heading v (finRotate n j)) (B := -heading v j)
      (W := -drift v (finRotate n j)) (y := z-v (finRotate n j)) (δ := -δ) ?_ ?_ ?_ ?_ (neg_ne_zero.mpr n0) ?_ ?_ ?_ ?_
    · rw [dn,dm,neg_neg,heading_unit h]
    · rw [dn,dm,neg_neg,heading_unit h]
    · rw [cn,cm,neg_neg,drift_right h]
    · rw [cn,cm,neg_neg,drift_left h]
    · rw [cn,i1]
    · rw [dn,dn,dm]; linarith
    · rw [cn]; linarith
    · rw [dn]; linarith
  exact disjoint_left.mp (hδ i j (sides_apart h e a b)) hi hj

end Parallels
end
end Kinsey.TopologyOfSurfaces.Chapter10
