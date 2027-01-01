import Kinsey.TopologyOfSurfaces.Chapter08.Homotopy
import Kinsey.TopologyOfSurfaces.Chapter11.Octahedra
import Kinsey.TopologyOfSurfaces.Chapter11.Sphere

/-! The round sphere triangulated as a cross-polytope, and its top simplicial
homology. The coordinates of a point, divided by the sum of their absolute
values, are its barycentric coordinates in the face with the same signs. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter06 Chapter07 Chapter08 Octahedra Metric
noncomputable section

variable {n : ℕ}

def part : Bool → ℝ → ℝ
  | true, r => max r 0
  | false, r => max (-r) 0

lemma part_nonneg (b : Bool) (r : ℝ) : 0 ≤ part b r := by cases b <;> exact le_max_right _ _

lemma part_sum (r : ℝ) : part true r + part false r = |r| := by
  rcases le_total 0 r with h | h
  · simp [part,h,abs_of_nonneg]
  · simp [part,h,abs_of_nonpos]

lemma part_diff (r : ℝ) : part true r - part false r = r := by
  rcases le_total 0 r with h | h <;> simp [part,h]

lemma part_mul (b : Bool) {c : ℝ} (hc : 0 ≤ c) (r : ℝ) : part b (c*r) = c * part b r := by
  cases b
  · simp only [part]
    rw [mul_max_of_nonneg _ _ hc,mul_zero,mul_neg]
  · simp only [part]
    rw [mul_max_of_nonneg _ _ hc,mul_zero]

lemma part_neg (b : Bool) (r : ℝ) : part b (-r) = part (!b) r := by cases b <;> simp [part]

lemma part_of (b : Bool) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r = 0 ∨ s = 0) :
    part b (r-s) = if b then r else s := by
  rcases h with rfl | rfl <;> cases b <;> simp [part,hr,hs]

lemma part_cont (b : Bool) : Continuous (part b) := by
  cases b
  · exact continuous_neg.max continuous_const
  · exact continuous_id.max continuous_const

def taxi (p : Fin (n+1) → ℝ) : ℝ := ∑ i, |p i|

lemma taxi_pos {p : Point (n+1)} (h : p ≠ 0) : 0 < taxi p := by
  have some : ∃ i, p i ≠ 0 := by
    by_contra! z
    exact h (by ext i; exact z i)
  obtain ⟨i,hi⟩ := some
  exact (abs_pos.mpr hi).trans_le
    (Finset.single_le_sum (f := fun i => |p i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

lemma sphere_ne (x : Sphere n) : x.val ≠ 0 := by
  intro h
  have := Chapter10.unit x
  rw [h,norm_zero] at this
  exact zero_ne_one this

lemma taxi_smul {c : ℝ} (hc : 0 ≤ c) (p : Point (n+1)) : taxi (c • p) = c * taxi p := by
  simp only [taxi,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hc,Finset.mul_sum]

def share (p : Point (n+1)) (v : Fin (n+1) × Bool) : ℝ := part v.2 (p v.1) / taxi p

lemma share_smul {c : ℝ} (hc : 0 < c) (p : Point (n+1)) : share (c • p) = share p := by
  funext v
  rw [share,share,taxi_smul hc.le,PiLp.smul_apply,smul_eq_mul,part_mul _ hc.le,
    mul_div_mul_left _ _ hc.ne']

lemma share_total {p : Point (n+1)} (h : p ≠ 0) : ∑ v, share p v = 1 := by
  simp only [share]
  rw [← Finset.sum_div,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,part_sum]
  exact div_self (taxi_pos h).ne'

def direct (p : Point (n+1)) (h : p ≠ 0) : Sphere n :=
  ⟨‖p‖⁻¹ • p,by
    rw [mem_sphere,dist_zero_right,norm_smul,norm_inv,norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

lemma direct_share (p : Point (n+1)) (h : p ≠ 0) : share (direct p h).val = share p :=
  share_smul (inv_pos.mpr (norm_pos_iff.mpr h)) p

lemma share_inj (x y : Sphere n) (h : share x.val = share y.val) : x = y := by
  have tx := taxi_pos (sphere_ne x)
  have ty := taxi_pos (sphere_ne y)
  have c (i : Fin (n+1)) : x.val i = (taxi x.val / taxi y.val) * y.val i := by
    have a := congrFun h (i,true)
    have b := congrFun h (i,false)
    have d : x.val i / taxi x.val = y.val i / taxi y.val := by
      rw [← part_diff (x.val i),← part_diff (y.val i),sub_div,sub_div]
      exact congrArg₂ (· - ·) a b
    field_simp at d ⊢
    linarith
  have e : x.val = (taxi x.val / taxi y.val) • y.val := by
    ext i
    exact c i
  have one : taxi x.val / taxi y.val = 1 := by
    have k := congrArg norm e
    rwa [norm_smul,Chapter10.unit,Chapter10.unit,mul_one,
      Real.norm_of_nonneg (div_pos tx ty).le,eq_comm] at k
  rw [one,one_smul] at e
  exact Subtype.ext e

lemma share_fill (x : Sphere n) (a : Fin (n+1) × Bool → ℝ) (nn : ∀ v, 0 ≤ a v)
    (one : ∑ v, a v = 1) (sub : ∀ v, 0 < a v → 0 < share x.val v) :
    ∃ y : Sphere n, share y.val = a := by
  have apart (i) : a (i,true) = 0 ∨ a (i,false) = 0 := by
    by_contra! h
    have p := sub _ ((nn (i,true)).lt_of_ne' h.1)
    have q := sub _ ((nn (i,false)).lt_of_ne' h.2)
    have t := taxi_pos (sphere_ne x)
    have p' : 0 < part true (x.val i) := (div_pos_iff_of_pos_right t).mp p
    have q' : 0 < part false (x.val i) := (div_pos_iff_of_pos_right t).mp q
    simp only [part,lt_max_iff,lt_irrefl,or_false] at p' q'
    linarith
  let p : Point (n+1) := WithLp.toLp 2 fun i => a (i,true) - a (i,false)
  have each (i : Fin (n+1)) (b : Bool) : part b (p i) = a (i,b) := by
    change part b (a (i,true) - a (i,false)) = _
    rw [part_of b (nn _) (nn _) (apart i)]
    cases b <;> rfl
  have mass : taxi p = 1 := by
    rw [← one,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool,← each i true,← each i false,part_sum]
  have ne : p ≠ 0 := by
    intro h
    rw [h] at mass
    simp [taxi] at mass
  refine ⟨direct p ne,?_⟩
  rw [direct_share]
  funext v
  rw [share,mass,div_one,each]

def corner (s : Fin (n+1) → Bool) : Point (n+1) :=
  WithLp.toLp 2 fun i => if s i then 1 else -1

lemma corner_ne (s : Fin (n+1) → Bool) : corner s ≠ 0 := by
  intro h
  have := congrArg (fun p : Point (n+1) => p 0) h
  change (if s 0 then (1 : ℝ) else -1) = 0 at this
  split at this <;> norm_num at this

lemma corner_share (s : Fin (n+1) → Bool) (i : Fin (n+1)) : 0 < share (corner s) (i,s i) := by
  refine div_pos ?_ (taxi_pos (corner_ne s))
  change 0 < part (s i) (if s i then 1 else -1)
  cases s i
  · exact lt_max_of_lt_left (by norm_num)
  · exact lt_max_of_lt_left (by norm_num)

@[reducible] def octahedron (n : ℕ) : Frame (Sphere n) where
  V := Fin (n+1) × Bool
  w x := share x.val
  cont v := by
    refine Continuous.div ((part_cont v.2).comp (by fun_prop)) ?_
      fun x => (taxi_pos (sphere_ne x)).ne'
    unfold taxi
    fun_prop
  inj x y h := share_inj x y h
  nn x v := div_nonneg (part_nonneg _ _) (taxi_pos (sphere_ne x)).le
  total x := share_total (sphere_ne x)
  used v := ⟨direct _ (corner_ne fun _ => v.2),by
    rw [direct_share]; exact corner_share (fun _ => v.2) v.1⟩
  fill := share_fill

lemma in_face (x : Sphere n) (v : Fin (n+1) × Bool) :
    v ∈ (octahedron n).support.face x ↔ 0 < part v.2 (x.val v.1) := by
  change v ∈ (↑((octahedron n).active x) : Set (octahedron n).V) ↔ _
  rw [Finset.mem_coe,Frame.mem_active]
  exact div_pos_iff_of_pos_right (taxi_pos (sphere_ne x))

lemma face_apart (x : Sphere n) (i : Fin (n+1)) (h : (i,true) ∈ (octahedron n).support.face x) :
    (i,false) ∉ (octahedron n).support.face x := by
  rw [in_face] at h ⊢
  simp only [part,lt_max_iff,lt_irrefl,or_false] at h ⊢
  linarith

abbrev allAxes (n : ℕ) := List.finRange (n+1)

theorem top_chains (n : ℕ) : supported (octahedron n).support n = faces (allAxes n) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,len,⟨x,hx⟩,rfl⟩
    exact word_faces List.mem_finRange (len.trans List.length_finRange.symm)
      fun i a b => face_apart x i (hx _ a) (hx _ b)
  · apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    refine Submodule.subset_span ⟨_,by rw [List.length_map,List.length_finRange],⟨direct _ (corner_ne s),?_⟩,rfl⟩
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    change (i,s i) ∈ (↑((octahedron n).active (direct _ (corner_ne s))) : Set (octahedron n).V)
    rw [Finset.mem_coe,Frame.mem_active]
    change 0 < share (direct _ (corner_ne s)).val (i,s i)
    rw [direct_share]
    exact corner_share s i

theorem no_higher (n : ℕ) {z : Alternating (Fin (n+1) × Bool)}
    (h : z ∈ supported (octahedron n).support (n+1)) : z = 0 := by
  have sub : supported (octahedron n).support (n+1) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,len,⟨x,hx⟩,rfl⟩
    apply p160_l02
    intro hn
    have one : (t.map Prod.fst).Nodup := by
      refine hn.map_on ?_
      rintro ⟨i,a⟩ ha ⟨j,b⟩ hb (rfl : i = j)
      cases a <;> cases b
      · rfl
      · exact (face_apart x i (hx _ hb) (hx _ ha)).elim
      · exact (face_apart x i (hx _ ha) (hx _ hb)).elim
      · rfl
    have := one.length_le_card
    rw [List.length_map,len,Fintype.card_fin] at this
    omega
  exact sub h

variable (m : ℕ)

def topCycle : LinearMap.ker ((simplices (octahedron (m+1)).support).window (m+1)).d :=
  ⟨⟨shell (allAxes (m+1)),(top_chains (m+1)).ge (shell_faces (List.nodup_finRange _))⟩,
    Subtype.ext (shell_cycle _)⟩

def topClass : H (octahedron (m+1)).support (m+1) :=
  cls ((simplices (octahedron (m+1)).support).window (m+1)) (topCycle m)

theorem topClass_spans (z : H (octahedron (m+1)).support (m+1)) :
    ∃ c : ℤ, c • topClass m = z := by
  obtain ⟨u,rfl⟩ := (relations ((simplices (octahedron (m+1)).support).window (m+1)).d
    ((simplices (octahedron (m+1)).support).window (m+1)).b).mkQ_surjective z
  have cycle : diff _ (u.val : supported (octahedron (m+1)).support (m+1)).val = 0 :=
    congrArg Subtype.val u.property
  obtain ⟨c,hc⟩ := shell_unique (List.nodup_finRange _)
    ((top_chains (m+1)).le (u.val : supported (octahedron (m+1)).support (m+1)).property) cycle
  refine ⟨c,?_⟩
  have e : u = c • topCycle m := Subtype.ext (Subtype.ext hc)
  rw [e]
  exact (map_smul (relations _ _).mkQ c (topCycle m)).symm

theorem topClass_free {c : ℤ} (h : c • topClass m = 0) : c = 0 := by
  have k : (relations ((simplices (octahedron (m+1)).support).window (m+1)).d
      ((simplices (octahedron (m+1)).support).window (m+1)).b).mkQ (c • topCycle m) = 0 :=
    (map_smul _ c (topCycle m)).trans h
  obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp k
  have zero : b = 0 := Subtype.ext (no_higher (m+1)
    (b : supported (octahedron (m+1)).support (m+1+1)).property)
  rw [zero,map_zero] at hb
  have flat : c • shell (allAxes (m+1)) = 0 := (congrArg Subtype.val hb).symm
  exact shell_free (List.nodup_finRange _) flat

/-- Counting copies of the octahedral cycle. -/
def topCount : ℤ ≃ₗ[ℤ] H (octahedron (m+1)).support (m+1) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ (topClass m))
    ⟨(injective_iff_map_eq_zero _).mpr fun c h => topClass_free m h,topClass_spans m⟩

theorem reflect_top (i : Fin (m+1+1)) :
    induced (octahedron (m+1)) (octahedron (m+1)) (reflect {i}).continuous (m+1) (topClass m) =
      -topClass m := by
  have p : Approx (octahedron (m+1)) (octahedron (m+1)) (reflect {i}) 0 (mirror i) := by
    refine p184_l22 (reflect {i}).continuous fun v => ?_
    rintro _ ⟨x,hx,rfl⟩
    have hp := (in_face x v).mp hx
    refine (in_face (reflect {i} x) (mirror i v)).mpr ?_
    rw [p232_l17]
    change Fin (m+1+1) × Bool at v
    by_cases h : v.1 = i
    · simpa [mirror,h,part_neg] using hp
    · simpa [mirror,h] using hp
  rw [via p]
  have e : (simplicialArrow p.2.1 (m+1)).cycles (topCycle m) = -topCycle m := by
    refine Subtype.ext (Subtype.ext ?_)
    change push (mirror i) (shell (allAxes (m+1))) = -shell (allAxes (m+1))
    rw [mirror_shell i (List.nodup_finRange _),if_pos (List.mem_finRange i)]
  change cls ((simplices (octahedron (m+1)).support).window (m+1))
    ((simplicialArrow p.2.1 (m+1)).cycles (topCycle m)) = _
  rw [e]
  exact map_neg (relations _ _).mkQ (topCycle m)

end
end Kinsey.TopologyOfSurfaces.Chapter11
