import Kinsey.TopologyOfSurfaces.Chapter04.Moves
import Kinsey.TopologyOfSurfaces.Chapter04.Capping

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03 Set Topology Function Metric
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

def Box : Set ℂ := Icc (0:ℝ) 1 ×ℂ Icc (0:ℝ) 1

lemma box_convex : Convex ℝ Box := by
  have : Box = Complex.re ⁻¹' Icc (0:ℝ) 1 ∩ Complex.im ⁻¹' Icc (0:ℝ) 1 := rfl
  rw [this]
  exact ((convex_Icc (0:ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Icc (0:ℝ) 1).linear_preimage Complex.imLm)

lemma box_compact : IsCompact Box := isCompact_Icc.reProdIm isCompact_Icc

lemma box_frontier {z : ℂ} : z ∈ frontier Box ↔
    (z.re ∈ Icc (0:ℝ) 1 ∧ (z.im = 0 ∨ z.im = 1)) ∨ ((z.re = 0 ∨ z.re = 1) ∧ z.im ∈ Icc (0:ℝ) 1) := by
  rw [Box,Complex.frontier_reProdIm,isClosed_Icc.closure_eq,frontier_Icc zero_le_one]
  simp [Complex.mem_reProdIm]

/-- Once around the box, with the bottom edge covered at speed `1/m`. -/
def track (m : ℕ) (x : ℝ) : ℂ :=
  if x ≤ m then ⟨x/m,0⟩ else if x ≤ m+1 then ⟨1,x-m⟩ else
    if x ≤ m+2 then ⟨m+2-x,1⟩ else ⟨0,m+3-x⟩

open Classical in
def odometer (m : ℕ) (z : ℂ) : ℝ :=
  if z.im = 0 then m*z.re else if z.re = 1 then m+z.im else
    if z.im = 1 then m+2-z.re else m+3-z.im

lemma track_cont {m : ℕ} (hm : 0 < m) : Continuous (track m) := by
  have pm : (m:ℝ) ≠ 0 := by positivity
  have pair {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun x => (⟨f x,g x⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  refine Continuous.if_le (pair (by fun_prop) (by fun_prop)) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (pair (by fun_prop) (by fun_prop)) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le (pair (by fun_prop) (by fun_prop)) (pair (by fun_prop) (by fun_prop))
        continuous_id continuous_const ?_
      intro x hx
      change x = _ at hx
      subst hx
      apply Complex.ext <;> ring
    · intro x hx
      change x = _ at hx
      subst hx
      rw [if_pos (by linarith)]
      apply Complex.ext <;> ring
  · intro x hx
    change x = _ at hx
    subst hx
    rw [if_pos (by linarith)]
    apply Complex.ext
    · exact div_self pm
    · ring

lemma odometer_track {m : ℕ} (hm : 0 < m) {x : ℝ} (hi : x < m+3) :
    odometer m (track m x) = x := by
  have pm : (0:ℝ) < m := by positivity
  rw [track]
  split_ifs with h1 h2 h3
  · change (if (0:ℝ)=0 then _ else _) = _
    rw [if_pos rfl]
    change m*(x/m) = x
    exact mul_div_cancel₀ _ pm.ne'
  · change (if x-m=0 then _ else if (1:ℝ)=1 then (m:ℝ)+(x-m) else _) = _
    rw [if_neg (by linarith),if_pos rfl]
    ring
  · change (if (1:ℝ)=0 then _ else if m+2-x=1 then _ else if (1:ℝ)=1 then m+2-(m+2-x) else _) = _
    rw [if_neg one_ne_zero,if_neg (by linarith),if_pos rfl]
    ring
  · change (if m+3-x=0 then _ else if (0:ℝ)=1 then _ else if m+3-x=1 then _ else
      m+3-(m+3-x)) = _
    rw [if_neg (by linarith),if_neg zero_ne_one,if_neg (by linarith)]
    ring

lemma track_mem {m : ℕ} (hm : 0 < m) {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ m+3) :
    track m x ∈ frontier Box := by
  have pm : (0:ℝ) < m := by positivity
  rw [box_frontier,track]
  split_ifs with h1 h2 h3
  · exact .inl ⟨⟨div_nonneg lo pm.le,(div_le_one pm).mpr h1⟩,.inl rfl⟩
  · exact .inr ⟨.inr rfl,by constructor <;> simp <;> linarith⟩
  · exact .inl ⟨by constructor <;> simp <;> linarith,.inr rfl⟩
  · exact .inr ⟨.inl rfl,by constructor <;> simp <;> linarith⟩

lemma track_onto {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ∈ frontier Box) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ m+3 ∧ track m x = z := by
  have pm : (0:ℝ) < m := by positivity
  rcases box_frontier.mp hz with ⟨⟨a,b⟩,h | h⟩ | ⟨h | h,⟨a,b⟩⟩
  · refine ⟨m*z.re,by positivity,by nlinarith,?_⟩
    rw [track,if_pos (by nlinarith)]
    exact Complex.ext (mul_div_cancel_left₀ _ pm.ne') h.symm
  · rcases eq_or_lt_of_le b with b | b
    · refine ⟨m+1,by linarith,by linarith,?_⟩
      rw [track,if_neg (by linarith),if_pos le_rfl]
      exact Complex.ext b.symm (by change (m:ℝ)+1-m = _; rw [h]; ring)
    · refine ⟨m+2-z.re,by linarith,by linarith,?_⟩
      rw [track,if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
      exact Complex.ext (by change (m:ℝ)+2-(m+2-z.re) = _; ring) h.symm
  · rcases eq_or_lt_of_le b with b | b
    · refine ⟨m+2,by linarith,by linarith,?_⟩
      rw [track,if_neg (by linarith),if_neg (by linarith),if_pos le_rfl]
      exact Complex.ext (by change (m:ℝ)+2-(m+2) = _; rw [h]; ring) b.symm
    · refine ⟨m+3-z.im,by linarith,by linarith,?_⟩
      rw [track,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith)]
      exact Complex.ext h.symm (by change (m:ℝ)+3-(m+3-z.im) = _; ring)
  · rcases eq_or_lt_of_le a with a | a
    · refine ⟨m,by linarith,by linarith,?_⟩
      rw [track,if_pos le_rfl]
      exact Complex.ext (by rw [h]; exact div_self pm.ne') a
    · refine ⟨m+z.im,by linarith,by linarith,?_⟩
      rw [track,if_neg (by linarith),if_pos (by linarith)]
      exact Complex.ext h.symm (by change (m:ℝ)+z.im-m = _; ring)

/-- The box as a polygon with `m` sides on the bottom and one on each other edge. -/
lemma boxCell {m : ℕ} (hm : 0 < m) :
    ∃ u : C(D,ℂ), Injective u ∧ range u = Box ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ m+3 → u (post (m+3) x) = track m x := by
  have pm : (0:ℝ) < m := by positivity
  have hN : 0 < m+3 := by omega
  have cast : ((m+3 : ℕ) : ℝ) = m+3 := by push_cast; rfl
  have t0 : track m 0 = 0 := by rw [track,if_pos pm.le,zero_div]; rfl
  have t1 : track m (m+3) = 0 := by
    rw [track,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith),sub_self]; rfl
  obtain ⟨γ,hγ⟩ := weave hN (track m) (track_cont hm) (by rw [cast,t0,t1])
  rw [cast] at hγ
  have place (z : Circle) : ∃ x : ℝ, 0 ≤ x ∧ x < m+3 ∧ z = Wrap (x / (m+3)) := by
    obtain ⟨x,x0,x1,hx⟩ := rim_position hN z
    rw [cast] at x1
    have hx := (rim_inj hx).symm
    rw [cast] at hx
    rcases x1.lt_or_eq with h | rfl
    · exact ⟨x,x0,h,hx⟩
    · refine ⟨0,le_rfl,by linarith,hx.trans ?_⟩
      rw [div_self (by linarith),zero_div]
      exact p057_l18.2.2.2.1.trans p057_l18.1.symm
  have inj : Injective γ := by
    intro z w h
    obtain ⟨x,x0,x1,rfl⟩ := place z
    obtain ⟨y,y0,y1,rfl⟩ := place w
    rw [hγ x x0 x1.le,hγ y y0 y1.le] at h
    rw [← odometer_track hm x1,h,odometer_track hm y1]
  have onto : range γ = frontier Box := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨x,x0,x1,rfl⟩ := place w
      rw [hγ x x0 x1.le]
      exact track_mem hm x0 x1.le
    · intro hz
      obtain ⟨x,x0,x1,rfl⟩ := track_onto hm hz
      exact ⟨_,hγ x x0 x1⟩
  obtain ⟨u,ui,ur,ue⟩ := cell box_convex box_compact (c := ⟨1/2,1/2⟩) (by
    rw [Box,Complex.interior_reProdIm,interior_Icc]
    constructor <;> constructor <;> norm_num) γ inj onto
  refine ⟨u,ui,ur,fun x lo hi => ?_⟩
  rw [post,ue,cast]
  exact hγ x lo hi

/-- A polygon with three extra sides wrapped onto an annulus: the first and last of the
three run together along a slit, and the middle one runs around the inner circle. -/
theorem annular {m : ℕ} (hm : 0 < m) :
    ∃ α : C(D,D), (∀ u, 1/2 ≤ ‖(α u).val‖) ∧
      (∀ z : D, 1/2 ≤ ‖z.val‖ → z ∈ range α) ∧
      (∀ u v, α u = α v → u = v ∨ ∃ t,
        (u = side (m+3) m t ∧ v = side (m+3) (m+2) (unitInterval.symm t)) ∨
        (v = side (m+3) m t ∧ u = side (m+3) (m+2) (unitInterval.symm t))) ∧
      (∀ t, α (side (m+3) m t) = α (side (m+3) (m+2) (unitInterval.symm t))) ∧
      (∀ i < m, ∀ t, α (side (m+3) i t) = side m i t) ∧
      (∀ t : I, α (side (m+3) (m+1) t) = halfDisc (Chapter01.rim (Wrap (-t.val)))) := by
  have pm : (0:ℝ) < m := by positivity
  obtain ⟨b,bi,br,be⟩ := boxCell hm
  have mb (u) : b u ∈ Box := br.subset (mem_range_self u)
  let f (z : ℂ) : ℂ := ((1-z.im/2 : ℝ) : ℂ) * ((Wrap z.re : Circle) : ℂ)
  have cf : Continuous f := by
    have h1 : Continuous fun z : ℂ => ((Wrap z.re : Circle) : ℂ) :=
      (continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)).comp
        (wrap_cont.comp Complex.continuous_re)
    exact (Complex.continuous_ofReal.comp (by fun_prop)).mul h1
  have nf {z : ℂ} (hz : z ∈ Box) : ‖f z‖ = 1-z.im/2 := by
    have := hz.2.2
    change z.im ≤ 1 at this
    rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  have inside (u) : f (b u) ∈ closedBall (0:ℂ) 1 := by
    have := (mb u).2.1
    change 0 ≤ (b u).im at this
    rw [mem_closedBall_zero_iff,nf (mb u)]
    linarith
  let α : C(D,D) := ⟨fun u => ⟨f (b u),inside u⟩,(cf.comp b.continuous).subtype_mk inside⟩
  have at0 (t : I) : b (side (m+3) m t) = ⟨1,t.val⟩ := by
    have t0 := t.property.1
    have t1 := t.property.2
    rw [side,be _ (by linarith) (by linarith)]
    rcases t0.eq_or_lt with h | h
    · rw [track,if_pos (by linarith),← h,add_zero,div_self pm.ne']
    · rw [track,if_neg (by linarith),if_pos (by linarith),add_sub_cancel_left]
  have at2 (t : I) : b (side (m+3) (m+2) t) = ⟨0,(unitInterval.symm t).val⟩ := by
    have t0 := t.property.1
    have t1 := t.property.2
    rw [side,Nat.cast_add,Nat.cast_ofNat,be _ (by linarith) (by linarith),unitInterval.coe_symm_eq]
    rcases t0.eq_or_lt with h | h
    · rw [track,if_neg (by linarith),if_neg (by linarith),if_pos (by linarith),← h]
      apply Complex.ext <;> ring
    · rw [track,if_neg (by linarith),if_neg (by linarith),if_neg (by linarith)]
      apply Complex.ext <;> ring
  have at1 (t : I) : b (side (m+3) (m+1) t) = ⟨1-t.val,1⟩ := by
    have t0 := t.property.1
    have t1 := t.property.2
    rw [side,Nat.cast_add,Nat.cast_one,be _ (by linarith) (by linarith)]
    rcases t0.eq_or_lt with h | h
    · rw [track,if_neg (by linarith),if_pos (by linarith),← h]
      apply Complex.ext <;> ring
    · rw [track,if_neg (by linarith),if_neg (by linarith),if_pos (by linarith)]
      apply Complex.ext <;> ring
  have pair (t : I) : α (side (m+3) m t) = α (side (m+3) (m+2) (unitInterval.symm t)) := by
    apply Subtype.ext
    change f _ = f _
    rw [at0,at2,unitInterval.symm_symm]
    change _ * ((Wrap 1 : Circle) : ℂ) = _ * ((Wrap 0 : Circle) : ℂ)
    rw [p057_l18.1,p057_l18.2.2.2.1]
  have close {u v : D} (hi : (b u).im = (b v).im) (h1 : (b u).re = 1) (h0 : (b v).re = 0) :
      ∃ t, u = side (m+3) m t ∧ v = side (m+3) (m+2) (unitInterval.symm t) := by
    let t : I := ⟨(b u).im,(mb u).2⟩
    refine ⟨t,bi ?_,bi ?_⟩
    · rw [at0]; exact Complex.ext h1 rfl
    · rw [at2,unitInterval.symm_symm]; exact Complex.ext h0 hi.symm
  refine ⟨α,?_,?_,?_,pair,?_,?_⟩
  · intro u
    have := (mb u).2.2
    change (b u).im ≤ 1 at this
    change 1/2 ≤ ‖f (b u)‖
    rw [nf (mb u)]
    linarith
  · intro z hz
    have z1 := mem_closedBall_zero_iff.mp z.property
    have z0 : 0 < ‖z.val‖ := by linarith
    let c : Circle := ⟨z.val/‖z.val‖,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div,Complex.norm_real,norm_norm,div_self z0.ne'])⟩
    obtain ⟨s,hs⟩ := loop_surj c
    obtain ⟨u,hu⟩ : (⟨s.val,2-2*‖z.val‖⟩ : ℂ) ∈ range b := br.superset
      ⟨s.property,by linarith,by linarith⟩
    refine ⟨u,Subtype.ext ?_⟩
    change f (b u) = z.val
    rw [hu]
    change ((1-(2-2*‖z.val‖)/2 : ℝ) : ℂ) * ((loopMap s : Circle) : ℂ) = z.val
    rw [hs,show 1-(2-2*‖z.val‖)/2 = ‖z.val‖ by ring]
    exact mul_div_cancel₀ _ (by exact_mod_cast z0.ne')
  · intro u v h
    have h' : f (b u) = f (b v) := congrArg Subtype.val h
    have im : (b u).im = (b v).im := by
      have := congrArg norm h'
      rw [nf (mb u),nf (mb v)] at this
      linarith
    have up := (mb u).2.2
    change (b u).im ≤ 1 at up
    have w : Wrap (b u).re = Wrap (b v).re := by
      apply Circle.ext
      refine mul_left_cancel₀ (a := ((1-(b u).im/2 : ℝ) : ℂ)) ?_ ?_
      · exact_mod_cast (by linarith : 1-(b u).im/2 ≠ 0)
      · change f (b u) = _
        rw [h']
        rw [im]
    rcases (loop_ker ⟨(b u).re,(mb u).1⟩ ⟨(b v).re,(mb v).1⟩).mp w with e | ⟨e,k⟩ | ⟨e,k⟩
    · exact .inl (bi (Complex.ext (congrArg Subtype.val e) im))
    · right
      obtain ⟨t,a,c⟩ := close im.symm (congrArg Subtype.val k) (congrArg Subtype.val e)
      exact ⟨t,.inr ⟨a,c⟩⟩
    · right
      obtain ⟨t,a,c⟩ := close im (congrArg Subtype.val e) (congrArg Subtype.val k)
      exact ⟨t,.inl ⟨a,c⟩⟩
  · intro i hi t
    obtain ⟨lo,up⟩ := side_bounds hi t
    apply Subtype.ext
    change f (b (side _ _ _)) = _
    rw [side,be _ lo (by linarith),track,if_pos up]
    change ((1-0/2 : ℝ) : ℂ) * ((Wrap _ : Circle) : ℂ) = ((Wrap _ : Circle) : ℂ)
    norm_num
  · intro t
    apply Subtype.ext
    change f (b _) = ((Wrap _ : Circle) : ℂ) / 2
    rw [at1]
    change ((1-1/2 : ℝ) : ℂ) * ((Wrap (1-t.val) : Circle) : ℂ) = _
    rw [sub_eq_add_neg 1 t.val,wrap_add,p057_l18.2.2.2.1,one_mul]
    push_cast
    ring

end
end Kinsey.TopologyOfSurfaces.Chapter04.Words
