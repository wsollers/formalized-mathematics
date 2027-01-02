import Kinsey.TopologyOfSurfaces.Chapter11.SplitSphere

/-! The winding of a field on a large sphere is the sum of its indices. Zeros
are separated by cutting space at a level of one coordinate: the field is
frozen beyond the level on either side, which leaves it unchanged near the
zeros that are kept and makes the other zeros disappear. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Counting
open Chapter02 Chapter06 Chapter07 Chapter08 Octahedra Metric Set
open scoped Topology
noncomputable section

variable {m : ℕ}

abbrev Rim (m : ℕ) := Sphere (m+1)
abbrev Space (m : ℕ) := Point (m+1+1)

open Classical in
/-- Degree of the direction of a nowhere zero map, in the homology of the
octahedral sphere; zero when the map is not of this kind. -/
def spin (u : Rim m → Space m) : ℤ :=
  if h : Continuous u ∧ ∀ x, u x ≠ 0 then
    complexDegree (octahedron (m+1)) (topCount m).symm (Direction ⟨u,h.1⟩ h.2) else 0

lemma spin_eq {u : Rim m → Space m} (hu : Continuous u) (h0 : ∀ x, u x ≠ 0) :
    spin u = complexDegree (octahedron (m+1)) (topCount m).symm (Direction ⟨u,hu⟩ h0) :=
  dif_pos ⟨hu,h0⟩

lemma spin_any (K : Frame (Rim m)) (e : Reading K) (u : C(Rim m,Space m)) (h0 : ∀ x, u x ≠ 0) :
    complexDegree K e (Direction u h0) = spin u :=
  (complexDegree_any K _ e _ _).trans (spin_eq u.continuous h0).symm

lemma spin_homotopic {F : unitInterval × Rim m → Space m} (hF : Continuous F)
    (h0 : ∀ z, F z ≠ 0) : spin (fun x => F (0,x)) = spin (fun x => F (1,x)) := by
  rw [spin_eq (by fun_prop) (fun x => h0 _),spin_eq (by fun_prop) (fun x => h0 _)]
  apply complexDegree_homotopic
  exact ⟨⟨Direction ⟨F,hF⟩ h0,fun _ => rfl,fun _ => rfl⟩⟩

lemma spin_scale {u : Rim m → Space m} (hu : Continuous u) (h0 : ∀ x, u x ≠ 0)
    {c : Rim m → ℝ} (hc : Continuous c) (pos : ∀ x, 0 < c x) :
    spin (fun x => c x • u x) = spin u := by
  refine (spin_eq (hc.smul hu) fun x => smul_ne_zero (pos x).ne' (h0 x)).trans ?_
  rw [spin_eq hu h0]
  congr 1
  ext1 x
  exact Subtype.ext (NormedSpace.normalize_smul_of_pos (pos x) _)

lemma spin_const {a : Space m} (ha : a ≠ 0) : spin (fun _ : Rim m => a) = 0 := by
  rw [spin_eq continuous_const fun _ => ha]
  exact complexDegree_const _ _ m.succ_pos (direct a ha)

lemma spin_comp {u : Rim m → Space m} (hu : Continuous u) (h0 : ∀ x, u x ≠ 0)
    (g : C(Rim m,Rim m)) : spin (fun x => u (g x)) =
      spin u * complexDegree (octahedron (m+1)) (topCount m).symm g := by
  refine (spin_eq (hu.comp g.continuous) fun x => h0 _).trans ?_
  rw [spin_eq hu h0,← complexDegree_comp]
  rfl

lemma spin_onto {u : Rim m → Space m} (hu : Continuous u) (h0 : ∀ x, u x ≠ 0)
    {k : Rim m → Space m} (hk : Continuous k) (k0 : ∀ x, k x ≠ 0) :
    spin (fun x => u (direct (k x) (k0 x))) = spin u * spin k := by
  rw [spin_eq hk k0,← spin_comp hu h0]
  rfl

lemma spin_id : spin (fun x : Rim m => x.val) = 1 := by
  rw [spin_eq continuous_subtype_val sphere_ne,← complexDegree_id (octahedron (m+1))
    (topCount m).symm]
  congr 1
  ext1 x
  refine Subtype.ext ?_
  change ‖x.val‖⁻¹ • x.val = x.val
  rw [Chapter10.unit,inv_one,one_smul]

/-- Winding of a field on the sphere about `p` of radius `r`. -/
def round (U : Space m → Space m) (p : Space m) (r : ℝ) : ℤ := spin fun x => U (p + r • x.val)

variable {U V : Space m → Space m}

lemma size (x : Rim m) {r : ℝ} (h : 0 ≤ r) : ‖r • x.val‖ = r := by
  rw [norm_smul,Chapter10.unit,mul_one,Real.norm_of_nonneg h]

/-- All zeros have norm less than `R`. -/
def Far (U : Space m → Space m) (R : ℝ) := ∀ z, U z = 0 → ‖z‖ < R

lemma mix {a b : ℝ} {c : ℝ} (ha : c ≤ a) (hb : c ≤ b) (t : unitInterval) :
    c ≤ (1-t.val)*a + t.val*b := by
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr t.2.2),mul_le_mul_of_nonneg_left hb t.2.1]

/-- Any two surfaces far out, star shaped about their own centres, give the
same winding. -/
lemma far_star (hU : Continuous U) {R : ℝ} (far : Far U R) {p q : Space m}
    {c d : Rim m → ℝ} (hc : Continuous c) (hd : Continuous d)
    (pc : ∀ x, ‖p‖ + R ≤ c x) (pd : ∀ x, ‖q‖ + R ≤ d x) (c0 : ∀ x, 0 ≤ c x) (d0 : ∀ x, 0 ≤ d x) :
    spin (fun x => U (p + c x • x.val)) = spin fun x => U (q + d x • x.val) := by
  let F (z : unitInterval × Rim m) : Space m :=
    U (((1-z.1.val) • p + z.1.val • q) + ((1-z.1.val)*c z.2 + z.1.val*d z.2) • z.2.val)
  have hF : Continuous F := by unfold F; fun_prop
  have h0 : ∀ z, F z ≠ 0 := by
    rintro ⟨t,x⟩ h
    have a := far _ h
    dsimp only at a
    have b : ‖(1-t.val) • p + t.val • q‖ ≤ (1-t.val)*‖p‖ + t.val*‖q‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
        Real.norm_of_nonneg t.2.1]
    have s := size x (mix (c0 x) (d0 x) t)
    have l := mul_le_mul_of_nonneg_left (pc x) (sub_nonneg.mpr t.2.2)
    have l' := mul_le_mul_of_nonneg_left (pd x) t.2.1
    have k := norm_sub_norm_le (((1-t.val)*c x + t.val*d x) • x.val)
      (-((1-t.val) • p + t.val • q))
    rw [sub_neg_eq_add,norm_neg,add_comm (_ • x.val),s] at k
    nlinarith
  have h := spin_homotopic hF h0
  simpa only [F,Icc.coe_zero,Icc.coe_one,sub_zero,sub_self,one_smul,zero_smul,one_mul,zero_mul,
    add_zero,zero_add] using h

lemma round_far (hU : Continuous U) {R : ℝ} (far : Far U R) {p q : Space m} {r s : ℝ}
    (hr : ‖p‖ + R ≤ r) (hs : ‖q‖ + R ≤ s) (r0 : 0 ≤ r) (s0 : 0 ≤ s) :
    round U p r = round U q s :=
  far_star hU far continuous_const continuous_const (fun _ => hr) (fun _ => hs)
    (fun _ => r0) fun _ => s0

/-- Spheres with the same centre and no zero between them. -/
lemma round_between (hU : Continuous U) {p : Space m} {r s : ℝ} (hs : 0 ≤ s) (sr : s ≤ r)
    (h : ∀ z, s ≤ dist z p → dist z p ≤ r → U z ≠ 0) : round U p s = round U p r := by
  let F (z : unitInterval × Rim m) : Space m := U (p + ((1-z.1.val)*s + z.1.val*r) • z.2.val)
  have hF : Continuous F := by unfold F; fun_prop
  have h0 : ∀ z, F z ≠ 0 := by
    rintro ⟨t,x⟩
    have d : dist (p + ((1-t.val)*s + t.val*r) • x.val) p = (1-t.val)*s + t.val*r := by
      rw [dist_eq_norm,add_sub_cancel_left,size x (mix hs (hs.trans sr) t)]
    refine h _ (by rw [d]; exact mix le_rfl sr t) ?_
    rw [d]
    nlinarith [mul_le_mul_of_nonneg_left sr (sub_nonneg.mpr t.2.2)]
  have k := spin_homotopic hF h0
  unfold round
  simpa only [F,Icc.coe_zero,Icc.coe_one,sub_zero,sub_self,one_mul,zero_mul,
    add_zero,zero_add] using k

lemma round_free (hU : Continuous U) {p : Space m} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z ∈ closedBall p r, U z ≠ 0) : round U p r = 0 := by
  rw [← round_between hU le_rfl hr fun z _ hz => h z hz]
  unfold round
  simp only [zero_smul,add_zero]
  exact spin_const (h p (mem_closedBall_self hr))

/-- The only zero within `r` of `p` is `p`. -/
def Alone (U : Space m → Space m) (p : Space m) (r : ℝ) :=
  ∀ z ∈ closedBall p r, U z = 0 → z = p

lemma Alone.mono {p : Space m} {r s : ℝ} (h : Alone U p r) (sr : s ≤ r) : Alone U p s :=
  fun z hz => h z (closedBall_subset_closedBall sr hz)

lemma round_alone (hU : Continuous U) {p : Space m} {r s : ℝ} (h : Alone U p r) (hs : 0 < s)
    (sr : s ≤ r) : round U p s = round U p r :=
  round_between hU hs.le sr fun z a b zero => by
    rw [h z b zero,dist_self] at a
    exact hs.not_ge a

open Classical in
/-- Index at an isolated zero, on small round spheres. -/
def index (U : Space m → Space m) (p : Space m) : ℤ :=
  if h : ∃ r, 0 < r ∧ Alone U p r then round U p h.choose else 0

lemma index_eq (hU : Continuous U) {p : Space m} {r : ℝ} (hr : 0 < r) (h : Alone U p r) :
    index U p = round U p r := by
  have k : ∃ r, 0 < r ∧ Alone U p r := ⟨r,hr,h⟩
  rw [index,dif_pos k,← round_alone hU h (lt_min hr k.choose_spec.1) (min_le_left _ _)]
  exact (round_alone hU k.choose_spec.2 (lt_min hr k.choose_spec.1) (min_le_right _ _)).symm

lemma round_congr {p : Space m} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z ∈ closedBall p r, U z = V z) : round U p r = round V p r := by
  refine congrArg spin (funext fun x => h _ ?_)
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,size x hr]

lemma index_congr (hU : Continuous U) (hV : Continuous V) {p : Space m} {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ closedBall p r, U z = V z) {s : ℝ} (hs : 0 < s) (a : Alone U p s) :
    index U p = index V p := by
  have l := lt_min hr hs
  have a' := a.mono (min_le_right r s)
  have h' := fun z hz => h z (closedBall_subset_closedBall (min_le_left r s) hz)
  rw [index_eq hU l a',index_eq hV l fun z hz e => a' z hz ((h' z hz).trans e)]
  exact round_congr l.le h'

section Cut

/-- Replace coordinate `i` by a function of it. -/
def level (i : Fin (m+1+1)) (f : ℝ → ℝ) (z : Space m) : Space m :=
  WithLp.toLp 2 (Function.update z i (f (z i)))

lemma level_same (i : Fin (m+1+1)) (f : ℝ → ℝ) (z : Space m) : level i f z i = f (z i) :=
  Function.update_self ..

lemma level_other {i j : Fin (m+1+1)} (h : j ≠ i) (f : ℝ → ℝ) (z : Space m) :
    level i f z j = z j := Function.update_of_ne h ..

lemma level_cont (i : Fin (m+1+1)) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (level (m := m) i f) := by
  refine (PiLp.continuous_toLp 2 _).comp ?_
  exact Continuous.update (by fun_prop) i (hf.comp (by fun_prop))

lemma level_fix {i : Fin (m+1+1)} {f : ℝ → ℝ} {z : Space m} (h : f (z i) = z i) :
    level i f z = z := by
  ext j
  by_cases e : j = i
  · subst e; exact (level_same ..).trans h
  · exact level_other e ..

/-- Freeze below the level (`true`) or above it (`false`). -/
def freeze (c : ℝ) : Bool → ℝ → ℝ
  | true, r => max r c
  | false, r => min r c

lemma freeze_cont (c : ℝ) (b : Bool) : Continuous (freeze c b) := by
  cases b
  · exact continuous_id.min continuous_const
  · exact continuous_id.max continuous_const

/-- The point of the ball with given barycentric coordinates. -/
def spot (a : Sheets (m+1)) : Space m :=
  WithLp.toLp 2 fun j => a.val (some (j,true)) - a.val (some (j,false))

lemma spot_cont : Continuous (spot (m := m)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  exact ((continuous_apply _).comp continuous_subtype_val).sub
    ((continuous_apply _).comp continuous_subtype_val)

lemma spot_big (a : Sheets (m+1)) (h : a.val none = 0) :
    1 ≤ (m+1+1 : ℝ) * ‖spot a‖ := by
  have total := a.2.2.1
  rw [Fintype.sum_option,h,zero_add,Fintype.sum_prod_type] at total
  have each (j : Fin (m+1+1)) : ∑ b, a.val (some (j,b)) ≤ ‖spot a‖ := by
    refine le_trans ?_ (PiLp.norm_apply_le (spot a) j)
    change _ ≤ |a.val (some (j,true)) - a.val (some (j,false))|
    rw [Fintype.sum_bool]
    rcases a.2.2.2.1 j with e | e <;> rw [e]
    · rw [zero_add,zero_sub,abs_neg]; exact le_abs_self _
    · rw [add_zero,sub_zero]; exact le_abs_self _
  refine total.ge.trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => each j).trans_eq ?_
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

lemma spot_flat (a : Sheets (m+1)) (h : a.val none ≠ 0) : spot a 0 = 0 := by
  have p := (a.2.2.2.2 true).resolve_left h
  have q := (a.2.2.2.2 false).resolve_left h
  change a.val (some (0,true)) - a.val (some (0,false)) = 0
  rw [p,q,sub_self]

lemma share_diff (x : Rim m) (j : Fin (m+1+1)) :
    share x.val (j,true) - share x.val (j,false) = (taxi x.val)⁻¹ * x.val j := by
  rw [share,share,← sub_div,part_diff,div_eq_inv_mul]

lemma spot_whole (x : Rim m) : spot (whole x) = (taxi x.val)⁻¹ • x.val := by
  ext j
  change lay some x (some (j,true)) - lay some x (some (j,false)) = (taxi x.val)⁻¹ * x.val j
  rw [lay_at (Option.some_injective _),lay_at (Option.some_injective _),share_diff]

lemma spot_half (b : Bool) (x : Rim m) :
    spot (half b x) = (taxi x.val)⁻¹ • level 0 (freeze 0 b) x.val := by
  ext j
  change lay (press b) x (some (j,true)) - lay (press b) x (some (j,false)) =
    (taxi x.val)⁻¹ * level 0 (freeze 0 b) x.val j
  by_cases h : j = 0
  · subst h
    rw [level_same]
    have away : lay (press b) x (some (0,!b)) = 0 := lay_off x fun v => by
      unfold press
      split_ifs with h
      · simp
      · simpa using h
    have here : lay (press b) x (some (0,b)) = share x.val (0,b) := by
      have e : press b ((0,b) : Vertex (m+1)) = some (0,b) := if_neg (by simp)
      rw [← e]; exact lay_at (press_inj b) x _
    cases b
    · rw [Bool.not_false] at away
      rw [away,here,zero_sub,share,div_eq_inv_mul,← mul_neg]
      congr 1
      change -max (-_) 0 = min _ 0
      rw [← min_neg_neg,neg_neg,neg_zero]
    · rw [Bool.not_true] at away
      rw [away,here,sub_zero,share,div_eq_inv_mul]
      rfl
  · rw [level_other h]
    have e (d : Bool) : press b ((j,d) : Vertex (m+1)) = some (j,d) :=
      if_neg fun k => h (congrArg Prod.fst k)
    rw [← e true,← e false,lay_at (press_inj b),lay_at (press_inj b),share_diff]

abbrev turnAxes (i : Fin (m+1+1)) : Space m ≃ₗᵢ[ℝ] Space m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 i)

lemma turnAxes_apply (i j : Fin (m+1+1)) (z : Space m) :
    turnAxes i z j = z (Equiv.swap 0 i j) := by
  change z ((Equiv.swap 0 i).symm j) = _
  rw [Equiv.symm_swap]

lemma on_rim (e : Space m ≃ₗᵢ[ℝ] Space m) (x : Rim m) :
    e x.val ∈ sphere (0 : Space m) 1 := by
  rw [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map,Chapter10.unit]

def turnRim (i : Fin (m+1+1)) : Rim m ≃ₜ Rim m where
  toFun x := ⟨_,on_rim (turnAxes i) x⟩
  invFun x := ⟨_,on_rim (turnAxes i).symm x⟩
  left_inv x := Subtype.ext ((turnAxes i).symm_apply_apply _)
  right_inv x := Subtype.ext ((turnAxes i).apply_symm_apply _)
  continuous_toFun := ((turnAxes i).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((turnAxes i).symm.continuous.comp continuous_subtype_val).subtype_mk _

lemma turn_level (i : Fin (m+1+1)) (f : ℝ → ℝ) (z : Space m) :
    turnAxes i (level 0 f z) = level i f (turnAxes i z) := by
  ext j
  rw [turnAxes_apply]
  by_cases h : j = i
  · subst h
    rw [level_same,Equiv.swap_apply_right,level_same,turnAxes_apply,Equiv.swap_apply_right]
  · rw [level_other h,level_other,turnAxes_apply]
    intro e
    exact h ((Equiv.swap 0 i).injective (e.trans (Equiv.swap_apply_right 0 i).symm))

lemma freeze_shift (c : ℝ) {s : ℝ} (hs : 0 ≤ s) (b : Bool) (r : ℝ) :
    freeze c b (c + s*r) = c + s * freeze 0 b r := by
  cases b
  · change min _ _ = _ + _ * min _ _
    rw [mul_min_of_nonneg _ _ hs,mul_zero,← min_add_add_left,add_zero]
  · change max _ _ = _ + _ * max _ _
    rw [mul_max_of_nonneg _ _ hs,mul_zero,← max_add_add_left,add_zero]

lemma level_shift {i : Fin (m+1+1)} {p : Space m} {s : ℝ} (hs : 0 ≤ s) (b : Bool)
    (x : Space m) : level i (freeze (p i) b) (p + s • x) = p + s • level i (freeze 0 b) x := by
  ext j
  by_cases h : j = i
  · subst h
    rw [level_same]
    change freeze _ b (p j + s * x j) = p j + s * level j (freeze 0 b) x j
    rw [level_same,freeze_shift _ hs]
  · rw [level_other h]
    change p j + s * x j = p j + s * level i (freeze 0 b) x j
    rw [level_other h]

lemma freeze_zero {i : Fin (m+1+1)} {c : ℝ} (flat : ∀ z, z i = c → U z ≠ 0) (b : Bool)
    (z : Space m) : U (level i (freeze c b) z) = 0 ↔
      U z = 0 ∧ (if b then c < z i else z i < c) := by
  constructor
  · intro h
    have ne : freeze c b (z i) ≠ c := fun e => flat _ ((level_same ..).trans e) h
    cases b
    · have lt : z i < c := by
        by_contra! k
        exact ne (min_eq_right k)
      rw [level_fix (show freeze c false (z i) = z i from min_eq_left lt.le)] at h
      exact ⟨h,by simpa using lt⟩
    · have lt : c < z i := by
        by_contra! k
        exact ne (max_eq_right k)
      rw [level_fix (show freeze c true (z i) = z i from max_eq_left lt.le)] at h
      exact ⟨h,by simpa using lt⟩
  · rintro ⟨h,k⟩
    rw [level_fix]
    · exact h
    · cases b
      · exact min_eq_left (show z i < c by simpa using k).le
      · exact max_eq_left (show c < z i by simpa using k).le

lemma taxi_le (x : Rim m) : taxi x.val ≤ (m+1+1 : ℝ) := by
  have each (j : Fin (m+1+1)) : |x.val j| ≤ 1 :=
    (PiLp.norm_apply_le x.val j).trans_eq (Chapter10.unit x)
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => each j).trans_eq ?_
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

lemma taxi_cont : Continuous fun x : Rim m => taxi x.val := by
  unfold taxi
  fun_prop

/-- The sphere pushed out to an octahedron, with two axes exchanged. -/
lemma far_turned (hU : Continuous U) {R : ℝ} (hR : 0 ≤ R) (far : Far U R) (i : Fin (m+1+1))
    (p : Space m) {ρ : ℝ} (hρ : (m+1+1 : ℝ) * (‖p‖+R) ≤ ρ) :
    spin (fun x => U (p + (ρ * (taxi x.val)⁻¹) • turnAxes i x.val)) = round U 0 R *
      complexDegree (octahedron (m+1)) (topCount m).symm (turnRim i) := by
  have n0 := norm_nonneg p
  have out (x : Rim m) : ‖p‖ + R ≤ ρ * (taxi x.val)⁻¹ := by
    have t := taxi_pos (sphere_ne x)
    rw [← div_eq_mul_inv,le_div_iff₀ t]
    exact (mul_le_mul_of_nonneg_left (taxi_le x) (add_nonneg n0 hR)).trans
      ((mul_comm _ _).trans_le hρ)
  let d (y : Rim m) := ρ * (taxi ((turnRim i).symm y).val)⁻¹
  have dc : Continuous d := continuous_const.mul
    ((taxi_cont.comp (turnRim i).symm.continuous).inv₀ fun y => (taxi_pos (sphere_ne _)).ne')
  have away (y : Rim m) : U (p + d y • y.val) ≠ 0 := by
    intro h
    have a := far _ h
    have b := out ((turnRim i).symm y)
    have k := norm_sub_norm_le (d y • y.val) (-p)
    rw [sub_neg_eq_add,norm_neg,add_comm (_ • y.val),size y ((add_nonneg n0 hR).trans b)] at k
    linarith
  have h := spin_comp (u := fun y : Rim m => U (p + d y • y.val)) (by fun_prop) away (turnRim i)
  have e (x : Rim m) : d (turnRim i x) = ρ * (taxi x.val)⁻¹ := by
    simp only [d,Homeomorph.symm_apply_apply]
  have f : (fun x : Rim m => U (p + (ρ * (taxi x.val)⁻¹) • turnAxes i x.val)) =
      fun x => U (p + d (turnRim i x) • (turnRim i x).val) := by
    funext x
    rw [e]
    rfl
  rw [f]
  refine h.trans (congrArg (· * _) ?_)
  have k := far_star hU far (p := p) (q := 0) dc (continuous_const (y := R))
    (fun x => out _) (fun _ => by rw [norm_zero,zero_add])
    (fun x => (add_nonneg n0 hR).trans (out _)) fun _ => hR
  exact k

/-- A field without zeros at height `c`, cut at that height. -/
theorem round_cut (hU : Continuous U) {R : ℝ} (hR : 0 ≤ R) (far : Far U R) (i : Fin (m+1+1))
    {c : ℝ} (flat : ∀ z, z i = c → U z ≠ 0) :
    round U 0 R = round (fun z => U (level i (freeze c true) z)) 0 R +
      round (fun z => U (level i (freeze c false) z)) 0 R := by
  let p : Space m := EuclideanSpace.single i c
  have pi : p i = c := by simp [p]
  let ρ : ℝ := (m+1+1 : ℝ) * (‖p‖+R) + 1
  have dim : (0 : ℝ) < m+1+1 := by positivity
  have ρ0 : 0 ≤ ρ := by
    have := norm_nonneg p
    positivity
  have away (a : Sheets (m+1)) : U (p + ρ • turnAxes i (spot a)) ≠ 0 := by
    by_cases h : a.val none = 0
    · intro z
      have l := far _ z
      have b := spot_big a h
      have k := norm_sub_norm_le (ρ • turnAxes i (spot a)) (-p)
      rw [sub_neg_eq_add,norm_neg,add_comm (_ • turnAxes i _),norm_smul,
        LinearIsometryEquiv.norm_map,Real.norm_of_nonneg ρ0] at k
      have q : ρ * ‖spot a‖ < ‖p‖ + R := by linarith
      have q' : (m+1+1 : ℝ) * (ρ * ‖spot a‖) < (m+1+1) * (‖p‖+R) := by gcongr
      have q'' : ρ ≤ ρ * ((m+1+1 : ℝ) * ‖spot a‖) := le_mul_of_one_le_right ρ0 b
      have q3 : (m+1+1 : ℝ) * (ρ * ‖spot a‖) = ρ * ((m+1+1 : ℝ) * ‖spot a‖) := by ring
      have q4 : ρ = (m+1+1 : ℝ) * (‖p‖+R) + 1 := rfl
      linarith
    · apply flat
      change p i + ρ * turnAxes i (spot a) i = c
      rw [turnAxes_apply,Equiv.swap_apply_right,spot_flat a h,mul_zero,add_zero,pi]
  let g : C(Sheets (m+1),Space m) := ⟨fun a => U (p + ρ • turnAxes i (spot a)),
    hU.comp (continuous_const.add (((turnAxes i).continuous.comp spot_cont).const_smul ρ))⟩
  have add := degrees_add (octahedron (m+1)) (topCount m).symm (Direction g away)
  have each (f : C(Rim m,Sheets (m+1))) :
      complexDegree (octahedron (m+1)) (topCount m).symm ((Direction g away).comp f) =
        spin fun x => U (p + ρ • turnAxes i (spot (f x))) :=
    (spin_eq (u := fun x => U (p + ρ • turnAxes i (spot (f x))))
      (g.continuous.comp f.continuous) fun x => away _).symm
  rw [each,each,each] at add
  have big : (m+1+1 : ℝ) * (‖p‖+R) ≤ ρ := le_add_of_nonneg_right zero_le_one
  have one : spin (fun x => U (p + ρ • turnAxes i (spot (whole x)))) = round U 0 R *
      complexDegree (octahedron (m+1)) (topCount m).symm (turnRim i) := by
    rw [← far_turned hU hR far i p big]
    refine congrArg spin (funext fun x => ?_)
    rw [spot_whole,map_smul,smul_smul]
  have two (b : Bool) : spin (fun x => U (p + ρ • turnAxes i (spot (half b x)))) =
      round (fun z => U (level i (freeze c b) z)) 0 R *
      complexDegree (octahedron (m+1)) (topCount m).symm (turnRim i) := by
    refine Eq.trans ?_ (far_turned (U := fun z => U (level i (freeze c b) z))
      (hU.comp (level_cont i (freeze_cont c b))) hR
      (fun z hz => far z ((freeze_zero flat b z).mp hz).1) i p big)
    refine congrArg spin (funext fun x => ?_)
    have s : 0 ≤ ρ * (taxi x.val)⁻¹ := mul_nonneg ρ0 (inv_nonneg.mpr (taxi_pos (sphere_ne x)).le)
    rw [spot_half,map_smul,smul_smul,turn_level,← pi,level_shift s]
  rw [one,two,two,← add_mul] at add
  refine mul_right_cancel₀ ?_ add
  rcases complexDegree_homeo (octahedron (m+1)) (topCount m).symm (turnRim i) with h | h <;>
    rw [h] <;> norm_num

end Cut

lemma gap {Z : Finset (Space m)} {i : Fin (m+1+1)} {r s : ℝ} (h : r < s) :
    ∃ c, r < c ∧ c < s ∧ ∀ z ∈ Z, z i ≠ c := by
  obtain ⟨c,hc,k⟩ := (Ioo_infinite h).exists_notMem_finset (Z.image fun z => z i)
  exact ⟨c,hc.1,hc.2,fun z hz e => k (Finset.mem_image.mpr ⟨z,hz,e⟩)⟩

lemma index_freeze (hU : Continuous U) {Z : Finset (Space m)} (hZ : ∀ z, U z = 0 ↔ z ∈ Z)
    {i : Fin (m+1+1)} {c : ℝ} (b : Bool) {z : Space m}
    (k : if b then c < z i else z i < c) :
    index (fun z => U (level i (freeze c b) z)) z = index U z := by
  have alone : ∃ s, 0 < s ∧ Alone U z s := by
    have fin : IsClosed ((Z.erase z : Finset (Space m)) : Set (Space m)) :=
      (Z.erase z).finite_toSet.isClosed
    have mem : ((Z.erase z : Finset (Space m)) : Set (Space m))ᶜ ∈ 𝓝 z :=
      fin.isOpen_compl.mem_nhds (by simp)
    obtain ⟨s,hs,sub⟩ := nhds_basis_closedBall.mem_iff.mp mem
    refine ⟨s,hs,fun w hw h0 => ?_⟩
    by_contra ne
    exact sub hw (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨ne,(hZ w).mp h0⟩))
  obtain ⟨s,hs,a⟩ := alone
  have pos : 0 < |z i - c| := by
    apply abs_pos.mpr
    cases b
    · have : z i < c := by simpa using k
      linarith
    · have : c < z i := by simpa using k
      linarith
  refine (index_congr hU (hU.comp (level_cont i (freeze_cont c b))) pos (fun w hw => ?_) hs a).symm
  have d : |w i - z i| ≤ |z i - c| :=
    (PiLp.norm_apply_le (w-z) i).trans ((dist_eq_norm w z).symm.trans_le hw)
  have l := (abs_le.mp d)
  change U w = U _
  rw [level_fix]
  cases b
  · have : z i < c := by simpa using k
    rw [abs_of_neg (by linarith)] at l
    exact min_eq_left (by linarith)
  · have : c < z i := by simpa using k
    rw [abs_of_pos (by linarith)] at l
    exact max_eq_left (by linarith)

/-- The winding far out counts the zeros with their indices. -/
theorem zeros_counted : ∀ (N : ℕ) {U : Space m → Space m} (_ : Continuous U)
    (Z : Finset (Space m)) (_ : Z.card = N) (_ : ∀ z, U z = 0 ↔ z ∈ Z) {R : ℝ} (_ : 0 ≤ R)
    (_ : Far U R), round U 0 R = ∑ z ∈ Z, index U z := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro U hU Z card hZ R hR far
  rcases lt_trichotomy Z.card 1 with h | h | h
  · have e : Z = ∅ := Finset.card_eq_zero.mp (by omega)
    subst e
    rw [Finset.sum_empty]
    exact round_free hU hR fun z _ h0 => by simpa using (hZ z).mp h0
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp h
    rw [Finset.sum_singleton]
    have n0 := norm_nonneg a
    have pos : 0 < ‖a‖ + R + 1 := by linarith
    rw [index_eq hU pos fun z _ h0 => Finset.mem_singleton.mp ((hZ z).mp h0)]
    exact round_far hU far (by rw [norm_zero,zero_add]) (by linarith) hR pos.le
  · obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp h
    have some : ∃ i, a i ≠ b i := by
      by_contra! e
      exact ne (by ext i; exact e i)
    obtain ⟨i,hi⟩ := some
    wlog lt : a i < b i generalizing a b
    · exact this b hb a ha ne.symm hi.symm (lt_of_le_of_ne (not_lt.mp lt) hi.symm)
    obtain ⟨c,ac,cb,off⟩ := gap (Z := Z) (i := i) lt
    have flat (z : Space m) (hz : z i = c) : U z ≠ 0 := fun h0 => off z ((hZ z).mp h0) hz
    classical
    have part (d : Bool) : round (fun z => U (level i (freeze c d) z)) 0 R =
        ∑ z ∈ Z.filter fun z => if d then c < z i else z i < c, index U z := by
      have small : (Z.filter fun z => if d then c < z i else z i < c).card < N := by
        rw [← card]
        apply Finset.card_lt_card
        rw [Finset.filter_ssubset]
        cases d
        · exact ⟨b,hb,by simpa using cb.le⟩
        · exact ⟨a,ha,by simpa using ac.le⟩
      refine (ih _ small (U := fun z => U (level i (freeze c d) z))
        (hU.comp (level_cont i (freeze_cont c d))) _ rfl (fun z => ?_) hR
        fun z hz => far z ((freeze_zero flat d z).mp hz).1).trans ?_
      rotate_left
      · exact Finset.sum_congr rfl fun z hz => index_freeze hU hZ d (Finset.mem_filter.mp hz).2
      · rw [freeze_zero flat,Finset.mem_filter,hZ]
    have split : Z.filter (fun z => ¬c < z i) =
        Z.filter fun z => if false then c < z i else z i < c :=
      Finset.filter_congr fun z hz => by
        have := off z hz
        simp only [Bool.false_eq_true,if_false,not_lt]
        exact ⟨fun h => lt_of_le_of_ne h this,le_of_lt⟩
    rw [round_cut hU hR far i flat,part,part,← split,
      ← Finset.sum_filter_add_sum_filter_not Z (fun z => c < z i)]
    simp

end
end Kinsey.TopologyOfSurfaces.Chapter11.Counting
