import Laures.ABasicCourseInTopology.Chapter07.WordSum
import Laures.ABasicCourseInTopology.Chapter07.Boundary
import Laures.ABasicCourseInTopology.Chapter02.TorusSurgery

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Topology Set
open scoped unitInterval

namespace TorusAttachment

/-- The size of a point measured by the diamond with corners on the axes. -/
def corner (v : Rn 2) : ℝ := |v 0| + |v 1|

lemma norm_le (v : Rn 2) : ‖v‖ ≤ corner v := by
  have n : 0 ≤ corner v := by unfold corner; positivity
  refine (sq_le_sq₀ (norm_nonneg _) n).mp ?_
  rw [TorusSurgery.two_sq,corner,← sq_abs (v 0),← sq_abs (v 1)]
  nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]

lemma corner_pos {v : Rn 2} (h : v ≠ 0) : 0 < corner v :=
  (norm_pos_iff.mpr h).trans_le (norm_le v)

lemma corner_smul (c : ℝ) (v : Rn 2) : corner (c • v) = |c| * corner v := by
  simp only [corner,PiLp.smul_apply,smul_eq_mul,abs_mul]
  ring

/-- Radial comparison of the round disk with the diamond. -/
def press (v : Rn 2) : Rn 2 := (‖v‖ / corner v) • v

lemma press_corner (v : Rn 2) : corner (press v) = ‖v‖ := by
  by_cases h : v = 0
  · subst h; simp [press,corner]
  have p := corner_pos h
  rw [press,corner_smul,abs_of_nonneg (div_nonneg (norm_nonneg _) p.le),div_mul_cancel₀ _ p.ne']

lemma press_continuous : Continuous press := by
  have c : Continuous corner := by unfold corner; fun_prop
  refine continuous_iff_continuousAt.mpr fun v => ?_
  by_cases h : v = 0
  · subst h
    have z : press 0 = 0 := by simp [press]
    rw [ContinuousAt,z]
    refine squeeze_zero_norm (a := fun v : Rn 2 => ‖v‖) (fun v => ?_) (by
      simpa using (continuous_norm (E := Rn 2)).tendsto 0)
    exact (norm_le _).trans (press_corner v).le
  · exact (continuous_norm.continuousAt.div c.continuousAt (corner_pos h).ne').smul continuousAt_id

lemma press_injective : Function.Injective press := by
  intro v w h
  have n : ‖v‖ = ‖w‖ := by rw [← press_corner v,← press_corner w,h]
  by_cases h0 : v = 0
  · subst h0; exact (norm_eq_zero.mp (n.symm.trans norm_zero)).symm
  have hw : w ≠ 0 := norm_ne_zero_iff.mp (n ▸ norm_ne_zero_iff.mpr h0)
  have k : ‖press v‖ = ‖press w‖ := congrArg norm h
  have pv := corner_pos h0
  have pw := corner_pos hw
  have sv := norm_pos_iff.mpr h0
  rw [press,press,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),← n] at k
  have e : ‖v‖ / corner v = ‖v‖ / corner w := mul_right_cancel₀ sv.ne' k
  rw [press,press,← n,← e] at h
  exact smul_right_injective (Rn 2) (div_pos sv pv).ne' h

lemma press_onto {w : Rn 2} (h : corner w ≤ 1) : ∃ v : ↥(Disk 2), press v.val = w := by
  by_cases h0 : w = 0
  · exact ⟨⟨0,by simp⟩,by simp [press,h0]⟩
  have p := corner_pos h0
  have n := norm_pos_iff.mpr h0
  have q : ‖(corner w / ‖w‖) • w‖ = corner w := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ n.ne']
  refine ⟨⟨(corner w / ‖w‖) • w,disk_norm.mpr (q.trans_le h)⟩,?_⟩
  change press ((corner w / ‖w‖) • w) = w
  rw [press,q,corner_smul,abs_of_pos (by positivity),smul_smul]
  convert one_smul ℝ w using 2
  field_simp

lemma sides (v : Rn 2) : |v 0 + v 1| ≤ corner v ∧ |v 0 - v 1| ≤ corner v :=
  ⟨abs_add_le _ _,abs_sub _ _⟩

lemma side_attained (v : Rn 2) : |v 0 + v 1| = corner v ∨ |v 0 - v 1| = corner v := by
  unfold corner
  rcases abs_cases (v 0) with ⟨a,_⟩|⟨a,_⟩ <;> rcases abs_cases (v 1) with ⟨b,_⟩|⟨b,_⟩ <;>
    rcases abs_cases (v 0 + v 1) with ⟨c,_⟩|⟨c,_⟩ <;>
    rcases abs_cases (v 0 - v 1) with ⟨d,_⟩|⟨d,_⟩ <;> rw [a,b,c,d] <;>
    first | (left; linarith) | (right; linarith)

/-- The disk carried onto the unit square, with the point one at the corner `(1,1)`. -/
def square : C(↥(Disk 2),I × I) :=
  ⟨fun z => (⟨(1 + (press z.val 0 + press z.val 1))/2,by
      have a := abs_le.mp ((sides (press z.val)).1.trans ((press_corner _).trans_le (disk_norm.mp z.property)))
      constructor <;> linarith⟩,
    ⟨(1 + (press z.val 0 - press z.val 1))/2,by
      have a := abs_le.mp ((sides (press z.val)).2.trans ((press_corner _).trans_le (disk_norm.mp z.property)))
      constructor <;> linarith⟩),by
    have c : Continuous fun z : ↥(Disk 2) => press z.val := press_continuous.comp continuous_subtype_val
    have c0 : Continuous fun z : ↥(Disk 2) => press z.val 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp c
    have c1 : Continuous fun z : ↥(Disk 2) => press z.val 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp c
    exact (((continuous_const.add (c0.add c1)).div_const 2).subtype_mk _).prodMk
      (((continuous_const.add (c0.sub c1)).div_const 2).subtype_mk _)⟩

lemma square_fst (z) : ((square z).1 : ℝ) = (1 + (press z.val 0 + press z.val 1))/2 := rfl
lemma square_snd (z) : ((square z).2 : ℝ) = (1 + (press z.val 0 - press z.val 1))/2 := rfl

lemma square_injective : Function.Injective square := by
  intro z w h
  have a := congrArg (fun p : I × I => (p.1:ℝ)) h
  have b := congrArg (fun p : I × I => (p.2:ℝ)) h
  simp only [square_fst,square_snd] at a b
  refine Subtype.ext (press_injective (PiLp.ext fun i => ?_))
  fin_cases i
  · change press z.val 0 = press w.val 0; linarith
  · change press z.val 1 = press w.val 1; linarith

lemma square_onto : Function.Surjective square := by
  intro p
  let w : Rn 2 := !₂[p.1.val + p.2.val - 1,p.1.val - p.2.val]
  have w0 : w 0 = p.1.val + p.2.val - 1 := rfl
  have w1 : w 1 = p.1.val - p.2.val := rfl
  have h : corner w ≤ 1 := by
    have a := p.1.property
    have b := p.2.property
    rcases side_attained w with k|k <;> rw [← k,w0,w1,abs_le] <;>
      constructor <;> linarith [a.1,a.2,b.1,b.2]
  obtain ⟨v,hv⟩ := press_onto h
  refine ⟨v,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · rw [square_fst,hv,w0,w1]; ring
  · rw [square_snd,hv,w0,w1]; ring

def Edge (p : I × I) : Prop := (p.1 = 0 ∨ p.1 = 1) ∨ p.2 = 0 ∨ p.2 = 1

lemma square_edge (z : ↥(Disk 2)) : Edge (square z) ↔ z.val ∈ Rim 2 := by
  have n := disk_norm.mp z.property
  rw [rim_norm]
  have c := press_corner z.val
  have s := sides (press z.val)
  rw [c] at s
  unfold Edge
  rw [Subtype.ext_iff,Subtype.ext_iff,Subtype.ext_iff,Subtype.ext_iff,square_fst,square_snd]
  simp only [Icc.coe_zero,Icc.coe_one]
  constructor
  · intro h
    refine le_antisymm n ?_
    rcases h with (h|h)|(h|h)
    · refine le_trans ?_ s.1; rw [show press z.val 0 + press z.val 1 = -1 by linarith]; norm_num
    · refine le_trans ?_ s.1; rw [show press z.val 0 + press z.val 1 = 1 by linarith]; norm_num
    · refine le_trans ?_ s.2; rw [show press z.val 0 - press z.val 1 = -1 by linarith]; norm_num
    · refine le_trans ?_ s.2; rw [show press z.val 0 - press z.val 1 = 1 by linarith]; norm_num
  · intro h
    rw [h] at c
    rcases side_attained (press z.val) with k|k <;> rw [c] at k <;>
      rcases (abs_eq zero_le_one).mp k with k|k
    · exact .inl (.inr (by linarith))
    · exact .inl (.inl (by linarith))
    · exact .inr (.inr (by linarith))
    · exact .inr (.inl (by linarith))

/-! ### The cell -/

lemma turn_one {s : I} : turn s = 1 ↔ s = 0 ∨ s = 1 := by
  rw [← p041_l30.1,example_2_4_7_kernel]
  simp

/-- The square folded onto the torus. -/
def fold : C(I × I,Torus) :=
  ⟨fun p => (turn p.1,turn p.2),(around.continuous.comp continuous_fst).prodMk
    (around.continuous.comp continuous_snd)⟩

lemma fold_axes (p : I × I) : ((fold p).1 = 1 ∨ (fold p).2 = 1) ↔ Edge p :=
  or_congr turn_one turn_one

lemma fold_inside {p q : I × I} (h : ¬Edge p) (e : fold p = fold q) : p = q := by
  have a := (example_2_4_7_kernel _ _).mp (congrArg Prod.fst e)
  have b := (example_2_4_7_kernel _ _).mp (congrArg Prod.snd e)
  exact Prod.ext (a.resolve_right fun k => h (.inl k.1)) (b.resolve_right fun k => h (.inr k.1))

/-- The attaching map of the two-cell of the torus. -/
def attach : C(↥(Rim 2),Axes 1 1) :=
  ⟨fun z => ⟨fold (square (rimIn 2 z)),(fold_axes _).mpr ((square_edge _).mpr z.property)⟩,
    (fold.continuous.comp (square.continuous.comp (rimIn 2).continuous)).subtype_mk _⟩

def axesIn : C(Axes 1 1,Torus) := ⟨Subtype.val,continuous_subtype_val⟩

instance : CompactSpace (Axes 1 1) := by
  refine isCompact_iff_compactSpace.mp (IsClosed.isCompact ?_)
  exact (isClosed_singleton.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd)

theorem cell : ∃ E : AttachCell attach ≃ₜ Torus,
    (∀ x, E (pushLeft attach (rimIn 2) x) = x.val) ∧
      ∀ z, E (pushRight attach (rimIn 2) z) = fold (square z) := by
  have glue (z : ↥(Disk 2)) (x : Axes 1 1) (h : x.val = fold (square z)) :
      pushLeft attach (rimIn 2) x = pushRight attach (rimIn 2) z := by
    have r : z.val ∈ Rim 2 := (square_edge z).mp ((fold_axes _).mp (h ▸ x.property))
    rw [show x = attach ⟨z.val,r⟩ from Subtype.ext h]
    exact pushCommutes attach (rimIn 2) ⟨z.val,r⟩
  refine pushModel axesIn (fold.comp square) (funext fun _ => rfl)
    (fun x y h => congrArg _ (Subtype.ext h)) (fun z w h => ?_) (fun x z h => glue z x h) fun t => ?_
  · by_cases k : Edge (square z)
    · let x : Axes 1 1 := ⟨fold (square z),(fold_axes _).mpr k⟩
      exact (glue z x rfl).symm.trans (glue w x h)
    · rw [square_injective (fold_inside k h)]
  · obtain ⟨s,hs⟩ := turn_identification.surjective t.1
    obtain ⟨r,hr⟩ := turn_identification.surjective t.2
    obtain ⟨z,hz⟩ := square_onto (s,r)
    exact .inr ⟨z,by change fold (square z) = t; rw [hz]; exact Prod.ext hs hr⟩

/-! ### The free generators -/

def origin : Axes 1 1 := ⟨(1,1),Or.inl rfl⟩
def firstIn : C(I,Axes 1 1) := ⟨fun t => ⟨(turn t,1),Or.inr rfl⟩,
  (around.continuous.prodMk continuous_const).subtype_mk _⟩
def secondIn : C(I,Axes 1 1) := ⟨fun t => ⟨(1,turn t),Or.inl rfl⟩,
  (continuous_const.prodMk around.continuous).subtype_mk _⟩

/-- The circle `S¹ × {1}` traversed once. -/
def firstAxis : Path origin origin :=
  ⟨firstIn,Subtype.ext (Prod.ext p041_l30.1 rfl),Subtype.ext (Prod.ext p041_l30.2 rfl)⟩
/-- The circle `{1} × S¹` traversed once. -/
def secondAxis : Path origin origin :=
  ⟨secondIn,Subtype.ext (Prod.ext rfl p041_l30.1),Subtype.ext (Prod.ext rfl p041_l30.2)⟩

theorem generators : ∃ φ : FundamentalGroup (Axes 1 1) origin ≃* TwoLetters,
    φ ⟦firstAxis⟧ = A ∧ φ ⟦secondAxis⟧ = B := by
  have o : TwoOpen (Uaxis 1 1) (Vaxis 1 1) := by
    refine ⟨isClosed_singleton.isOpen_compl.preimage continuous_subtype_val.snd,
      isClosed_singleton.isOpen_compl.preimage continuous_subtype_val.fst,eq_univ_of_forall ?_⟩
    intro a
    rcases a.property with e|e
    · exact Or.inr (e.trans_ne (baseArc 1).property)
    exact Or.inl (e.trans_ne (baseArc 1).property)
  let w : ↥(Uaxis 1 1 ∩ Vaxis 1 1) := ⟨origin,(baseArc 1).property,(baseArc 1).property⟩
  letI := axesOverlap 1 1
  let l := axisChart 1 1
  let r := (swapAxis 1 1).toHomotopyEquiv.trans (axisChart 1 1)
  let L := (corollary_7_1_17 l (inc inter_subset_left w)).trans (exercise_7_1_111 _).symm
  let R := (corollary_7_1_17 r (inc inter_subset_right w)).trans (exercise_7_1_111 _).symm
  obtain ⟨E,El,Er⟩ := meetIso o w L R
  let γ : Path (inc inter_subset_left w) (inc inter_subset_left w) :=
    ⟨⟨fun t => ⟨firstIn t,(baseArc 1).property⟩,firstIn.continuous.subtype_mk _⟩,
      Subtype.ext firstAxis.source,Subtype.ext firstAxis.target⟩
  let δ : Path (inc inter_subset_right w) (inc inter_subset_right w) :=
    ⟨⟨fun t => ⟨secondIn t,(baseArc 1).property⟩,secondIn.continuous.subtype_mk _⟩,
      Subtype.ext secondAxis.source,Subtype.ext secondAxis.target⟩
  have hl : L ⟦γ⟧ = Multiplicative.ofAdd (1:ℤ) := by
    refine (MulEquiv.symm_apply_eq _).mpr (Eq.trans ?_ (exercise_7_1_111_generator _).symm)
    exact congrArg (Quotient.mk _) (Path.ext (funext fun t => (mul_one (turn t)).symm))
  have hr : R ⟦δ⟧ = Multiplicative.ofAdd (1:ℤ) := by
    refine (MulEquiv.symm_apply_eq _).mpr (Eq.trans ?_ (exercise_7_1_111_generator _).symm)
    exact congrArg (Quotient.mk _) (Path.ext (funext fun t => (mul_one (turn t)).symm))
  exact ⟨E,(El ⟦γ⟧).trans (congrArg Monoid.Coprod.inl hl),
    (Er ⟦δ⟧).trans (congrArg Monoid.Coprod.inr hr)⟩

/-! ### The boundary loop -/

lemma rim_zero (z : Circle) : (planeRim z).val 0 = (z:ℂ).re := by
  change Complex.orthonormalBasisOneI.repr (z:ℂ) 0 = _
  simp
lemma rim_one (z : Circle) : (planeRim z).val 1 = (z:ℂ).im := by
  change Complex.orthonormalBasisOneI.repr (z:ℂ) 1 = _
  simp

lemma press_rim {v : Rn 2} (h : v ∈ Rim 2) (i : Fin 2) : press v i = v i / corner v := by
  change ‖v‖ / corner v * v i = _
  rw [rim_norm.mp h]
  ring

/-- Where the boundary point at time `t` lies on the square. -/
def rimSquare : C(I,I × I) := square.comp ((rimIn 2).comp ((toContinuousMap planeRim).comp around))

lemma rimSquare_ends : rimSquare 0 = rimSquare 1 :=
  congrArg (fun z => square (rimIn 2 (planeRim z))) turn_ends

def mark (j : ℕ) (h : j ≤ 4) : I := ⟨j/4,by positivity,by
  have : (j:ℝ) ≤ 4 := by exact_mod_cast h
  linarith⟩

/-- One quarter of the time interval. -/
def step (j : ℕ) (h : j + 1 ≤ 4) : Path (mark j (by omega)) (mark (j+1) h) where
  toFun t := ⟨(j+t.val)/4,by have := t.property.1; positivity,by
    have : ((j+1:ℕ):ℝ) ≤ 4 := by exact_mod_cast h
    push_cast at this
    linarith [t.property.2]⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [mark])
  target' := Subtype.ext (by simp [mark])

lemma step_val (j : ℕ) (h) (t : I) : (step j h t).val = (j+t.val)/4 := rfl

lemma quarter (t : I) : 0 ≤ Real.cos (Real.pi/2*t.val) ∧ 0 ≤ Real.sin (Real.pi/2*t.val) := by
  have a := t.property.1
  have b := t.property.2
  have p := Real.pi_pos
  constructor
  · exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith,by nlinarith⟩
  · exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)

lemma rimSquare_fst (t : I) : ((rimSquare t).1:ℝ) =
    (1 + ((turn t:ℂ).re + (turn t:ℂ).im) / (|(turn t:ℂ).re| + |(turn t:ℂ).im|))/2 := by
  change (1 + (press (planeRim (turn t)).val 0 + press (planeRim (turn t)).val 1))/2 = _
  rw [press_rim (planeRim _).property,press_rim (planeRim _).property,corner,rim_zero,rim_one,← add_div]
lemma rimSquare_snd (t : I) : ((rimSquare t).2:ℝ) =
    (1 + ((turn t:ℂ).re - (turn t:ℂ).im) / (|(turn t:ℂ).re| + |(turn t:ℂ).im|))/2 := by
  change (1 + (press (planeRim (turn t)).val 0 - press (planeRim (turn t)).val 1))/2 = _
  rw [press_rim (planeRim _).property,press_rim (planeRim _).property,corner,rim_zero,rim_one,← sub_div]

lemma rim_pos (t : I) : 0 < |(turn t:ℂ).re| + |(turn t:ℂ).im| := by
  have h := corner_pos (v := (planeRim (turn t)).val) (fun k => by
    have := rim_norm.mp (planeRim (turn t)).property
    rw [k,norm_zero] at this
    exact zero_ne_one this)
  rwa [corner,rim_zero,rim_one] at h

lemma turn_re (t : I) : (turn t:ℂ).re = Real.cos (2*Real.pi*t.val) := by
  rw [p041_l28,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
lemma turn_im (t : I) : (turn t:ℂ).im = Real.sin (2*Real.pi*t.val) := by
  rw [p041_l28,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]

lemma side0 (t : I) : (rimSquare (step 0 (by norm_num) t)).1 = 1 := by
  refine Subtype.ext ?_
  have p := rim_pos (step 0 (by norm_num) t)
  have q := quarter t
  have e : 2*Real.pi*(step 0 (by norm_num) t).val = Real.pi/2*t.val := by
    rw [step_val]; push_cast; ring
  rw [rimSquare_fst]
  rw [turn_re,turn_im,e] at p ⊢
  rw [abs_of_nonneg q.1,abs_of_nonneg q.2] at p ⊢
  rw [div_self p.ne']
  norm_num

lemma side1 (t : I) : (rimSquare (step 1 (by norm_num) t)).2 = 0 := by
  refine Subtype.ext ?_
  have p := rim_pos (step 1 (by norm_num) t)
  have q := quarter t
  have e : 2*Real.pi*(step 1 (by norm_num) t).val = Real.pi/2*t.val+Real.pi/2 := by
    rw [step_val]; push_cast; ring
  rw [rimSquare_snd]
  rw [turn_re,turn_im,e,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two] at p ⊢
  rw [abs_neg,abs_of_nonneg q.1,abs_of_nonneg q.2] at p ⊢
  rw [← neg_add',neg_div,div_self p.ne']
  norm_num

lemma side2 (t : I) : (rimSquare (step 2 (by norm_num) t)).1 = 0 := by
  refine Subtype.ext ?_
  have p := rim_pos (step 2 (by norm_num) t)
  have q := quarter t
  have e : 2*Real.pi*(step 2 (by norm_num) t).val = Real.pi/2*t.val+Real.pi := by
    rw [step_val]; push_cast; ring
  rw [rimSquare_fst]
  rw [turn_re,turn_im,e,Real.cos_add_pi,Real.sin_add_pi] at p ⊢
  rw [abs_neg,abs_neg,abs_of_nonneg q.1,abs_of_nonneg q.2] at p ⊢
  rw [← neg_add,neg_div,div_self p.ne']
  norm_num

lemma side3 (t : I) : (rimSquare (step 3 (by norm_num) t)).2 = 1 := by
  refine Subtype.ext ?_
  have p := rim_pos (step 3 (by norm_num) t)
  have q := quarter t
  have e : 2*Real.pi*(step 3 (by norm_num) t).val = Real.pi/2*t.val+Real.pi/2+Real.pi := by
    rw [step_val]; push_cast; ring
  rw [rimSquare_snd]
  rw [turn_re,turn_im,e,Real.cos_add_pi,Real.sin_add_pi,
    Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,neg_neg] at p ⊢
  rw [abs_neg,abs_of_nonneg q.1,abs_of_nonneg q.2] at p ⊢
  rw [sub_neg_eq_add,div_self p.ne']
  norm_num

lemma mark0 : rimSquare (mark 0 (by norm_num)) = (1,1) := by
  refine Prod.ext (by simpa using side0 0) ?_
  have a : mark 0 (by norm_num) = 0 := Subtype.ext (by simp [mark])
  have b : mark 4 (by norm_num) = 1 := Subtype.ext (by simp [mark])
  have k := side3 1
  rw [(step 3 (by norm_num)).target] at k
  refine Eq.trans (congrArg Prod.snd ?_) k
  rw [b,a,rimSquare_ends]
lemma mark1 : rimSquare (mark 1 (by norm_num)) = (1,0) :=
  Prod.ext (by simpa using side0 1) (by simpa using side1 0)
lemma mark2 : rimSquare (mark 2 (by norm_num)) = (0,0) :=
  Prod.ext (by simpa using side2 0) (by simpa using side1 1)
lemma mark3 : rimSquare (mark 3 (by norm_num)) = (0,1) :=
  Prod.ext (by simpa using side2 1) (by simpa using side3 0)
lemma mark4 : rimSquare (mark 4 (by norm_num)) = (1,1) := by
  have a : mark 0 (by norm_num) = 0 := Subtype.ext (by simp [mark])
  have b : mark 4 (by norm_num) = 1 := Subtype.ext (by simp [mark])
  rw [b,← rimSquare_ends,← a,mark0]

def boundary : C(I,Axes 1 1) := attach.comp ((toContinuousMap planeRim).comp around)

lemma boundary_val (t : I) : (boundary t).val = fold (rimSquare t) := rfl

lemma at_origin {t : I} (h : ((rimSquare t).1 = 0 ∨ (rimSquare t).1 = 1) ∧
    ((rimSquare t).2 = 0 ∨ (rimSquare t).2 = 1)) : boundary t = origin :=
  Subtype.ext (Prod.ext (turn_one.mpr h.1) (turn_one.mpr h.2))

lemma base : attach (planeRim 1) = origin := by
  have a : mark 0 (by norm_num) = 0 := Subtype.ext (by simp [mark])
  have h : boundary 0 = origin := at_origin (by rw [← a,mark0]; simp)
  rw [← h]
  exact congrArg (fun z => attach (planeRim z)) p041_l30.1.symm

/-- The attaching loop, based at the common point of the two axes. -/
def attachingLoop : Path origin origin :=
  ((turnAt 1).map (attach.comp (toContinuousMap planeRim)).continuous).cast base.symm base.symm

lemma attachingLoop_apply (t : I) : attachingLoop t = boundary t :=
  congrArg (fun z => attach (planeRim z)) (mul_one (turn t))

instance : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩

def forward : Path (0:I) 1 := ⟨⟨id,continuous_id⟩,rfl,rfl⟩

def part (j : ℕ) (h : j + 1 ≤ 4) (s : boundary (mark j (by omega)) = origin)
    (e : boundary (mark (j+1) h) = origin) : Path origin origin :=
  ((step j h).map boundary.continuous).cast s.symm e.symm

theorem word : attachingLoop.Homotopic
    ((secondAxis.symm.trans firstAxis.symm).trans (secondAxis.trans firstAxis)) := by
  have o0 : boundary (mark 0 (by norm_num)) = origin := at_origin (by rw [mark0]; simp)
  have o1 : boundary (mark 1 (by norm_num)) = origin := at_origin (by rw [mark1]; simp)
  have o2 : boundary (mark 2 (by norm_num)) = origin := at_origin (by rw [mark2]; simp)
  have o3 : boundary (mark 3 (by norm_num)) = origin := at_origin (by rw [mark3]; simp)
  have o4 : boundary (mark 4 (by norm_num)) = origin := at_origin (by rw [mark4]; simp)
  let q0 := part 0 (by norm_num) o0 o1
  let q1 := part 1 (by norm_num) o1 o2
  let q2 := part 2 (by norm_num) o2 o3
  let q3 := part 3 (by norm_num) o3 o4
  have whole : attachingLoop.Homotopic ((q0.trans q1).trans (q2.trans q3)) := by
    refine sameThrough boundary
      (forward.cast (Subtype.ext (by simp [mark]) : mark 0 (by norm_num) = 0)
        (Subtype.ext (by simp [mark]) : mark 4 (by norm_num) = 1))
      (((step 0 (by norm_num)).trans (step 1 (by norm_num))).trans
        ((step 2 (by norm_num)).trans (step 3 (by norm_num)))) _ _ attachingLoop_apply ?_
    exact transAlong boundary (transAlong boundary (fun _ => rfl) fun _ => rfl)
      (transAlong boundary (fun _ => rfl) fun _ => rfl)
  have h0 : q0.Homotopic secondAxis.symm := by
    refine sameThrough secondIn
      (⟨⟨fun t => (rimSquare (step 0 (by norm_num) t)).2,
        (rimSquare.continuous.comp (step 0 (by norm_num)).continuous).snd⟩,
        by simp [mark0],by simp [mark1]⟩ : Path (1:I) 0) forward.symm _ _ (fun t => ?_) fun _ => rfl
    exact Subtype.ext (Prod.ext (turn_one.mpr (.inr (side0 t))) rfl)
  have h1 : q1.Homotopic firstAxis.symm := by
    refine sameThrough firstIn
      (⟨⟨fun t => (rimSquare (step 1 (by norm_num) t)).1,
        (rimSquare.continuous.comp (step 1 (by norm_num)).continuous).fst⟩,
        by simp [mark1],by simp [mark2]⟩ : Path (1:I) 0) forward.symm _ _ (fun t => ?_) fun _ => rfl
    exact Subtype.ext (Prod.ext rfl (turn_one.mpr (.inl (side1 t))))
  have h2 : q2.Homotopic secondAxis := by
    refine sameThrough secondIn
      (⟨⟨fun t => (rimSquare (step 2 (by norm_num) t)).2,
        (rimSquare.continuous.comp (step 2 (by norm_num)).continuous).snd⟩,
        by simp [mark2],by simp [mark3]⟩ : Path (0:I) 1) forward _ _ (fun t => ?_) fun _ => rfl
    exact Subtype.ext (Prod.ext (turn_one.mpr (.inl (side2 t))) rfl)
  have h3 : q3.Homotopic firstAxis := by
    refine sameThrough firstIn
      (⟨⟨fun t => (rimSquare (step 3 (by norm_num) t)).1,
        (rimSquare.continuous.comp (step 3 (by norm_num)).continuous).fst⟩,
        by simp [mark3],by simp [mark4]⟩ : Path (0:I) 1) forward _ _ (fun t => ?_) fun _ => rfl
    exact Subtype.ext (Prod.ext rfl (turn_one.mpr (.inr (side3 t))))
  exact whole.trans ((h0.hcomp h1).hcomp (h2.hcomp h3))

end TorusAttachment

open TorusAttachment in
/-- The torus is the two axes with one two-cell. In free generators given by the two axis
loops, the attaching loop is the commutator. -/
theorem p155_l20_attachment :
    (∃ E : AttachCell attach ≃ₜ Torus, ∀ x, E (pushLeft attach (rimIn 2) x) = x.val) ∧
    ∃ φ : FundamentalGroup (Axes 1 1) origin ≃* TwoLetters,
      φ ⟦firstAxis⟧ = A ∧ φ ⟦secondAxis⟧ = B ∧ φ ⟦attachingLoop⟧ = BoundaryWord A B := by
  refine ⟨cell.elim fun E h => ⟨E,h.1⟩,?_⟩
  obtain ⟨φ,ha,hb⟩ := generators
  refine ⟨φ,ha,hb,?_⟩
  let a : FundamentalGroup (Axes 1 1) origin := ⟦firstAxis⟧
  let b : FundamentalGroup (Axes 1 1) origin := ⟦secondAxis⟧
  have w : (⟦attachingLoop⟧ : FundamentalGroup (Axes 1 1) origin) = (a * b) * (a⁻¹ * b⁻¹) :=
    Quotient.sound word
  have ha' : φ a = A := ha
  have hb' : φ b = B := hb
  refine (congrArg φ w).trans ?_
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,ha',hb',BoundaryWord,p155_l25]
  group
abbrev TorusCellAttachment := p155_l20_attachment

end Laures.ABasicCourseInTopology.Chapter07
