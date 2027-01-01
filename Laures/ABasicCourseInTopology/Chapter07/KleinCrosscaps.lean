import Laures.ABasicCourseInTopology.Chapter02.TorusSurgery
import Laures.ABasicCourseInTopology.Chapter07.KleinSquare
import Laures.ABasicCourseInTopology.Chapter07.Surgery

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
namespace KleinCrosscaps
open Chapter02 Chapter02.TorusSurgery Chapter08 Topology Set Function

lemma separated {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [T2Space X] (i : Flip X)
    {p : X → B} (q : IsQuotientMap p) (h : ∀ x y, p x = p y ↔ x = y ∨ x = i.f y) : T2Space B := by
  have o := i.openProjection q h
  have k : IsQuotientMap (Prod.map p p) :=
    (o.prodMap o).isQuotientMap (q.continuous.prodMap q.continuous)
      (q.surjective.prodMap q.surjective)
  rw [t2_iff_isClosed_diagonal]
  apply k.isCoinducing.isClosed_preimage.mp
  rw [show Prod.map p p ⁻¹' diagonal B = {z | z.1 = z.2} ∪ {z | z.1 = i.f z.2} from
    Set.ext fun z => h z.1 z.2]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst (i.continuousFlip.comp continuous_snd))

instance : T2Space (RealProjective 2) := separated (antipode 2) (example_2_4_12 2).2 (lineRel 2)
instance : T2Space Klein := separated glide isQuotientMap_quotient_mk' glide.same

lemma at_iff {a b c d : ℝ} {h k} : at' a b h = at' c d k ↔ a = c ∧ b = d :=
  ⟨fun e => ⟨congrArg (fun z : Circle => (z:ℂ).re) e,congrArg (fun z : Circle => (z:ℂ).im) e⟩,
    fun e => Circle.ext (Complex.ext e.1 e.2)⟩

lemma fold_at {a b c d a' b' c' d' : ℝ} {h k h' k'} :
    fold (at' a b h,at' c d k) = fold (at' a' b' h',at' c' d' k') ↔
      (a = a' ∧ b = b') ∧ (c = c' ∧ d = d') ∨ (a = -a' ∧ b = -b') ∧ (c = c' ∧ d = -d') := by
  have n : -at' a' b' h' = at' (-a') (-b') (by rw [neg_sq,neg_sq]; exact h') :=
    Circle.ext (Complex.ext rfl rfl)
  have i : (at' c' d' k')⁻¹ = at' c' (-d') (by rw [neg_sq]; exact k') :=
    Circle.ext (by rw [Circle.coe_inv_eq_conj]; exact Complex.ext rfl rfl)
  rw [glide.same]
  change _ = _ ∨ _ = (-at' a' b' h',(at' c' d' k')⁻¹) ↔ _
  rw [n,i,Prod.mk.injEq,Prod.mk.injEq,at_iff,at_iff,at_iff,at_iff]

abbrev Spheres := ↥(UnitSphere 2) ⊕ ↥(UnitSphere 2)
abbrev Planes := RealProjective 2 ⊕ RealProjective 2
def lines : Spheres → Planes := Sum.map (sphereLine 2) (sphereLine 2)
def spot : Spheres → ↥(UnitSphere 2) := Sum.elim id id
def side : Spheres → ℝ := Sum.elim (fun _ => -1) fun _ => 1

lemma spot_cont : Continuous spot := continuous_id.sumElim continuous_id
lemma side_cont : Continuous side := continuous_const.sumElim continuous_const
lemma side_sq (x) : side x^2 = 1 := by
  rcases x with x|x
  · change (-1:ℝ)^2 = 1; norm_num
  · change (1:ℝ)^2 = 1; norm_num

lemma lines_eq (x y : Spheres) : lines x = lines y ↔
    side x = side y ∧ (spot x = spot y ∨ spot x = (antipode 2).f (spot y)) := by
  rcases x with x|x <;> rcases y with y|y
  · exact Sum.inl_injective.eq_iff.trans ((lineRel 2 x y).trans
      ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩)
  · exact ⟨fun h => (Sum.inl_ne_inr h).elim,fun h => by
      have : (-1:ℝ) = 1 := h.1
      norm_num at this⟩
  · exact ⟨fun h => (Sum.inr_ne_inl h).elim,fun h => by
      have : (1:ℝ) = -1 := h.1
      norm_num at this⟩
  · exact Sum.inr_injective.eq_iff.trans ((lineRel 2 x y).trans
      ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩)

def cap (w : ↥(Disk 2)) : ↥(UnitSphere 2) := caps (sign true,w)
lemma cap_cont : Continuous cap := caps_continuous.comp (Continuous.prodMk_right _)
lemma cap_two (w) : (cap w).val 2 = √(1-9/25*(w.val 0^2+w.val 1^2)) := one_mul _
lemma cap_pos (w) : 4/5 ≤ (cap w).val 2 := (caps_high (sign true,w)).trans_eq (one_mul _)

def raw (z : ↥(Rim 1) × ↥(Disk 2)) : Spheres :=
  if z.1.val 0 < 0 then .inl (cap z.2) else .inr (cap z.2)

lemma raw_spot (z) : spot (raw z) = cap z.2 := by
  unfold raw; split <;> rfl
lemma raw_side (z) : side (raw z) = z.1.val 0 := by
  have a := one.mp z.1.property
  unfold raw
  rcases mul_self_eq_one_iff.mp ((pow_two _).symm.trans a) with h|h <;> rw [h]
  · rw [if_neg (by norm_num)]; rfl
  · rw [if_pos (by norm_num)]; rfl

lemma raw_cont : Continuous raw := by
  have c : Continuous fun z : ↥(Rim 1) × ↥(Disk 2) => z.1.val 0 := by fun_prop
  have e : {z : ↥(Rim 1) × ↥(Disk 2) | z.1.val 0 < 0} = {z | z.1.val 0 ≤ -1} := by
    ext z
    have a := one.mp z.1.property
    constructor
    · intro h
      have h : z.1.val 0 < 0 := h
      change z.1.val 0 ≤ -1
      nlinarith
    · intro h
      have h : z.1.val 0 ≤ -1 := h
      change z.1.val 0 < 0
      linarith
  have k : IsClopen {z : ↥(Rim 1) × ↥(Disk 2) | z.1.val 0 < 0} :=
    ⟨e ▸ isClosed_le c continuous_const,isOpen_lt c continuous_const⟩
  refine Continuous.if (fun a h => ?_) (continuous_inl.comp (cap_cont.comp continuous_snd))
    (continuous_inr.comp (cap_cont.comp continuous_snd))
  rw [k.frontier_eq] at h
  exact h.elim

def disks (z : ↥(Rim 1) × ↥(Disk 2)) : Planes := lines (raw z)

lemma line_cont : Continuous (sphereLine 2) := (example_2_4_12 2).2.continuous
lemma lines_cont : Continuous lines := line_cont.sumMap line_cont
lemma lines_onto : Surjective lines := by
  rintro (x|x)
  · obtain ⟨y,rfl⟩ := (example_2_4_12 2).2.surjective x
    exact ⟨.inl y,rfl⟩
  · obtain ⟨y,rfl⟩ := (example_2_4_12 2).2.surjective x
    exact ⟨.inr y,rfl⟩

lemma disks_embedding : IsEmbedding disks := by
  refine ((lines_cont.comp raw_cont).isClosedEmbedding fun z w h => ?_).isEmbedding
  obtain ⟨a,b⟩ := (lines_eq _ _).mp h
  rw [raw_side,raw_side] at a
  rw [raw_spot,raw_spot] at b
  refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) ?_
  · rw [Subsingleton.elim i 0]; exact a
  · rcases b with b|b
    · have k := caps_embedding.injective (a₁ := (sign true,z.2)) (a₂ := (sign true,w.2)) b
      exact (Prod.mk.inj k).2
    · have : (cap z.2).val 2 = -(cap w.2).val 2 := congrArg (fun p : ↥(UnitSphere 2) => p.val 2) b
      linarith [cap_pos z.2,cap_pos w.2]

def neck : Neck (RealProjective 2) (RealProjective 2) where
  disks := disks
  emb := disks_embedding
  sides s t := by
    unfold disks raw
    by_cases h : s.val 0 < 0
    · rw [if_pos h]; exact (decide_eq_true h).symm
    · rw [if_neg h]; exact (decide_eq_false h).symm

lemma remains (x : Spheres) :
    lines x ∈ surgeryRemainder disks ↔ (spot x).val 2^2 ≤ 16/25 := by
  constructor
  · intro h
    by_contra k
    have k : 16/25 < (spot x).val 2^2 := not_le.mp k
    have hit (p : ↥(UnitSphere 2)) (hp : 0 ≤ p.val 2) (e : p.val 2^2 = (spot x).val 2^2)
        (l : p = spot x ∨ p = (antipode 2).f (spot x)) : False := by
      obtain ⟨w,hw,v⟩ := caps_onto (sign true) p (by
        change 4/5 ≤ (1:ℝ)*p.val 2
        nlinarith)
      let s : ↥(Rim 1) := ⟨!₂[side x],one.mpr (side_sq x)⟩
      refine h ⟨(s,w),two_lt.mpr (by rw [v]; linarith),(lines_eq _ _).mpr ⟨raw_side _,?_⟩⟩
      rw [raw_spot,show cap w = p from hw]
      exact l
    rcases le_total 0 ((spot x).val 2) with q|q
    · exact hit _ q rfl (.inl rfl)
    · exact hit _ (neg_nonneg.mpr q) (neg_sq _) (.inr rfl)
  · rintro h ⟨z,hz,e⟩
    have b := two_lt.mp hz
    obtain ⟨_,l⟩ := (lines_eq _ _).mp e
    rw [raw_spot] at l
    have s : (cap z.2).val 2^2 = (spot x).val 2^2 := by
      rcases l with l|l
      · rw [l]
      · rw [l]; exact neg_sq _
    rw [← s,cap_two,Real.sq_sqrt (by linarith)] at h
    linarith

abbrev Bands := ↥(lines ⁻¹' surgeryRemainder disks)
lemma low (x : Bands) : (spot x.val).val 2^2 ≤ 16/25 := (remains _).mp x.property

def toLines : C(Bands,↥(surgeryRemainder disks)) :=
  ⟨(surgeryRemainder disks).restrictPreimage lines,lines_cont.restrictPreimage⟩
lemma toLines_onto : Surjective toLines := lines_onto.restrictPreimage _
lemma toLines_quotient : IsQuotientMap toLines := by
  have o : IsOpenMap lines := (example_2_4_12 2).1.sumMap (example_2_4_12 2).1
  exact (o.restrictPreimage _).isQuotientMap toLines.continuous toLines_onto

def rad (x : Bands) : ℝ := √(1-(spot x.val).val 2^2)
lemma rad_pos (x) : 3/5 ≤ rad x := Real.le_sqrt_of_sq_le (by linarith [low x])
lemma rad_sq (x) : rad x^2 = 1-(spot x.val).val 2^2 := Real.sq_sqrt (by linarith [low x])
lemma rad_cont : Continuous rad := by
  have := spot_cont
  unfold rad; fun_prop
lemma rad_ne (x) : rad x ≠ 0 := by linarith [rad_pos x]

/-- Each projective plane without its cap is one of two bands in the bottle. -/
def bands : C(Bands,Klein) :=
  ⟨fun x => fold (at' ((spot x.val).val 0/rad x) ((spot x.val).val 1/rad x) (by
      have b := three.mp (spot x.val).property
      rw [div_pow,div_pow,← add_div,div_eq_one_iff_eq (pow_ne_zero 2 (rad_ne x)),rad_sq]; linarith),
    at' (side x.val*rad x) ((spot x.val).val 2) (by
      rw [mul_pow,side_sq,rad_sq]; ring)),by
    have h := spot_cont
    have k := side_cont
    have l := rad_cont
    refine figure_8_3.1.continuous.comp ((at_continuous ?_ ?_ _).prodMk (at_continuous ?_ ?_ _))
    · exact Continuous.div (by fun_prop) l rad_ne
    · exact Continuous.div (by fun_prop) l rad_ne
    · fun_prop
    · fun_prop⟩

lemma rad_congr {x y : Bands} (h : (spot x.val).val 2^2 = (spot y.val).val 2^2) : rad x = rad y := by
  unfold rad; rw [h]

lemma bands_iff (x y : Bands) : bands x = bands y ↔ toLines x = toLines y := by
  have l : toLines x = toLines y ↔ lines x.val = lines y.val := Subtype.ext_iff
  rw [l,lines_eq]
  refine fold_at.trans ?_
  constructor
  · rintro (⟨⟨a,b⟩,c,d⟩|⟨⟨a,b⟩,c,d⟩)
    · have r : rad x = rad y := rad_congr (by rw [d])
      rw [r] at a b c
      refine ⟨mul_right_cancel₀ (rad_ne y) c,.inl (Subtype.ext (PiLp.ext fun i => ?_))⟩
      fin_cases i
      · exact (div_left_inj' (rad_ne y)).mp a
      · exact (div_left_inj' (rad_ne y)).mp b
      · exact d
    · have r : rad x = rad y := rad_congr (by rw [d,neg_sq])
      rw [r] at a b c
      rw [← neg_div] at a b
      refine ⟨mul_right_cancel₀ (rad_ne y) c,.inr (Subtype.ext (PiLp.ext fun i => ?_))⟩
      fin_cases i
      · exact (div_left_inj' (rad_ne y)).mp a
      · exact (div_left_inj' (rad_ne y)).mp b
      · exact d
  · rintro ⟨s,e|e⟩
    · have r : rad x = rad y := rad_congr (by rw [e])
      rw [r,s,e]
      exact .inl ⟨⟨rfl,rfl⟩,rfl,rfl⟩
    · have e' (i) : (spot x.val).val i = -(spot y.val).val i :=
        congrArg (fun p : ↥(UnitSphere 2) => p.val i) e
      have r : rad x = rad y := rad_congr (by rw [e',neg_sq])
      rw [r,s]
      exact .inr ⟨⟨(congrArg (· / rad y) (e' 0)).trans (neg_div _ _),
        (congrArg (· / rad y) (e' 1)).trans (neg_div _ _)⟩,rfl,e' 2⟩

def outer : C(↥(surgeryRemainder disks),Klein) :=
  toLines_quotient.lift bands fun x y h => (bands_iff x y).mpr h
lemma outer_at (x) : outer (toLines x) = bands x :=
  congrArg (fun f : C(Bands,Klein) => f x) (toLines_quotient.lift_comp bands fun x y h => (bands_iff x y).mpr h)

lemma tube_low (s : ↥(Disk 1)) : 16/25 ≤ 1-(3/5*s.val 0)^2 := by
  have := one'.mp s.property
  rw [mul_pow]; linarith

/-- The neck crosses the remaining band. -/
def tube : C(↥(Disk 1) × ↥(Rim 2),Klein) :=
  ⟨fun x => fold (at' (x.2.val 0) (x.2.val 1) (two.mp x.2.property),
    at' (3/5*x.1.val 0) (√(1-(3/5*x.1.val 0)^2)) (by
      rw [Real.sq_sqrt (by linarith [tube_low x.1])]; ring)),
    figure_8_3.1.continuous.comp ((at_continuous (by fun_prop) (by fun_prop) _).prodMk
      (at_continuous (by fun_prop) (by fun_prop) fun x => by
        rw [Real.sq_sqrt (by linarith [tube_low x.1])]; ring))⟩

def ring' (z : ↥(Rim 1) × ↥(Rim 2)) : Bands :=
  ⟨raw (z.1,rimIn 2 z.2),(retainedSeam disks disks_embedding z).property⟩
lemma ring_lines (z) : toLines (ring' z) = retainedSeam disks disks_embedding z := rfl
lemma ring_spot (z) : spot (ring' z).val = cap (rimIn 2 z.2) := raw_spot _
lemma ring_side (z) : side (ring' z).val = z.1.val 0 := raw_side _
lemma ring_two (z) : (spot (ring' z).val).val 2 = 4/5 := by
  rw [ring_spot,cap_two]
  change √(1-9/25*(z.2.val 0^2+z.2.val 1^2)) = _
  rw [two.mp z.2.property,show 1-9/25*(1:ℝ) = (4/5)^2 by norm_num,Real.sqrt_sq (by norm_num)]
lemma ring_rad (z) : rad (ring' z) = 3/5 := by
  unfold rad
  rw [ring_two,show 1-(4/5:ℝ)^2 = (3/5)^2 by norm_num,Real.sqrt_sq (by norm_num)]
lemma ring_zero (z) : (spot (ring' z).val).val 0 = 3/5*z.2.val 0 := by rw [ring_spot]; rfl
lemma ring_one (z) : (spot (ring' z).val).val 1 = 3/5*z.2.val 1 := by rw [ring_spot]; rfl

lemma seam : outer ∘ retainedSeam disks disks_embedding =
    tube ∘ fun z : ↥(Rim 1) × ↥(Rim 2) => (rimIn 1 z.1,z.2) := by
  funext z
  refine (outer_at (ring' z)).trans (fold_at.mpr (.inl ⟨⟨?_,?_⟩,?_,?_⟩))
  · rw [ring_zero,ring_rad]
    change _ = z.2.val 0; field_simp
  · rw [ring_one,ring_rad]
    change _ = z.2.val 1; field_simp
  · rw [ring_side,ring_rad,mul_comm]; rfl
  · rw [ring_two]
    change _ = √(1-(3/5*z.1.val 0)^2)
    rw [mul_pow,one.mp z.1.property,show 1-(3/5:ℝ)^2*1 = (4/5)^2 by norm_num,
      Real.sqrt_sq (by norm_num)]

lemma meets (x : Bands) (y : ↥(Disk 1) × ↥(Rim 2)) (h : bands x = tube y) :
    ∃ z : ↥(Rim 1) × ↥(Rim 2), toLines x = retainedSeam disks disks_embedding z ∧
      (rimIn 1 z.1,z.2) = y := by
  have l := low x
  have t := tube_low y.1
  have q := Real.sq_sqrt ((by norm_num : (0:ℝ) ≤ 16/25).trans t)
  have core (e : (spot x.val).val 2^2 = 1-(3/5*y.1.val 0)^2) (c : side x.val*rad x = 3/5*y.1.val 0) :
      y.1.val 0^2 = 1 ∧ rad x = 3/5 ∧ side x.val = y.1.val 0 := by
    have s : (spot x.val).val 2^2 = 16/25 := by linarith
    have r : rad x = 3/5 := by
      unfold rad
      rw [s,show 1-(16/25:ℝ) = (3/5)^2 by norm_num,Real.sqrt_sq (by norm_num)]
    rw [r] at c
    exact ⟨by linarith,r,by linarith⟩
  rcases fold_at.mp h with ⟨⟨a,b⟩,c,d⟩|⟨⟨a,b⟩,c,d⟩
  · obtain ⟨o,r,s⟩ := core (by rw [d]; exact q) c
    let z : ↥(Rim 1) × ↥(Rim 2) := (⟨y.1.val,one.mpr o⟩,y.2)
    refine ⟨z,?_,rfl⟩
    rw [r] at a b
    rw [← ring_lines]
    refine Subtype.ext ((lines_eq _ _).mpr ⟨s.trans (ring_side z).symm,
      .inl (Subtype.ext (PiLp.ext fun i => ?_))⟩)
    fin_cases i
    · refine Eq.trans ?_ (ring_zero z).symm
      change (spot x.val).val 0 = 3/5*y.2.val 0; linarith
    · refine Eq.trans ?_ (ring_one z).symm
      change (spot x.val).val 1 = 3/5*y.2.val 1; linarith
    · refine Eq.trans ?_ (ring_two z).symm
      change (spot x.val).val 2 = 4/5
      rw [d,mul_pow,o,show 1-(3/5:ℝ)^2*1 = (4/5)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  · obtain ⟨o,r,s⟩ := core (by rw [d,neg_sq]; exact q) c
    let z : ↥(Rim 1) × ↥(Rim 2) := (⟨y.1.val,one.mpr o⟩,y.2)
    refine ⟨z,?_,rfl⟩
    rw [r] at a b
    rw [← ring_lines]
    refine Subtype.ext ((lines_eq _ _).mpr ⟨s.trans (ring_side z).symm,
      .inr (Subtype.ext (PiLp.ext fun i => ?_))⟩)
    fin_cases i
    · refine Eq.trans ?_ (congrArg Neg.neg (ring_zero z)).symm
      change (spot x.val).val 0 = -(3/5*y.2.val 0); linarith
    · refine Eq.trans ?_ (congrArg Neg.neg (ring_one z)).symm
      change (spot x.val).val 1 = -(3/5*y.2.val 1); linarith
    · refine Eq.trans ?_ (congrArg Neg.neg (ring_two z)).symm
      change (spot x.val).val 2 = -(4/5)
      rw [d,mul_pow,o,show 1-(3/5:ℝ)^2*1 = (4/5)^2 by norm_num,Real.sqrt_sq (by norm_num)]

lemma covers (t : Klein) : (∃ x, bands x = t) ∨ ∃ y, tube y = t := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (show IsQuotientMap fold from isQuotientMap_quotient_mk').surjective t
  obtain ⟨hu,eu⟩ := at_onto u
  obtain ⟨hv,ev⟩ := at_onto v
  generalize (u:ℂ).re = a at hu eu
  generalize (u:ℂ).im = b at hu eu
  generalize (v:ℂ).re = c at hv ev
  generalize (v:ℂ).im = d at hv ev
  subst eu ev
  rcases le_total (c^2) (9/25) with k|k
  · right
    let s : ↥(Disk 1) := ⟨!₂[5/3*c],one'.mpr (by change (5/3*c)^2 ≤ 1; nlinarith)⟩
    have e : 1-(3/5*s.val 0)^2 = d^2 := by
      change 1-(3/5*(5/3*c))^2 = d^2
      linear_combination -hv
    have f : 3/5*s.val 0 = c := by change 3/5*(5/3*c) = c; ring
    rcases le_total 0 d with g|g
    · exact ⟨(s,⟨!₂[a,b],two.mpr hu⟩),fold_at.mpr (.inl ⟨⟨rfl,rfl⟩,f,by
        rw [e]; exact Real.sqrt_sq g⟩)⟩
    · refine ⟨(s,⟨!₂[-a,-b],two.mpr (by
        change (-a)^2+(-b)^2 = 1; linarith)⟩),fold_at.mpr (.inr ⟨⟨rfl,rfl⟩,f,?_⟩)⟩
      rw [e,← neg_sq]; exact Real.sqrt_sq (by linarith)
  · left
    have p0 : c ≠ 0 := by rintro rfl; norm_num at k
    let p : ↥(UnitSphere 2) := point !₂[|c| *a,|c| *b,d] (by
      change (|c| *a)^2+(|c| *b)^2+d^2 = 1
      rw [mul_pow,mul_pow,sq_abs]
      linear_combination c^2*hu+hv)
    have build (x : Spheres) (hx : spot x = p) (hs : side x* |c| = c) :
        ∃ x, bands x = fold (at' a b hu,at' c d hv) := by
      have m : lines x ∈ surgeryRemainder disks := (remains x).mpr (by
        rw [hx]; change d^2 ≤ 16/25; linarith)
      have r : rad ⟨x,m⟩ = |c| := by
        unfold rad
        rw [hx]
        change √(1-d^2) = |c|
        rw [show 1-d^2 = c^2 by linear_combination -hv,Real.sqrt_sq_eq_abs]
      refine ⟨⟨x,m⟩,fold_at.mpr (.inl ⟨⟨?_,?_⟩,?_,?_⟩)⟩
      · rw [r,hx]; exact mul_div_cancel_left₀ _ (abs_ne_zero.mpr p0)
      · rw [r,hx]; exact mul_div_cancel_left₀ _ (abs_ne_zero.mpr p0)
      · rw [r]; exact hs
      · rw [hx]; rfl
    rcases le_total 0 c with g|g
    · exact build (.inr p) rfl (by rw [abs_of_nonneg g]; exact one_mul c)
    · exact build (.inl p) rfl (by rw [abs_of_nonpos g]; exact neg_one_mul _ |>.trans (neg_neg c))

/-- The Klein bottle is two projective planes joined by a neck. -/
theorem exercise_7_3_124_homeo : ∃ n : Neck (RealProjective 2) (RealProjective 2),
    CrosscapModels 2 (TopCat.of (neckSum n)) ∧ Nonempty (KleinBottle ≃ₜ neckSum n) := by
  refine ⟨neck,.attach .plane neck,?_⟩
  letI : CompactSpace ↥(surgeryRemainder disks) := by
    letI : CompactSpace Bands := isCompact_iff_compactSpace.mp (by
      rw [show lines ⁻¹' surgeryRemainder disks = {x | (spot x).val 2^2 ≤ 16/25} from
        Set.ext remains]
      have := spot_cont
      exact (isClosed_le (by fun_prop) continuous_const).isCompact)
    exact toLines_onto.compactSpace toLines.continuous
  obtain ⟨e,_⟩ := KleinSquare.model
  refine (pushModel outer tube seam (fun x y h => ?_) (fun x y h => ?_)
    (fun x y h => ?_) fun t => ?_).elim fun E _ => ⟨e.trans E.symm⟩
  · obtain ⟨x,rfl⟩ := toLines_onto x
    obtain ⟨y,rfl⟩ := toLines_onto y
    rw [outer_at,outer_at] at h
    exact congrArg _ ((bands_iff x y).mp h)
  · refine congrArg _ ?_
    rcases fold_at.mp h with ⟨⟨a,b⟩,c,_⟩|⟨_,_,d⟩
    · refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) (Subtype.ext (PiLp.ext fun i => ?_))
      · rw [Subsingleton.elim i 0]; linarith
      · fin_cases i
        · exact a
        · exact b
    · have p := Real.sqrt_pos.mpr ((by norm_num : (0:ℝ) < 16/25).trans_le (tube_low x.1))
      have q := Real.sqrt_pos.mpr ((by norm_num : (0:ℝ) < 16/25).trans_le (tube_low y.1))
      linarith
  · obtain ⟨x,rfl⟩ := toLines_onto x
    rw [outer_at] at h
    obtain ⟨z,a,rfl⟩ := meets x y h
    rw [a]
    exact pushCommutes _ _ z
  · rcases covers t with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact .inl ⟨toLines x,outer_at x⟩
    · exact .inr ⟨y,rfl⟩

end KleinCrosscaps
abbrev exercise_7_3_124_homeo := KleinCrosscaps.exercise_7_3_124_homeo
abbrev KleinBottleIsTwoCrosscaps := KleinCrosscaps.exercise_7_3_124_homeo

end Laures.ABasicCourseInTopology.Chapter07
