import Laures.ABasicCourseInTopology.Chapter02.TorusSurgery
import Laures.ABasicCourseInTopology.Chapter07.Heegaard
import Laures.ABasicCourseInTopology.Chapter09.Lens

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter05 Chapter06 Chapter07 Topology Set
namespace LensGluing

abbrev pair (α β : ℂ) : ComplexPair := WithLp.toLp 2 ![α,β]

lemma pair_pos {α β : ℂ} (h : max ‖α‖ ‖β‖ = 1) : 0 < ‖pair α β‖ := by
  rw [norm_pos_iff]
  intro e
  have e0 : α = 0 := congrArg (fun v : ComplexPair => v 0) e
  have e1 : β = 0 := congrArg (fun v : ComplexPair => v 1) e
  simp [e0,e1] at h

/-- The sphere point on the ray through a pair of maximum norm one. -/
def round (α β : ℂ) (h : max ‖α‖ ‖β‖ = 1) : ThreeSphere :=
  ⟨((‖pair α β‖⁻¹ : ℝ) : ℂ) • pair α β,by
    rw [norm_smul,Complex.norm_real,norm_inv,norm_norm,inv_mul_cancel₀ (pair_pos h).ne']⟩

lemma round_zero {α β : ℂ} (h : max ‖α‖ ‖β‖ = 1) :
    (round α β h).val 0 = ((‖pair α β‖⁻¹ : ℝ) : ℂ) * α := rfl
lemma round_one {α β : ℂ} (h : max ‖α‖ ‖β‖ = 1) :
    (round α β h).val 1 = ((‖pair α β‖⁻¹ : ℝ) : ℂ) * β := rfl

lemma round_cont {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x, max ‖f x‖ ‖g x‖ = 1) :
    Continuous fun x => round (f x) (g x) (h x) := by
  have c : Continuous fun x => pair (f x) (g x) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hf
    · exact hg
  exact ((Complex.continuous_ofReal.comp (c.norm.inv₀ fun x => (pair_pos (h x)).ne')).smul c).subtype_mk _

lemma round_onto (s : ThreeSphere) :
    ∃ m : ℝ, 0 < m ∧ m = max ‖s.val 0‖ ‖s.val 1‖ ∧
      ∀ α β h, α = s.val 0 / m → β = s.val 1 / m → round α β h = s := by
  have pos : 0 < max ‖s.val 0‖ ‖s.val 1‖ := by
    by_contra hn
    have h0 : s.val 0 = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans (not_lt.mp hn))
    have h1 : s.val 1 = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans (not_lt.mp hn))
    have z : s.val = 0 := by ext i : 1; fin_cases i; exacts [h0,h1]
    exact one_ne_zero (s.property.symm.trans (by rw [z,norm_zero]))
  refine ⟨_,pos,rfl,?_⟩
  rintro α β h rfl rfl
  set m := max ‖s.val 0‖ ‖s.val 1‖
  have mc : (m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  have e : pair (s.val 0 / m) (s.val 1 / m) = ((m⁻¹ : ℝ) : ℂ) • s.val := by
    ext i : 1
    fin_cases i
    · change s.val 0 / m = ((m⁻¹ : ℝ) : ℂ) * s.val 0
      push_cast
      rw [div_eq_inv_mul]
    · change s.val 1 / m = ((m⁻¹ : ℝ) : ℂ) * s.val 1
      push_cast
      rw [div_eq_inv_mul]
  have n : ‖pair (s.val 0 / m) (s.val 1 / m)‖ = m⁻¹ := by
    rw [e,norm_smul,s.property,mul_one,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr pos).le]
  apply Subtype.ext
  change ((‖pair (s.val 0 / m) (s.val 1 / m)‖⁻¹ : ℝ) : ℂ) • pair (s.val 0 / m) (s.val 1 / m) = s.val
  rw [n,e,smul_smul,inv_inv]
  push_cast
  rw [mul_inv_cancel₀ mc,one_smul]

variable {n : ℕ} [NeZero n] (w : Fin 2 → (ZMod n)ˣ)

def toLens : C(ThreeSphere,LensSpace w) :=
  letI := lensAction w
  ⟨project (Cyclic n),continuous_quot_mk⟩

lemma toLens_onto : Function.Surjective (toLens w) := Quot.mk_surjective

lemma same {α β α' β' : ℂ} (h : max ‖α‖ ‖β‖ = 1) (h' : max ‖α'‖ ‖β'‖ = 1) :
    toLens w (round α β h) = toLens w (round α' β' h') ↔
      ∃ g, α = (phase (w 0) g : ℂ) * α' ∧ β = (phase (w 1) g : ℂ) * β' := by
  letI := lensAction w
  have step : toLens w (round α β h) = toLens w (round α' β' h') ↔
      ∃ g, rotatePair w g (round α' β' h') = round α β h := by
    change project (Cyclic n) _ = project (Cyclic n) _ ↔ _
    rw [Quotient.eq]
    exact Iff.rfl
  rw [step]
  constructor
  · rintro ⟨g,e⟩
    refine ⟨g,?_⟩
    set r := ‖pair α β‖ with hr
    set r' := ‖pair α' β'‖ with hr'
    have rp : 0 < r := pair_pos h
    have rp' : 0 < r' := pair_pos h'
    have e0 : (phase (w 0) g : ℂ) * (((r'⁻¹ : ℝ) : ℂ) * α') = ((r⁻¹ : ℝ) : ℂ) * α :=
      congrArg (fun s : ThreeSphere => s.val 0) e
    have e1 : (phase (w 1) g : ℂ) * (((r'⁻¹ : ℝ) : ℂ) * β') = ((r⁻¹ : ℝ) : ℂ) * β :=
      congrArg (fun s : ThreeSphere => s.val 1) e
    have n0 : r'⁻¹ * ‖α'‖ = r⁻¹ * ‖α‖ := by
      have := congrArg norm e0
      simpa only [norm_mul,Circle.norm_coe,one_mul,Complex.norm_real,norm_inv,
        Real.norm_of_nonneg rp.le,Real.norm_of_nonneg rp'.le] using this
    have n1 : r'⁻¹ * ‖β'‖ = r⁻¹ * ‖β‖ := by
      have := congrArg norm e1
      simpa only [norm_mul,Circle.norm_coe,one_mul,Complex.norm_real,norm_inv,
        Real.norm_of_nonneg rp.le,Real.norm_of_nonneg rp'.le] using this
    have k : r'⁻¹ = r⁻¹ := by
      have a := mul_max_of_nonneg ‖α'‖ ‖β'‖ (inv_pos.mpr rp').le
      have b := mul_max_of_nonneg ‖α‖ ‖β‖ (inv_pos.mpr rp).le
      rw [h',mul_one,n0,n1,← b,h,mul_one] at a
      exact a
    have nz : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr rp).ne'
    rw [k] at e0 e1
    exact ⟨mul_left_cancel₀ nz (e0.symm.trans (by ring)),mul_left_cancel₀ nz (e1.symm.trans (by ring))⟩
  · rintro ⟨g,rfl,rfl⟩
    refine ⟨g,?_⟩
    have e : ‖pair ((phase (w 0) g : ℂ) * α') ((phase (w 1) g : ℂ) * β')‖ = ‖pair α' β'‖ := by
      rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two]
    apply Subtype.ext
    ext i : 1
    fin_cases i
    · change (phase (w 0) g : ℂ) * (((‖pair α' β'‖⁻¹ : ℝ) : ℂ) * α') = ((‖pair _ _‖⁻¹ : ℝ) : ℂ) * _
      rw [e]
      exact mul_left_comm _ _ _
    · change (phase (w 1) g : ℂ) * (((‖pair α' β'‖⁻¹ : ℝ) : ℂ) * β') = ((‖pair _ _‖⁻¹ : ℝ) : ℂ) * _
      rw [e]
      exact mul_left_comm _ _ _

lemma roots {a b : ℤ} (e : n = a.natAbs) (h0 : (w 0).val = b) (h1 : (w 1).val = 1) :
    (∀ g, phase (w 1) g ^ a = 1 ∧ phase (w 0) g = phase (w 1) g ^ b) ∧
      ∀ ζ : Circle, ζ ^ a = 1 → ∃ g, phase (w 1) g = ζ := by
  have one (g) : phase (w 1) g = ZMod.toCircle g.toAdd := by rw [phase,h1,one_mul]
  have vanishes : (a : ZMod n) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,e,Int.natCast_natAbs,abs_dvd]
  refine ⟨fun g => ⟨?_,?_⟩,fun ζ h => ?_⟩
  · rw [one,← AddChar.map_zsmul_eq_zpow,zsmul_eq_mul,vanishes,zero_mul,AddChar.map_zero_eq_one]
  · rw [one,← AddChar.map_zsmul_eq_zpow,zsmul_eq_mul,phase,h0]
  have hn : ζ ^ n = 1 := by
    rcases Int.natAbs_eq a with k|k
    · rw [k,zpow_natCast] at h; rwa [e]
    · rw [k,zpow_neg,inv_eq_one,zpow_natCast] at h; rwa [e]
  let u : rootsOfUnity n Circle := ⟨toUnits ζ,by
    rw [mem_rootsOfUnity,← map_pow,hn,map_one]⟩
  obtain ⟨j,hj⟩ := (bijective_rootsOfUnityAddChar (n := n)).2 u
  refine ⟨Multiplicative.ofAdd j,?_⟩
  rw [one]
  exact (ZMod.rootsOfUnityAddChar_val n j).symm.trans (congrArg (fun v : rootsOfUnity n Circle => (v.val : Circle)) hj)

lemma match_up {a b : ℤ} (e : n = a.natAbs) (h0 : (w 0).val = b) (h1 : (w 1).val = 1)
    {α β α' β' : ℂ} (h : max ‖α‖ ‖β‖ = 1) (h' : max ‖α'‖ ‖β'‖ = 1) :
    toLens w (round α β h) = toLens w (round α' β' h') ↔
      ∃ ζ : Circle, ζ ^ a = 1 ∧ α = ((ζ ^ b : Circle) : ℂ) * α' ∧ β = (ζ : ℂ) * β' := by
  have R := roots w e h0 h1
  rw [same]
  constructor
  · rintro ⟨g,l,r⟩
    exact ⟨phase (w 1) g,(R.1 g).1,by rw [← (R.1 g).2]; exact l,r⟩
  · rintro ⟨ζ,k,l,r⟩
    obtain ⟨g,rfl⟩ := R.2 ζ k
    exact ⟨g,by rw [(R.1 g).2]; exact l,r⟩

lemma power_onto {a : ℤ} (ha : a ≠ 0) (v : Circle) : ∃ y : Circle, y ^ a = v := by
  refine ⟨Circle.exp (v.val.arg / a),?_⟩
  rw [← Circle.exp_zsmul,zsmul_eq_mul,mul_div_cancel₀ _ (Int.cast_ne_zero.mpr ha),Circle.exp_arg]

lemma disk_le (u : PlaneDisk) : ‖u.val‖ ≤ 1 := mem_closedBall_zero_iff.mp u.property

lemma thick (b : ℤ) (u : PlaneDisk) (y : Circle) :
    max ‖u.val * ((y ^ b : Circle) : ℂ)‖ ‖(y:ℂ)‖ = 1 := by
  rw [norm_mul,Circle.norm_coe,Circle.norm_coe,mul_one,max_eq_right (disk_le u)]
lemma thick' (c : ℤ) (x : Circle) (v : PlaneDisk) :
    max ‖(x:ℂ)‖ ‖v.val * ((x ^ (-c) : Circle) : ℂ)‖ = 1 := by
  rw [norm_mul,Circle.norm_coe,Circle.norm_coe,mul_one,max_eq_left (disk_le v)]

lemma coe_cont {X : Type*} [TopologicalSpace X] {f : X → Circle} (h : Continuous f) :
    Continuous fun x => (f x : ℂ) := by fun_prop

def first (b : ℤ) : C(PlaneDisk × Circle,LensSpace w) :=
  (toLens w).comp ⟨fun z => round _ _ (thick b z.1 z.2),
    round_cont (f := fun z : PlaneDisk × Circle => z.1.val * ((z.2 ^ b : Circle) : ℂ))
      (g := fun z => (z.2 : ℂ)) ((continuous_subtype_val.comp continuous_fst).mul
        (coe_cont (continuous_snd.zpow b))) (by fun_prop) _⟩
def second (c : ℤ) : C(Circle × PlaneDisk,LensSpace w) :=
  (toLens w).comp ⟨fun z => round _ _ (thick' c z.1 z.2),
    round_cont (f := fun z : Circle × PlaneDisk => (z.1 : ℂ))
      (g := fun z => z.2.val * ((z.1 ^ (-c) : Circle) : ℂ)) (by fun_prop)
      ((continuous_subtype_val.comp continuous_snd).mul
        (coe_cont (continuous_fst.zpow (-c)))) _⟩

def wrapFirst (a : ℤ) : C(PlaneDisk × Circle,PlaneDisk × Circle) := ⟨fun z => (z.1,z.2^a),by fun_prop⟩
def wrapSecond (a : ℤ) : C(Circle × PlaneDisk,Circle × PlaneDisk) := ⟨fun z => (z.1^a,z.2),by fun_prop⟩

lemma wrapFirst_onto {a : ℤ} (ha : a ≠ 0) : Function.Surjective (wrapFirst a) := fun ⟨u,v⟩ => by
  obtain ⟨y,rfl⟩ := power_onto ha v
  exact ⟨(u,y),rfl⟩
lemma wrapSecond_onto {a : ℤ} (ha : a ≠ 0) : Function.Surjective (wrapSecond a) := fun ⟨u,v⟩ => by
  obtain ⟨y,rfl⟩ := power_onto ha u
  exact ⟨(y,v),rfl⟩

lemma first_eq {a b : ℤ} (e : n = a.natAbs) (h0 : (w 0).val = b) (h1 : (w 1).val = 1)
    (z z' : PlaneDisk × Circle) : first w b z = first w b z' ↔ wrapFirst a z = wrapFirst a z' := by
  obtain ⟨u,y⟩ := z
  obtain ⟨u',y'⟩ := z'
  refine (match_up w e h0 h1 (thick b u y) (thick b u' y')).trans ⟨?_,?_⟩
  · rintro ⟨ζ,k,l,r⟩
    have hy : y = ζ * y' := Circle.ext r
    subst hy
    have hu : u = u' := by
      apply Subtype.ext
      refine mul_right_cancel₀ (Circle.coe_ne_zero ((ζ*y')^b)) (l.trans ?_)
      rw [mul_zpow,Circle.coe_mul]
      ring
    subst hu
    exact Prod.ext rfl (by change (ζ*y')^a = y'^a; rw [mul_zpow,k,one_mul])
  · intro h
    have hu : u = u' := congrArg Prod.fst h
    have hy : y^a = y'^a := congrArg Prod.snd h
    subst hu
    refine ⟨y * y'⁻¹,by rw [mul_zpow,inv_zpow,hy,mul_inv_cancel],?_,?_⟩
    · rw [mul_left_comm,← Circle.coe_mul,← mul_zpow,inv_mul_cancel_right]
    · rw [← Circle.coe_mul,inv_mul_cancel_right]

lemma second_eq {a b c d : ℤ} (e : n = a.natAbs) (h0 : (w 0).val = b) (h1 : (w 1).val = 1)
    (det : a*d-b*c = 1) (z z' : Circle × PlaneDisk) :
    second w c z = second w c z' ↔ wrapSecond a z = wrapSecond a z' := by
  obtain ⟨x,v⟩ := z
  obtain ⟨x',v'⟩ := z'
  have turn (ζ : Circle) (k : ζ^a = 1) : (ζ^b)^(-c) = ζ := by
    have : b*(-c) = 1 + a*(-d) := by linarith
    rw [← zpow_mul,this,zpow_add,zpow_mul,k,one_zpow,zpow_one,mul_one]
  refine (match_up w e h0 h1 (thick' c x v) (thick' c x' v')).trans ⟨?_,?_⟩
  · rintro ⟨ζ,k,l,r⟩
    have hx : x = ζ^b * x' := Circle.ext l
    subst hx
    have hv : v = v' := by
      apply Subtype.ext
      refine mul_right_cancel₀ (Circle.coe_ne_zero ((ζ^b*x')^(-c))) (r.trans ?_)
      rw [mul_zpow,turn ζ k,Circle.coe_mul]
      ring
    subst hv
    refine Prod.ext ?_ rfl
    change (ζ^b*x')^a = x'^a
    rw [mul_zpow,← zpow_mul,mul_comm b a,zpow_mul,k,one_zpow,one_mul]
  · intro h
    have hv : v = v' := congrArg Prod.snd h
    have hx : x^a = x'^a := congrArg Prod.fst h
    subst hv
    let t := x * x'⁻¹
    have ht : t^a = 1 := by rw [mul_zpow,inv_zpow,hx,mul_inv_cancel]
    have back : (t^(-c))^b = t := by rw [← zpow_mul,mul_comm,zpow_mul]; exact turn t ht
    refine ⟨t^(-c),by rw [← zpow_mul,mul_comm,zpow_mul,ht,one_zpow],?_,?_⟩
    · rw [back,← Circle.coe_mul,inv_mul_cancel_right]
    · rw [mul_left_comm,← Circle.coe_mul,← mul_zpow,inv_mul_cancel_right]

lemma descend {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [T2Space Y] (k : C(X,Y)) (f : C(X,Z)) (o : Function.Surjective k)
    (h : ∀ x x', k x = k x' → f x = f x') : ∃ F : C(Y,Z), ∀ x, F (k x) = f x := by
  have q : IsQuotientMap k := k.continuous.isClosedMap.isQuotientMap k.continuous o
  exact ⟨q.lift f fun x x' => h x x',fun x => congrArg (fun g : C(X,Z) => g x) (q.lift_comp f fun x x' => h x x')⟩

lemma unit_of_norm {v : PlaneDisk} (h : ‖v.val‖ = 1) : ∃ t : Circle, v = boundaryIn t :=
  ⟨⟨v.val,mem_sphere_zero_iff_norm.mpr h⟩,rfl⟩

lemma cover (b c : ℤ) (t : LensSpace w) : (∃ z, first w b z = t) ∨ ∃ z, second w c z = t := by
  obtain ⟨s,rfl⟩ := toLens_onto w t
  obtain ⟨m,pos,hm,key⟩ := round_onto s
  have mc : (m:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  have nm (z : ℂ) : ‖z / m‖ = ‖z‖ / m := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg pos.le]
  have le0 : ‖s.val 0 / m‖ ≤ 1 := by rw [nm,div_le_one pos,hm]; exact le_max_left _ _
  have le1 : ‖s.val 1 / m‖ ≤ 1 := by rw [nm,div_le_one pos,hm]; exact le_max_right _ _
  rcases max_choice ‖s.val 0‖ ‖s.val 1‖ with h|h
  · right
    let x : Circle := ⟨s.val 0 / m,mem_sphere_zero_iff_norm.mpr (by rw [nm,hm,h,div_self]; rw [← h,← hm]; exact pos.ne')⟩
    let v : PlaneDisk := ⟨s.val 1 / m * ((x^c : Circle) : ℂ),mem_closedBall_zero_iff.mpr (by
      rw [norm_mul,Circle.norm_coe,mul_one]; exact le1)⟩
    refine ⟨(x,v),congrArg (toLens w) (key _ _ (thick' c x v) rfl ?_)⟩
    change s.val 1 / m * ((x^c : Circle) : ℂ) * ((x^(-c) : Circle) : ℂ) = _
    rw [mul_assoc,← Circle.coe_mul,← zpow_add,add_neg_cancel,zpow_zero,Circle.coe_one,mul_one]
  · left
    let y : Circle := ⟨s.val 1 / m,mem_sphere_zero_iff_norm.mpr (by rw [nm,hm,h,div_self]; rw [← h,← hm]; exact pos.ne')⟩
    let u : PlaneDisk := ⟨s.val 0 / m * ((y^(-b) : Circle) : ℂ),mem_closedBall_zero_iff.mpr (by
      rw [norm_mul,Circle.norm_coe,mul_one]; exact le0)⟩
    refine ⟨(u,y),congrArg (toLens w) (key _ _ (thick b u y) ?_ rfl)⟩
    change s.val 0 / m * ((y^(-b) : Circle) : ℂ) * ((y^b : Circle) : ℂ) = _
    rw [mul_assoc,← Circle.coe_mul,← zpow_add,neg_add_cancel,zpow_zero,Circle.coe_one,mul_one]

lemma seam {a b c d : ℤ} (e : n = a.natAbs) (h0 : (w 0).val = b) (h1 : (w 1).val = 1)
    (det : a*d-b*c = 1) (z : Circle) (y : Circle) : ∃ x v, first w b (boundaryIn z,y) = second w c (x,v) ∧
      x^a = z^a*(y^a)^b ∧ v = boundaryIn (z^c*(y^a)^d) := by
  refine ⟨z*y^b,boundaryIn (z^c*(y^a)^d),?_,?_,rfl⟩
  · refine (match_up w e h0 h1 (thick b _ _) (thick' c _ _)).mpr ⟨1,one_zpow a,?_,?_⟩
    · rw [one_zpow,Circle.coe_one,one_mul,Circle.coe_mul]; rfl
    · rw [Circle.coe_one,one_mul]
      change (y:ℂ) = ((z^c*(y^a)^d : Circle) : ℂ) * (((z*y^b)^(-c) : Circle) : ℂ)
      rw [← Circle.coe_mul]
      have q : a*d+b*(-c) = 1 := by linarith
      have : z^c*(y^a)^d*(z*y^b)^(-c) = y := by
        rw [mul_zpow,← zpow_mul,← zpow_mul,mul_mul_mul_comm,← zpow_add,← zpow_add,q,
          add_neg_cancel,zpow_zero,one_mul,zpow_one]
      rw [this]
  · rw [mul_zpow,← zpow_mul,← zpow_mul,mul_comm b a]

/-- For determinant one the glued solid tori are a quotient of the three-sphere. -/
theorem glued {a b c d : ℤ} (e : n = a.natAbs) (h0 : (w 0).val = b) (h1 : (w 1).val = 1)
    (ha : a ≠ 0) (det : a*d-b*c = 1) :
    Nonempty (exercise_7_3_126_space a b c d (.inl det) ≃ₜ LensSpace w) := by
  letI : T2Space (LensSpace w) := (example_9_3_4_bundle w).2
  obtain ⟨p,hp⟩ := descend (wrapFirst a) (first w b) (wrapFirst_onto ha)
    fun z z' => (first_eq w e h0 h1 z z').mpr
  obtain ⟨q,hq⟩ := descend (wrapSecond a) (second w c) (wrapSecond_onto ha)
    fun z z' => (second_eq w e h0 h1 det z z').mpr
  have left (x x') (h : p x = p x') : x = x' := by
    obtain ⟨z,rfl⟩ := wrapFirst_onto ha x
    obtain ⟨z',rfl⟩ := wrapFirst_onto ha x'
    rw [hp,hp] at h
    exact (first_eq w e h0 h1 z z').mp h
  have right (x x') (h : q x = q x') : x = x' := by
    obtain ⟨z,rfl⟩ := wrapSecond_onto ha x
    obtain ⟨z',rfl⟩ := wrapSecond_onto ha x'
    rw [hq,hq] at h
    exact (second_eq w e h0 h1 det z z').mp h
  have agree (z v : Circle) : p (boundaryIn z,v) = q (z^a*v^b,boundaryIn (z^c*v^d)) := by
    obtain ⟨y,rfl⟩ := power_onto ha v
    obtain ⟨x,v,l,r,rfl⟩ := seam w e h0 h1 det z y
    exact (hp (boundaryIn z,y)).trans (l.trans ((hq _).symm.trans (congrArg q (Prod.ext r rfl))))
  refine (pushModel (f := firstSeam) (g := secondSeam a b c d) p q
    (funext fun t => agree t.1 t.2) (fun x x' h => congrArg _ (left x x' h))
    (fun x x' h => congrArg _ (right x x' h)) ?_ ?_).elim fun E _ => ⟨E⟩
  · intro x y h
    have edge : ∃ z : Circle, x.1 = boundaryIn z := by
      obtain ⟨⟨u,s⟩,rfl⟩ := wrapFirst_onto ha x
      obtain ⟨⟨t,v⟩,rfl⟩ := wrapSecond_onto ha y
      rw [hp,hq] at h
      obtain ⟨ζ,-,l,-⟩ := (match_up w e h0 h1 (thick b u s) (thick' c t v)).mp h
      apply unit_of_norm
      have := congrArg norm l
      simp only [norm_mul,Circle.norm_coe,mul_one] at this
      exact this
    obtain ⟨u,v⟩ := x
    obtain ⟨z,hz⟩ := edge
    change u = boundaryIn z at hz
    subst hz
    rw [right _ _ (h.symm.trans (agree z v))]
    exact pushCommutes firstSeam (secondSeam a b c d) (z,v)
  · intro t
    exact (cover w b c t).imp (fun ⟨z,h⟩ => ⟨_,(hp z).trans h⟩) fun ⟨z,h⟩ => ⟨_,(hq z).trans h⟩

def flipDisk : PlaneDisk ≃ₜ PlaneDisk where
  toFun v := ⟨starRingEnd ℂ v.val,by
    rw [mem_closedBall_zero_iff,Complex.norm_conj]; exact disk_le v⟩
  invFun v := ⟨starRingEnd ℂ v.val,by
    rw [mem_closedBall_zero_iff,Complex.norm_conj]; exact disk_le v⟩
  left_inv v := Subtype.ext (Complex.conj_conj _)
  right_inv v := Subtype.ext (Complex.conj_conj _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma flipDisk_edge (z : Circle) : flipDisk (boundaryIn z) = boundaryIn z⁻¹ :=
  Subtype.ext (show starRingEnd ℂ (z:ℂ) = ((z⁻¹ : Circle) : ℂ) from (Circle.coe_inv_eq_conj z).symm)

lemma regluePush {A X Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y']
    (f : A → X) (g : A → Y) (g' : A → Y') (K : Y ≃ₜ Y') (h : ∀ a, K (g a) = g' a) :
    Nonempty (Pushout f g ≃ₜ Pushout f g') := by
  let F := pushDesc f g (pushLeft f g') ((pushRight f g').comp K)
    (funext fun a => (pushCommutes f g' a).trans (congrArg _ (h a).symm))
  let G := pushDesc f g' (pushLeft f g) ((pushRight f g).comp K.symm)
    (funext fun a => (pushCommutes f g a).trans (congrArg _ ((K.symm_apply_eq.mpr (h a).symm).symm)))
  refine ⟨⟨⟨F,G,fun z => ?_,fun z => ?_⟩,F.continuous,G.continuous⟩⟩
  · induction z using Quot.ind with
    | _ z =>
      rcases z with x|y
      · rfl
      · exact congrArg (pushRight f g) (K.symm_apply_apply y)
  · induction z using Quot.ind with
    | _ z =>
      rcases z with x|y
      · rfl
      · exact congrArg (pushRight f g') (K.apply_symm_apply y)

lemma flipped {a b c d : ℤ} (det : a*d-b*c = -1) (det' : a*(-d)-b*(-c) = 1) :
    Nonempty (exercise_7_3_126_space a b c d (.inr det) ≃ₜ
      exercise_7_3_126_space a b (-c) (-d) (.inl det')) := by
  refine regluePush _ _ _ ((Homeomorph.refl Circle).prodCongr flipDisk) fun z => ?_
  refine Prod.ext rfl ((flipDisk_edge _).trans (congrArg boundaryIn ?_))
  change (z.1^c*z.2^d)⁻¹ = z.1^(-c)*z.2^(-d)
  rw [mul_inv,zpow_neg,zpow_neg]

end LensGluing
open LensGluing

-- `ha : a ≠ 0` added because of Errata Laures-028.
/-- The two glued solid tori are the lens space of order `|a|` with weights `b` and `1`. -/
theorem p161_l08_lens_corrected (a b c d : ℤ) (h : a*d-b*c = 1 ∨ a*d-b*c = -1) (ha : a ≠ 0) :
    letI : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.mpr ha⟩
    ∃ w : Fin 2 → (ZMod a.natAbs)ˣ, (w 0).val = b ∧ (w 1).val = 1 ∧
      Nonempty (exercise_7_3_126_space a b c d h ≃ₜ LensSpace w) := by
  letI : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.mpr ha⟩
  have vanishes : (a : ZMod a.natAbs) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_natAbs,abs_dvd]
  have unit : IsUnit (b : ZMod a.natAbs) := by
    have bez : IsCoprime b a := by
      rcases h with h|h
      · exact ⟨-c,d,by linarith⟩
      · exact ⟨c,-d,by linarith⟩
    have r := bez.intCast (R := ZMod a.natAbs)
    rwa [vanishes,isCoprime_zero_right] at r
  let w : Fin 2 → (ZMod a.natAbs)ˣ := ![unit.unit,1]
  refine ⟨w,unit.unit_spec,rfl,?_⟩
  rcases h with h|h
  · exact glued w rfl unit.unit_spec rfl ha h
  · have h' : a*(-d)-b*(-c) = 1 := by linarith
    obtain ⟨E⟩ := flipped h h'
    obtain ⟨F⟩ := glued w rfl unit.unit_spec rfl ha h'
    exact ⟨E.trans F⟩
abbrev SolidTorusGluingIsLens := p161_l08_lens_corrected

/-- With first entry zero the glued space has infinite fundamental group, so it is no lens space. -/
theorem p161_l08_lens_counterexample (b c d : ℤ) (h : 0*d-b*c = 1 ∨ 0*d-b*c = -1)
    {n : ℕ} [NeZero n] (w : Fin 2 → (ZMod n)ˣ) :
    IsEmpty (exercise_7_3_126_space 0 b c d h ≃ₜ LensSpace w) := by
  refine ⟨fun E => ?_⟩
  let x : exercise_7_3_126_space 0 b c d h := pushLeft firstSeam (secondSeam 0 b c d) (firstSeam 1)
  obtain ⟨φ⟩ := exercise_7_3_126_group 0 b c d h x
  let ψ := (corollary_7_1_17 E.toHomotopyEquiv x).trans (exercise_9_3_157 w (E x))
  letI : Finite (ZMod n) := inferInstance
  have f : Finite (Multiplicative (ZMod (0:ℤ).natAbs)) := Finite.of_equiv (Cyclic n) (ψ.symm.trans φ).toEquiv
  exact not_finite_iff_infinite.mpr (inferInstanceAs (Infinite ℤ)) (Finite.of_equiv _ (Multiplicative.toAdd : _ ≃ ZMod (0:ℤ).natAbs))
abbrev ZeroGluingIsNotLens := @p161_l08_lens_counterexample

end Laures.ABasicCourseInTopology.Chapter09
