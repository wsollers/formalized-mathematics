import Laures.ABasicCourseInTopology.Chapter09.Lens
import Laures.ABasicCourseInTopology.Chapter04.Digits
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.ComputeDegree

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter07 Set Topology
open scoped ContinuousMap

namespace Trefoil

/-- The positive solution of `u t⁴ + v t⁶ = 1` depends continuously on the coefficients. -/
lemma weight {Y : Type*} [TopologicalSpace Y] {u v : Y → ℝ} (hu : Continuous u) (hv : Continuous v)
    (pu : ∀ y, 0 ≤ u y) (pv : ∀ y, 0 ≤ v y) (pos : ∀ y, 0 < u y + v y) :
    ∃ t : Y → ℝ, Continuous t ∧ ∀ y, 0 < t y ∧ u y * t y ^ 4 + v y * t y ^ 6 = 1 ∧
      ∀ s, 0 < s → u y * s ^ 4 + v y * s ^ 6 = 1 → s = t y := by
  let F (y : Y) (s : ℝ) := u y * s ^ 4 + v y * s ^ 6
  have mono : ∀ y a b, 0 ≤ a → a < b → F y a < F y b := by
    intro y a b ha h
    have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ h ha (by norm_num)
    have h6 : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ h ha (by norm_num)
    have q := pos y
    by_cases z : u y = 0
    · have : 0 < v y := by linarith
      change u y * a ^ 4 + v y * a ^ 6 < u y * b ^ 4 + v y * b ^ 6
      rw [z]; nlinarith
    · have : 0 < u y := lt_of_le_of_ne (pu y) (Ne.symm z)
      change u y * a ^ 4 + v y * a ^ 6 < u y * b ^ 4 + v y * b ^ 6
      nlinarith [pv y]
  have ex : ∀ y, ∃ t, 0 < t ∧ F y t = 1 := by
    intro y
    have q := pos y
    let m := 1 + (u y + v y)⁻¹
    have m1 : 1 ≤ m := by have := inv_pos.mpr q; simp only [m]; linarith
    have big : 1 ≤ F y m := by
      have a4 : m ≤ m ^ 4 := le_self_pow₀ m1 (by norm_num)
      have a6 : m ≤ m ^ 6 := le_self_pow₀ m1 (by norm_num)
      have : (u y + v y) * m = (u y + v y) + 1 := by simp only [m]; field_simp
      calc (1:ℝ) ≤ u y * m + v y * m := by linarith
        _ ≤ F y m := add_le_add (mul_le_mul_of_nonneg_left a4 (pu y)) (mul_le_mul_of_nonneg_left a6 (pv y))
    have c : ContinuousOn (F y) (Icc 0 m) := by fun_prop
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc (by linarith : (0:ℝ) ≤ m) c
      (show (1:ℝ) ∈ Icc (F y 0) (F y m) from ⟨by simp [F],big⟩)
    refine ⟨t,lt_of_le_of_ne ht.1 fun z => ?_,e⟩
    rw [← z] at e
    simp [F] at e
  choose t ht e using ex
  refine ⟨t,continuous_iff_continuousAt.mpr fun y => tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩,
    fun y => ⟨ht y,e y,fun s hs k => ?_⟩⟩
  · rcases lt_or_ge a 0 with n | n
    · exact .of_forall fun z => n.trans (ht z)
    · have c : Continuous fun z => F z a := by fun_prop
      filter_upwards [c.continuousAt.eventually_lt_const ((mono y a _ n ha).trans_eq (e y))] with z hz
      by_contra k
      rcases (not_lt.mp k).eq_or_lt with k | k
      · rw [← k,e z] at hz; exact lt_irrefl _ hz
      · exact absurd (hz.trans_eq (e z).symm) (mono z _ _ (ht z).le k).not_gt
  · have c : Continuous fun z => F z b := by fun_prop
    filter_upwards [c.continuousAt.eventually_const_lt ((e y).symm.trans_lt (mono y _ b (ht y).le hb))] with z hz
    by_contra k
    rcases (not_lt.mp k).eq_or_lt with k | k
    · rw [k,e z] at hz; exact lt_irrefl _ hz
    · exact absurd ((e z).trans_lt hz) (mono z _ _ ((ht y).trans hb).le k).not_gt
  · rcases lt_trichotomy s (t y) with l | l | l
    · exact absurd (k.trans (e y).symm) (mono y _ _ hs.le l).ne
    · exact l
    · exact absurd ((e y).trans k.symm) (mono y _ _ (ht y).le l).ne

abbrev Triple := Fin 3 → ℂ
def coA (x : Triple) : ℂ := -(∑ i, x i ^ 2) / 2
def coB (x : Triple) : ℂ := -∏ i, x i
lemma coA_cont : Continuous coA := by unfold coA; fun_prop
lemma coB_cont : Continuous coB := by unfold coB; fun_prop

lemma factor {x : Triple} (h : ∑ i, x i = 0) (t : ℂ) :
    t ^ 3 + coA x * t + coB x = (t - x 0) * (t - x 1) * (t - x 2) := by
  rw [Fin.sum_univ_three] at h
  have e : x 2 = -x 0 - x 1 := by linear_combination h
  simp only [coA,coB,Fin.sum_univ_three,Fin.prod_univ_three,e]
  ring

lemma discriminant {x : Triple} (h : ∑ i, x i = 0) :
    4 * coA x ^ 3 + 27 * coB x ^ 2 = -((x 0 - x 1) * (x 1 - x 2) * (x 0 - x 2)) ^ 2 := by
  rw [Fin.sum_univ_three] at h
  have e : x 2 = -x 0 - x 1 := by linear_combination h
  simp only [coA,coB,Fin.sum_univ_three,Fin.prod_univ_three,e]
  ring

lemma distinct {x : Triple} : Function.Injective x ↔ (x 0 - x 1) * (x 1 - x 2) * (x 0 - x 2) ≠ 0 := by
  rw [Ne,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero]
  constructor
  · rintro h ((e|e)|e) <;> exact absurd (h e) (by decide)
  · intro h i j e
    push Not at h
    obtain ⟨⟨a,b⟩,c⟩ := h
    fin_cases i <;> fin_cases j
    exacts [rfl,absurd e a,absurd e c,absurd e.symm a,rfl,absurd e b,absurd e.symm c,
      absurd e.symm b,rfl]

def atCo (a b : ℂ) (h : ‖a‖^2 + ‖b‖^2 = 1) : ThreeSphere :=
  ⟨WithLp.toLp 2 ![a,b],by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simpa using h⟩
lemma atCo_zero {a b : ℂ} (h) : (atCo a b h).val 0 = a := rfl
lemma atCo_one {a b : ℂ} (h) : (atCo a b h).val 1 = b := rfl
lemma onSphere (s : ThreeSphere) : ‖s.val 0‖^2 + ‖s.val 1‖^2 = 1 := by
  rw [← Fin.sum_univ_two (fun i => ‖s.val i‖^2),← EuclideanSpace.norm_sq_eq,s.property,one_pow]
lemma sphere_ext {s t : ThreeSphere} (a : s.val 0 = t.val 0) (b : s.val 1 = t.val 1) : s = t :=
  Subtype.ext (by ext i : 1; fin_cases i; exacts [a,b])
lemma atCo_cont {Y : Type*} [TopologicalSpace Y] {f g : Y → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y, ‖f y‖^2 + ‖g y‖^2 = 1) : Continuous fun y => atCo (f y) (g y) (h y) := by
  refine ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp (continuous_pi fun i => ?_)).subtype_mk _
  fin_cases i
  · exact hf
  · exact hg

/-- The discriminant of the cubic `t³ + at + b`. -/
def disc (s : ThreeSphere) : ℂ := 4 * s.val 0 ^ 3 + 27 * s.val 1 ^ 2
lemma coord_cont (i : Fin 2) : Continuous fun s : ThreeSphere => s.val i :=
  (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp continuous_subtype_val
lemma disc_cont : Continuous disc :=
  (continuous_const.mul ((coord_cont 0).pow 3)).add (continuous_const.mul ((coord_cont 1).pow 2))

abbrev Roots := {x : Triple // ∑ i, x i = 0 ∧ ‖coA x‖^2 + ‖coB x‖^2 = 1}

lemma root_small {a b t : ℂ} (h : ‖a‖^2 + ‖b‖^2 = 1) (e : t ^ 3 + a * t + b = 0) : ‖t‖ ≤ 2 := by
  have a1 : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a,sq_nonneg ‖b‖]
  have b1 : ‖b‖ ≤ 1 := by nlinarith [norm_nonneg b,sq_nonneg ‖a‖]
  have k : ‖t‖^3 ≤ ‖t‖ + 1 := by
    rw [← norm_pow,show t^3 = -(a*t+b) by linear_combination e,norm_neg]
    refine (norm_add_le _ _).trans (add_le_add ?_ b1)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) a1
  by_contra n
  push Not at n
  nlinarith [mul_pos (sub_pos.mpr n) (sub_pos.mpr n),sq_nonneg ‖t‖]

lemma root_zero {x : Triple} (h : ∑ i, x i = 0) (i : Fin 3) : x i ^ 3 + coA x * x i + coB x = 0 := by
  rw [factor h]
  fin_cases i <;> simp

instance : CompactSpace Roots := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_univ_pi fun _ : Fin 3 => isCompact_closedBall (0:ℂ) 2).of_isClosed_subset ?_ ?_
  · exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq ((coA_cont.norm.pow 2).add (coB_cont.norm.pow 2)) continuous_const)
  · intro x hx i _
    simpa using root_small hx.2 (root_zero hx.1 i)

def coeffs (x : Roots) : ThreeSphere := atCo (coA x.val) (coB x.val) x.property.2
lemma coeffs_cont : Continuous coeffs :=
  atCo_cont (coA_cont.comp continuous_subtype_val) (coB_cont.comp continuous_subtype_val) _

lemma coeffs_onto : Function.Surjective coeffs := by
  intro s
  set a := s.val 0 with ha
  set b := s.val 1 with hb
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (Polynomial.X^3 + Polynomial.C a * Polynomial.X + Polynomial.C b) (by
    have : (Polynomial.X^3 + Polynomial.C a * Polynomial.X + Polynomial.C b).degree = 3 := by compute_degree!
    rw [this]; decide)
  have hx : x^3 + a*x + b = 0 := by simpa [Polynomial.IsRoot] using hx
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (-3*x^2-4*a) (show 0 < 2 by norm_num)
  let y : Triple := ![x,(-x+d)/2,(-x-d)/2]
  have y0 : ∑ i, y i = 0 := by rw [Fin.sum_univ_three]; change x + (-x+d)/2 + (-x-d)/2 = 0; ring
  have yA : coA y = a := by
    rw [coA,Fin.sum_univ_three]
    change -(x^2 + ((-x+d)/2)^2 + ((-x-d)/2)^2)/2 = a
    linear_combination (-1/4:ℂ)*hd
  have yB : coB y = b := by
    rw [coB,Fin.prod_univ_three]
    change -(x * ((-x+d)/2) * ((-x-d)/2)) = b
    linear_combination (x/4)*hd - hx
  exact ⟨⟨y,y0,by rw [yA,yB]; exact onSphere s⟩,sphere_ext yA yB⟩

def good : Set ThreeSphere := {s | disc s ≠ 0}
lemma good_open : IsOpen good := isOpen_ne_fun disc_cont continuous_const

lemma disc_coeffs (x : Roots) : disc (coeffs x) =
    -((x.val 0 - x.val 1) * (x.val 1 - x.val 2) * (x.val 0 - x.val 2)) ^ 2 :=
  discriminant x.property.1

/-- Ordered triples of distinct roots. -/
abbrev Marked := ↥(coeffs ⁻¹' good)
lemma marked_iff (x : Roots) : coeffs x ∈ good ↔ Function.Injective x.val := by
  rw [distinct]
  change disc (coeffs x) ≠ 0 ↔ _
  rw [disc_coeffs]
  simp

def project : Marked → good := good.restrictPreimage coeffs
lemma project_quotient : IsQuotientMap project :=
  (coeffs_cont.isClosedMap.restrictPreimage good).isQuotientMap
    (coeffs_cont.restrictPreimage) (restrictPreimage_surjective _ coeffs_onto)

instance : MulAction (Equiv.Perm (Fin 3)) Marked where
  smul σ x := ⟨⟨x.val.val ∘ σ.symm,(Equiv.sum_comp σ.symm x.val.val).trans x.val.property.1,by
      have a : coA (x.val.val ∘ σ.symm) = coA x.val.val := by
        unfold coA
        rw [← Equiv.sum_comp σ.symm (fun i => x.val.val i ^ 2)]
        rfl
      have b : coB (x.val.val ∘ σ.symm) = coB x.val.val := by
        unfold coB
        rw [← Equiv.prod_comp σ.symm x.val.val]
        rfl
      rw [a,b]
      exact x.val.property.2⟩,
    (marked_iff _).mpr (((marked_iff _).mp x.property).comp σ.symm.injective)⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma smul_val (σ : Equiv.Perm (Fin 3)) (x : Marked) (i) : (σ • x).val.val i = x.val.val (σ.symm i) := rfl

instance : ContinuousConstSMul (Equiv.Perm (Fin 3)) Marked where
  continuous_const_smul σ := by
    refine ((continuous_pi fun i => ?_).subtype_mk _).subtype_mk _
    exact (continuous_apply (σ.symm i)).comp (continuous_subtype_val.comp continuous_subtype_val)

instance : IsCancelSMul (Equiv.Perm (Fin 3)) Marked where
  right_cancel' σ τ x h := by
    have k : ∀ i, σ.symm i = τ.symm i := fun i =>
      (marked_iff _).mp x.property (congrFun (congrArg (fun y : Marked => y.val.val) h) i)
    exact Equiv.symm_bijective.injective (Equiv.ext k)

instance : LocallyCompactSpace Marked := (good_open.preimage coeffs_cont).locallyCompactSpace

lemma fibre {x y : Marked} : project x = project y ↔ x ∈ MulAction.orbit (Equiv.Perm (Fin 3)) y := by
  constructor
  · intro h
    have e := congrArg Subtype.val h
    have a : coA x.val.val = coA y.val.val := congrArg (fun s : ThreeSphere => s.val 0) e
    have b : coB x.val.val = coB y.val.val := congrArg (fun s : ThreeSphere => s.val 1) e
    have ex : ∀ i, ∃ j, x.val.val i = y.val.val j := by
      intro i
      have r := root_zero x.val.property.1 i
      rw [a,b,factor y.val.property.1,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero] at r
      rcases r with (r|r)|r
      exacts [⟨0,r⟩,⟨1,r⟩,⟨2,r⟩]
    choose τ hτ using ex
    have inj : Function.Injective τ := fun i j k =>
      (marked_iff _).mp x.property (by rw [hτ,hτ,k])
    let σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp inj)
    exact ⟨σ.symm,Subtype.ext (Subtype.ext (funext fun i => (hτ i).symm))⟩
  · rintro ⟨σ,rfl⟩
    refine Subtype.ext (sphere_ext ?_ ?_)
    · change coA (y.val.val ∘ σ.symm) = coA y.val.val
      unfold coA
      rw [← Equiv.sum_comp σ.symm (fun i => y.val.val i ^ 2)]
      rfl
    · change coB (y.val.val ∘ σ.symm) = coB y.val.val
      unfold coB
      rw [← Equiv.prod_comp σ.symm y.val.val]
      rfl

theorem covering : IsQuotientCoveringMap project (Equiv.Perm (Fin 3)) :=
  project_quotient.isQuotientCoveringMap_of_properlyDiscontinuousSMul fibre

abbrev Free := {x : Triple // ∑ i, x i = 0 ∧ Function.Injective x}

instance : PathConnectedSpace Free := by
  refine (pathConnectedSpace_iff _).mpr ⟨⟨⟨![0,1,-1],by simp [Fin.sum_univ_three],
    distinct.mpr (by simp)⟩⟩,fun x y => ?_⟩
  let line (z : ℂ) : Triple := fun i => x.val i + z * (y.val i - x.val i)
  let bad : Set ℂ := ⋃ i, ⋃ j, {z | i ≠ j ∧ line z i = line z j}
  have small : bad.Countable := by
    refine countable_iUnion fun i => countable_iUnion fun j => (Set.Subsingleton.finite ?_).countable
    rintro z ⟨n,hz⟩ w ⟨-,hw⟩
    have d : x.val i - x.val j ≠ 0 := sub_ne_zero.mpr fun e => n (x.property.2 e)
    have hz' : (x.val i - x.val j) + z * ((y.val i - x.val i) - (y.val j - x.val j)) = 0 := by
      have : x.val i + z * (y.val i - x.val i) = x.val j + z * (y.val j - x.val j) := hz
      linear_combination this
    have hw' : (x.val i - x.val j) + w * ((y.val i - x.val i) - (y.val j - x.val j)) = 0 := by
      have : x.val i + w * (y.val i - x.val i) = x.val j + w * (y.val j - x.val j) := hw
      linear_combination this
    have c : (y.val i - x.val i) - (y.val j - x.val j) ≠ 0 := by
      intro e
      rw [e,mul_zero,add_zero] at hz'
      exact d hz'
    exact mul_right_cancel₀ c (by linear_combination hz' - hw')
  have inj : ∀ z, z ∈ badᶜ → Function.Injective (line z) := by
    intro z hz i j e
    by_contra n
    exact hz (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,n,e⟩⟩)
  have out : ∀ z, Function.Injective (line z) → z ∈ badᶜ := by
    intro z hz h
    obtain ⟨i,h⟩ := mem_iUnion.mp h
    obtain ⟨j,n,e⟩ := mem_iUnion.mp h
    exact n (hz e)
  have l0 : line 0 = x.val := by funext i; simp [line]
  have l1 : line 1 = y.val := by funext i; simp [line]
  have P := small.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have J := P.joinedIn 0 (out 0 (by rw [l0]; exact x.property.2)) 1
    (out 1 (by rw [l1]; exact y.property.2))
  let f : ↥badᶜ → Free := fun z => ⟨line z.val,by
    simp only [line,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,x.property.1,
      y.property.1]
    ring,inj z.val z.property⟩
  have fc : Continuous f := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fun_prop
  have K := (joinedIn_iff_joined (out 0 (by rw [l0]; exact x.property.2))
    (out 1 (by rw [l1]; exact y.property.2))).mp J
  have e0 : f ⟨0,out 0 (by rw [l0]; exact x.property.2)⟩ = x := Subtype.ext l0
  have e1 : f ⟨1,out 1 (by rw [l1]; exact y.property.2)⟩ = y := Subtype.ext l1
  have := K.map fun p => p.map fc
  rwa [e0,e1] at this

lemma coA_scale (t : ℝ) (x : Triple) : coA (fun i => (t:ℂ) * x i) = (t:ℂ)^2 * coA x := by
  simp only [coA,Fin.sum_univ_three]; ring
lemma coB_scale (t : ℝ) (x : Triple) : coB (fun i => (t:ℂ) * x i) = (t:ℂ)^3 * coB x := by
  simp only [coB,Fin.prod_univ_three]; ring

instance : PathConnectedSpace Marked := by
  have pos : ∀ x : Free, 0 < ‖coA x.val‖^2 + ‖coB x.val‖^2 := by
    intro x
    by_contra n
    have a : coA x.val = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖coA x.val‖,sq_nonneg ‖coB x.val‖])
    have b : coB x.val = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖coA x.val‖,sq_nonneg ‖coB x.val‖])
    have z : ∀ i, x.val i = 0 := fun i => by
      have := root_zero x.property.1 i
      rw [a,b] at this
      simpa using this
    exact absurd (x.property.2 ((z 0).trans (z 1).symm)) (by decide)
  obtain ⟨t,tc,ht⟩ := weight (Y := Free) (u := fun x => ‖coA x.val‖^2) (v := fun x => ‖coB x.val‖^2)
    ((coA_cont.comp continuous_subtype_val).norm.pow 2) ((coB_cont.comp continuous_subtype_val).norm.pow 2)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) pos
  let g : Free → Marked := fun x => ⟨⟨fun i => (t x:ℂ) * x.val i,
      by rw [← Finset.mul_sum,x.property.1,mul_zero],by
        rw [coA_scale,coB_scale,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos (ht x).1]
        linear_combination (ht x).2.1⟩,(marked_iff _).mpr fun i j e =>
          x.property.2 (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ht x).1.ne') e)⟩
  have gc : Continuous g := by
    refine ((continuous_pi fun i => ?_).subtype_mk _).subtype_mk _
    exact (Complex.continuous_ofReal.comp tc).mul ((continuous_apply i).comp continuous_subtype_val)
  refine Function.Surjective.pathConnectedSpace (f := g) (fun m => ?_) gc
  let x : Free := ⟨m.val.val,m.val.property.1,(marked_iff _).mp m.property⟩
  have one : t x = 1 := ((ht x).2.2 1 one_pos (by
    simpa using m.val.property.2)).symm
  refine ⟨x,Subtype.ext (Subtype.ext (funext fun i => ?_))⟩
  change (t x:ℂ) * m.val.val i = m.val.val i
  rw [one,Complex.ofReal_one,one_mul]

/-- The complement of the discriminant maps onto the symmetric group of the three roots. -/
theorem onto_symmetric (s : good) : ∃ φ : FundamentalGroup good s →* (Equiv.Perm (Fin 3))ᵐᵒᵖ,
    Function.Surjective φ := by
  obtain ⟨x,hx⟩ := project_quotient.surjective s
  exact ⟨covering.fundamentalGroupToMulOpposite ⟨x,hx⟩,
    covering.fundamentalGroupToMulOpposite_surjective ⟨x,hx⟩⟩

lemma noncommuting (s : good) : ∃ a b : FundamentalGroup good s, a * b ≠ b * a := by
  obtain ⟨φ,h⟩ := onto_symmetric s
  obtain ⟨a,ha⟩ := h (.op (Equiv.swap 0 1))
  obtain ⟨b,hb⟩ := h (.op (Equiv.swap 1 2))
  refine ⟨a,b,fun e => ?_⟩
  have k := congrArg (fun z => (φ z).unop) e
  simp only [map_mul,ha,hb,MulOpposite.unop_mul,MulOpposite.unop_op] at k
  exact absurd k (by decide)

/-- The common size of the repeated root on the sphere. -/
lemma radius_exists : ∃ r : ℝ, 0 < r ∧ 9 * r ^ 4 + 4 * r ^ 6 = 1 ∧
    ∀ s, 0 < s → 9 * s ^ 4 + 4 * s ^ 6 = 1 → s = r := by
  obtain ⟨t,-,h⟩ := weight (Y := Unit) (u := fun _ => 9) (v := fun _ => 4) continuous_const
    continuous_const (by norm_num) (by norm_num) (by norm_num)
  exact ⟨t (),h ()⟩
def radius := radius_exists.choose
lemma radius_pos : 0 < radius := radius_exists.choose_spec.1
lemma radius_eq : 9 * radius ^ 4 + 4 * radius ^ 6 = 1 := radius_exists.choose_spec.2.1
lemma radius_unique {s : ℝ} (h : 0 < s) (e : 9 * s ^ 4 + 4 * s ^ 6 = 1) : s = radius :=
  radius_exists.choose_spec.2.2 s h e

lemma knot_norm (z : Circle) :
    ‖-3 * ((radius:ℂ) * z) ^ 2‖ ^ 2 + ‖2 * ((radius:ℂ) * z) ^ 3‖ ^ 2 = 1 := by
  simp only [norm_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos radius_pos,Circle.norm_coe,mul_one,Complex.norm_ofNat]
  linear_combination radius_eq

/-- The trefoil: cubics with a double root `t` and a simple root `-2t`. -/
def knot : C(Circle,ThreeSphere) where
  toFun z := atCo (-3 * ((radius:ℂ) * z) ^ 2) (2 * ((radius:ℂ) * z) ^ 3) (knot_norm z)
  continuous_toFun := atCo_cont (by fun_prop) (by fun_prop) knot_norm

lemma knot_injective : Function.Injective knot := by
  intro z w h
  have rc : (radius:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr radius_pos.ne'
  have a : -3 * ((radius:ℂ) * z) ^ 2 = -3 * ((radius:ℂ) * w) ^ 2 :=
    congrArg (fun s : ThreeSphere => s.val 0) h
  have b : 2 * ((radius:ℂ) * z) ^ 3 = 2 * ((radius:ℂ) * w) ^ 3 :=
    congrArg (fun s : ThreeSphere => s.val 1) h
  have n : ((radius:ℂ) * w) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero rc w.coe_ne_zero)
  have a' : ((radius:ℂ) * z) ^ 2 = ((radius:ℂ) * w) ^ 2 := by linear_combination (-1/3:ℂ) * a
  have e : (radius:ℂ) * z = (radius:ℂ) * w := mul_right_cancel₀ n (by
    linear_combination (1/2:ℂ) * b - ((radius:ℂ) * z) * a')
  exact Circle.ext (mul_left_cancel₀ rc e)

lemma knot_range : range knot = goodᶜ := by
  ext s
  constructor
  · rintro ⟨z,rfl⟩
    refine not_not.mpr ?_
    change 4 * (-3 * ((radius:ℂ) * z) ^ 2) ^ 3 + 27 * (2 * ((radius:ℂ) * z) ^ 3) ^ 2 = 0
    ring
  · intro h
    have h : disc s = 0 := not_not.mp h
    set a := s.val 0 with ha
    set b := s.val 1 with hb
    have h : 4 * a ^ 3 + 27 * b ^ 2 = 0 := h
    have n := onSphere s
    rw [← ha,← hb] at n
    have a0 : a ≠ 0 := by
      intro z
      rw [z] at h n
      have : b = 0 := by simpa using h
      simp [this] at n
    let t := -3 * b / (2 * a)
    have ta : -3 * t ^ 2 = a := by
      simp only [t]
      field_simp
      linear_combination (-1:ℂ) * h
    have tb : 2 * t ^ 3 = b := by
      simp only [t]
      field_simp
      linear_combination (-b) * h
    have t0 : t ≠ 0 := by
      intro z
      rw [z] at ta
      exact a0 (by simpa using ta.symm)
    have size : ‖t‖ = radius := by
      refine radius_unique (norm_pos_iff.mpr t0) ?_
      rw [← ta,← tb] at n
      simp only [norm_mul,norm_pow,norm_neg,Complex.norm_ofNat] at n
      linear_combination n
    have rc : (radius:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr radius_pos.ne'
    let z : Circle := ⟨t / radius,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div,size,Complex.norm_real,Real.norm_eq_abs,abs_of_pos radius_pos,div_self radius_pos.ne'])⟩
    have e : (radius:ℂ) * z = t := mul_div_cancel₀ t rc
    refine ⟨z,sphere_ext ?_ ?_⟩
    · change -3 * ((radius:ℂ) * z) ^ 2 = a
      rw [e,ta]
    · change 2 * ((radius:ℂ) * z) ^ 3 = b
      rw [e,tb]

/-- Every fundamental group of a sphere is commutative. -/
lemma sphere_commutes (n : ℕ) (x : UnitSphere n) (a b : FundamentalGroup (UnitSphere n) x) :
    a * b = b * a := by
  rcases n with _ | _ | n
  · haveI : DiscreteTopology ↥(UnitSphere 0) := Chapter04.twoPoles.symm.isEmbedding.discreteTopology
    have sub : ∀ p : FundamentalGroup (UnitSphere 0) x, p = .fromPath ⟦Path.refl x⟧ := by
      intro p
      induction p using Quotient.ind with | _ p
      refine congrArg Quotient.mk'' (Path.ext (funext fun t => ?_))
      exact (PreconnectedSpace.constant inferInstance p.continuous).trans p.source
    rw [sub a,sub b]
  · let E := (corollary_7_1_17 circleSphere.symm.toHomotopyEquiv x).trans (example_9_3_7_circle _)
    exact E.injective (by rw [map_mul,map_mul,mul_comm])
  · haveI := theorem_7_2_8 (n+2) (by omega)
    exact Subsingleton.elim _ _

end Trefoil

open Trefoil in
/-- Exercise 105 (remark): the trefoil complement is not homotopy equivalent to a sphere. -/
theorem p125_l10_knot : ∃ f : C(Circle,↥(UnitSphere 3)), IsEmbedding f ∧
    ∀ n, IsEmpty ({x // x ∉ range f} ≃ₕ ↥(UnitSphere n)) := by
  let f : C(Circle,↥(UnitSphere 3)) := (realSphereModel : C(ThreeSphere,↥(UnitSphere 3))).comp knot
  refine ⟨f,(realSphereModel.isEmbedding.comp
    (knot.continuous.isClosedEmbedding knot_injective).isEmbedding),fun n => ⟨fun E => ?_⟩⟩
  let e : good ≃ₜ {x // x ∉ range f} := realSphereModel.subtype fun s => by
    have : s ∈ good ↔ s ∉ range knot := by rw [knot_range,mem_compl_iff,not_not]
    rw [this]
    refine not_congr ⟨?_,?_⟩
    · rintro ⟨z,rfl⟩; exact ⟨z,rfl⟩
    · rintro ⟨z,h⟩; exact ⟨z,realSphereModel.injective h⟩
  have s : good := project (Classical.arbitrary Marked)
  obtain ⟨a,b,h⟩ := noncommuting s
  let G := corollary_7_1_17 (e.toHomotopyEquiv.trans E) s
  exact h (G.injective (by rw [map_mul,map_mul]; exact sphere_commutes n _ _ _))
abbrev KnotComplementNotSphere := p125_l10_knot

end Laures.ABasicCourseInTopology.Chapter09
