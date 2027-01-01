import Laures.ABasicCourseInTopology.Chapter09.Trefoil
import Laures.ABasicCourseInTopology.Chapter03.Complements
import Mathlib.Topology.CompactOpen

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter03 Chapter06 Chapter07 Set Topology ContinuousMap Metric
open scoped unitInterval
universe u v

namespace Cone
abbrev Height := ↥(Icc (-1:ℝ) 1)
abbrev top : Height := ⟨1,by norm_num⟩
abbrev bottom : Height := ⟨-1,by norm_num⟩
def clamp (r : ℝ) : Height := projIcc (-1) 1 (by norm_num) r
lemma clamp_cont : Continuous clamp := continuous_projIcc (h := by norm_num)
lemma clamp_top {r : ℝ} (h : 1 ≤ r) : clamp r = top := projIcc_of_right_le _ h
lemma clamp_bottom {r : ℝ} (h : r ≤ -1) : clamp r = bottom := projIcc_of_le_left _ h
lemma clamp_coe (s : Height) : clamp s.val = s := projIcc_val _ s

/-- The two ends of a cylinder are each collapsed to a point. -/
def Together (X : Type u) (a b : X × Height) : Prop :=
  a.2 = b.2 ∧ (a.2 = top ∨ a.2 = bottom)
end Cone
open Cone

/-- The unreduced suspension of a nonempty space. -/
def Suspended (X : Type u) := Quot (Together X)

namespace Suspended
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
instance : TopologicalSpace (Suspended X) := inferInstanceAs (TopologicalSpace (Quot _))
def mk (p : X × Height) : Suspended X := Quot.mk _ p
lemma mk_quotient : IsQuotientMap (mk (X := X)) := isQuotientMap_quot_mk
omit [TopologicalSpace X] in
lemma mk_top (x y : X) : mk (x,top) = mk (y,top) := Quot.sound ⟨rfl,.inl rfl⟩
omit [TopologicalSpace X] in
lemma mk_bottom (x y : X) : mk (x,bottom) = mk (y,bottom) := Quot.sound ⟨rfl,.inr rfl⟩

def lift (f : X × Height → Y) (h : Continuous f) (up : ∀ x y, f (x,top) = f (y,top))
    (down : ∀ x y, f (x,bottom) = f (y,bottom)) : C(Suspended X,Y) where
  toFun := Quot.lift f (by
    rintro ⟨x,s⟩ ⟨y,t⟩ ⟨e,k⟩
    obtain rfl : s = t := e
    rcases k with k | k
    · obtain rfl : s = top := k; exact up x y
    · obtain rfl : s = bottom := k; exact down x y)
  continuous_toFun := continuous_quot_lift _ h

lemma sweep {g : I × Suspended X → Y} (h : Continuous fun p : I × (X × Height) => g (p.1,mk p.2)) :
    Continuous g := mk_quotient.continuous_lift_prod_right h

def map (f : C(X,Y)) : C(Suspended X,Suspended Y) :=
  lift (fun p => mk (f p.1,p.2)) (mk_quotient.continuous.comp (by fun_prop))
    (fun _ _ => mk_top _ _) (fun _ _ => mk_bottom _ _)

lemma map_homotopic {f g : C(X,Y)} (H : f.Homotopic g) : (map f).Homotopic (map g) := by
  obtain ⟨F⟩ := H
  let G : I × Suspended X → Suspended Y := fun p => map ⟨fun x => F (p.1,x),by fun_prop⟩ p.2
  have c : Continuous G := by
    refine sweep ?_
    change Continuous fun p : I × (X × Height) => mk (F (p.1,p.2.1),p.2.2)
    exact mk_quotient.continuous.comp (by fun_prop)
  refine ⟨⟨⟨G,c⟩,fun x => ?_,fun x => ?_⟩⟩
  · induction x using Quot.ind with | _ p
    exact congrArg (fun y => mk (y,p.2)) (F.apply_zero p.1)
  · induction x using Quot.ind with | _ p
    exact congrArg (fun y => mk (y,p.2)) (F.apply_one p.1)

/-- Suspension preserves homotopy equivalence. -/
def congr (E : X ≃ₕ Y) : Suspended X ≃ₕ Suspended Y where
  toFun := map E.toFun
  invFun := map E.invFun
  left_inv := by
    convert map_homotopic E.left_inv using 1 <;> ext x <;> induction x using Quot.ind <;> rfl
  right_inv := by
    convert map_homotopic E.right_inv using 1 <;> ext x <;> induction x using Quot.ind <;> rfl
end Suspended

namespace Raised
variable {E : Type u} [NormedAddCommGroup E] {A : Set E}

/-- The complement of `A × {0}` in one more dimension. -/
abbrev Above (A : Set E) := {q : E × ℝ // ¬ (q.1 ∈ A ∧ q.2 = 0)}
abbrev Away (A : Set E) := {x : E // x ∉ A}
def gap (A : Set E) (x : E) : ℝ := infDist x A
lemma gap_cont : Continuous (gap A) := continuous_infDist_pt A
lemma gap_nonneg (x : E) : 0 ≤ gap A x := infDist_nonneg
lemma gap_pos (hA : IsClosed A) (ne : A.Nonempty) {x : E} (h : x ∉ A) : 0 < gap A x :=
  (hA.notMem_iff_infDist_pos ne).mp h
lemma gap_zero {x : E} (h : x ∈ A) : gap A x = 0 := infDist_zero_of_mem h

open Classical in
def down (base : Away A) (q : E × ℝ) : Suspended (Away A) :=
  if h : q.1 ∉ A then .mk (⟨q.1,h⟩,clamp (q.2 / gap A q.1))
  else if 0 < q.2 then .mk (base,top) else .mk (base,bottom)

lemma down_away (base : Away A) {q : E × ℝ} (h : q.1 ∉ A) :
    down base q = .mk (⟨q.1,h⟩,clamp (q.2 / gap A q.1)) := dif_pos h

variable (hA : IsClosed A) (ne : A.Nonempty) (base : Away A)
section
include hA ne
lemma down_top {q : E × ℝ} (h : 0 < q.2) (l : gap A q.1 ≤ q.2) : down base q = .mk (base,top) := by
  by_cases k : q.1 ∈ A
  · rw [down,dif_neg (not_not.mpr k),if_pos h]
  · rw [down_away base k,clamp_top ((one_le_div (gap_pos hA ne k)).mpr l)]
    exact Suspended.mk_top _ _
lemma down_bottom {q : E × ℝ} (h : q.2 < 0) (l : gap A q.1 ≤ -q.2) :
    down base q = .mk (base,bottom) := by
  by_cases k : q.1 ∈ A
  · rw [down,dif_neg (not_not.mpr k),if_neg h.not_gt]
  · rw [down_away base k,clamp_bottom ((div_le_iff₀ (gap_pos hA ne k)).mpr (by linarith))]
    exact Suspended.mk_bottom _ _

lemma down_cont : Continuous fun q : Above A => down base q.val := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  by_cases k : q.val.1 ∈ A
  · have n : q.val.2 ≠ 0 := fun e => q.property ⟨k,e⟩
    have z := gap_zero k
    have gc : Continuous fun q : Above A => gap A q.val.1 := gap_cont.comp (by fun_prop)
    have hc : Continuous fun q : Above A => q.val.2 := by fun_prop
    rcases lt_or_gt_of_ne n with l | l
    · refine (continuousAt_const (y := Suspended.mk (base,bottom))).congr ?_
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds (show q.val.2 < 0 from l),
        (isOpen_lt gc hc.neg).mem_nhds (show gap A q.val.1 < -q.val.2 by rw [z]; linarith)] with w a b
      exact (down_bottom hA ne base a (le_of_lt b)).symm
    · refine (continuousAt_const (y := Suspended.mk (base,top))).congr ?_
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (show 0 < q.val.2 from l),
        (isOpen_lt gc hc).mem_nhds (show gap A q.val.1 < q.val.2 by rw [z]; exact l)] with w a b
      exact (down_top hA ne base a (le_of_lt b)).symm
  · have o : IsOpen {q : Above A | q.val.1 ∉ A} :=
      hA.isOpen_compl.preimage (by fun_prop : Continuous fun q : Above A => q.val.1)
    refine (o.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨q,k⟩)).mp ?_
    have c : Continuous fun q : {q : Above A // q.val.1 ∉ A} =>
        Suspended.mk ((⟨q.val.val.1,q.property⟩ : Away A),clamp (q.val.val.2 / gap A q.val.val.1)) := by
      refine Suspended.mk_quotient.continuous.comp (Continuous.prodMk (by fun_prop)
        (clamp_cont.comp (Continuous.div (by fun_prop) (gap_cont.comp (by fun_prop)) fun q =>
          (gap_pos hA ne q.property).ne')))
    exact (c.congr fun q => (down_away base q.property).symm).continuousAt
end

variable [NormedSpace ℝ E]

/-- Slide towards the base point as the height leaves the middle level. -/
def slide (τ : ℝ) (x : E) (s : ℝ) : E := (1 - τ * |s|) • x + (τ * |s|) • base.val
def climb (τ : ℝ) (x : E) (s : ℝ) : E × ℝ := (slide base τ x s,s * (τ + gap A (slide base τ x s)))

lemma climb_out {τ : ℝ} (h : 0 ≤ τ) (x : Away A) (s : ℝ) :
    ¬ ((climb base τ x.val s).1 ∈ A ∧ (climb base τ x.val s).2 = 0) := by
  rintro ⟨a,b⟩
  have still : τ * |s| = 0 → (climb base τ x.val s).1 = x.val := fun e => by
    simp [climb,slide,e]
  rcases mul_eq_zero.mp b with z | z
  · rw [still (by simp [z])] at a; exact x.property a
  · have t : τ = 0 := by linarith [gap_nonneg (A := A) (slide base τ x.val s)]
    rw [still (by simp [t])] at a; exact x.property a

lemma climb_cont : Continuous fun p : ℝ × E × ℝ => climb base p.1 p.2.1 p.2.2 := by
  have c : Continuous fun p : ℝ × E × ℝ => slide base p.1 p.2.1 p.2.2 := by unfold slide; fun_prop
  exact c.prodMk (continuous_snd.snd.mul (continuous_fst.add (gap_cont.comp c)))

def up : C(Suspended (Away A),Above A) :=
  Suspended.lift (fun p => ⟨climb base 1 p.1.val p.2.val,climb_out base zero_le_one p.1 _⟩)
    (Continuous.subtype_mk ((climb_cont base).comp (by fun_prop :
      Continuous fun p : Away A × Height => ((1:ℝ),p.1.val,p.2.val))) _)
    (fun x y => Subtype.ext (by simp [climb,slide]))
    (fun x y => Subtype.ext (by simp [climb,slide]))

include hA ne in
lemma down_climb (τ : I) (x y : Away A) :
    down base (climb base τ x.val 1) = down base (climb base τ y.val 1) ∧
    down base (climb base τ x.val (-1)) = down base (climb base τ y.val (-1)) := by
  have pos : ∀ (x : Away A) (s : ℝ), |s| = 1 → 0 < τ.val + gap A (slide base τ x.val s) := by
    intro x s e
    have s0 : s ≠ 0 := by rintro rfl; simp at e
    refine lt_of_le_of_ne (add_nonneg τ.property.1 (gap_nonneg _)) fun z => ?_
    have t : τ.val = 0 := by linarith [gap_nonneg (A := A) (slide base τ x.val s),τ.property.1]
    have w : slide base τ x.val s = x.val := by simp [slide,t]
    have := gap_pos hA ne x.property
    rw [w] at z
    linarith [τ.property.1]
  have a : ∀ x : Away A, down base (climb base τ x.val 1) = .mk (base,top) := fun x => by
    have := pos x 1 (by simp)
    refine down_top hA ne base ?_ ?_
    · change 0 < 1 * _; linarith
    · change gap A (slide base τ x.val 1) ≤ 1 * (τ.val + gap A (slide base τ x.val 1))
      linarith [τ.property.1]
  have b : ∀ x : Away A, down base (climb base τ x.val (-1)) = .mk (base,bottom) := fun x => by
    have := pos x (-1) (by simp)
    refine down_bottom hA ne base ?_ ?_
    · change -1 * _ < 0; linarith
    · change gap A (slide base τ x.val (-1)) ≤ -(-1 * (τ.val + gap A (slide base τ x.val (-1))))
      linarith [τ.property.1]
  exact ⟨(a x).trans (a y).symm,(b x).trans (b y).symm⟩

/-- Adding a dimension suspends the complement of a closed set. -/
def suspend : Suspended (Away A) ≃ₕ Above A where
  toFun := up base
  invFun := ⟨fun q => down base q.val,down_cont hA ne base⟩
  left_inv := by
    let G : I × Suspended (Away A) → Suspended (Away A) := fun p =>
      Suspended.lift (fun q => down base (climb base p.1 q.1.val q.2.val))
        ((down_cont hA ne base).comp (Continuous.subtype_mk ((climb_cont base).comp (by fun_prop :
          Continuous fun q : Away A × Height => (p.1.val,q.1.val,q.2.val)))
          fun q => climb_out base p.1.property.1 q.1 _))
        (fun x y => (down_climb hA ne base p.1 x y).1) (fun x y => (down_climb hA ne base p.1 x y).2) p.2
    have c : Continuous G := by
      refine Suspended.sweep ?_
      exact (down_cont hA ne base).comp (Continuous.subtype_mk ((climb_cont base).comp (by fun_prop :
        Continuous fun q : I × (Away A × Height) => (q.1.val,q.2.1.val,q.2.2.val)))
        fun q => climb_out base q.1.property.1 q.2.1 _)
    refine Homotopic.symm ⟨⟨⟨G,c⟩,fun x => ?_,fun x => ?_⟩⟩
    · induction x using Quot.ind with | _ p
      obtain ⟨x,s⟩ := p
      change down base (climb base 0 x.val s.val) = Suspended.mk (x,s)
      have e : climb base 0 x.val s.val = (x.val,s.val * gap A x.val) := by simp [climb,slide]
      rw [e,down_away base x.property]
      change Suspended.mk (x,clamp (s.val * gap A x.val / gap A x.val)) = _
      rw [mul_div_cancel_right₀ _ (gap_pos hA ne x.property).ne',clamp_coe]
    · induction x using Quot.ind with | _ p
      rfl
  right_inv := by
    let F : Above A → Above A := fun q => up base (down base q.val)
    have fc : Continuous F := (up base).continuous.comp (down_cont hA ne base)
    have sign : ∀ q : Above A, (0 < q.val.2 → 0 < (F q).val.2) ∧ (q.val.2 < 0 → (F q).val.2 < 0) ∧
        (q.val.2 = 0 → F q = q) := by
      have tall : ∀ x, 0 < (1:ℝ) + gap A x := fun x => by linarith [gap_nonneg (A := A) x]
      intro q
      by_cases k : q.val.1 ∈ A
      · refine ⟨fun h => ?_,fun h => ?_,fun h => absurd ⟨k,h⟩ q.property⟩
        · have e : F q = up base (.mk (base,top)) :=
            congrArg _ (down_top hA ne base h (by rw [gap_zero k]; exact h.le))
          rw [e]; change 0 < (1:ℝ) * _; rw [one_mul]; exact tall _
        · have e : F q = up base (.mk (base,bottom)) :=
            congrArg _ (down_bottom hA ne base h (by rw [gap_zero k]; linarith))
          rw [e]; change (-1:ℝ) * _ < 0; linarith [tall (slide base 1 base.val (-1))]
      · have d := gap_pos hA ne k
        have e : F q = up base (.mk (⟨q.val.1,k⟩,clamp (q.val.2 / gap A q.val.1))) :=
          congrArg _ (down_away base k)
        have v : (clamp (q.val.2 / gap A q.val.1)).val = max (-1) (min 1 (q.val.2 / gap A q.val.1)) := rfl
        refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
        · rw [e]
          refine mul_pos ?_ (tall _)
          rw [v]
          exact lt_max_of_lt_right (lt_min one_pos (div_pos h d))
        · rw [e]
          refine mul_neg_of_neg_of_pos ?_ (tall _)
          rw [v]
          exact max_lt (by norm_num) (min_lt_of_right_lt (div_neg_of_neg_of_pos h d))
        · rw [e,h,zero_div,show clamp 0 = ⟨0,by norm_num⟩ from clamp_coe ⟨0,by norm_num⟩]
          refine Subtype.ext (Prod.ext ?_ ?_)
          · change slide base 1 q.val.1 0 = _; simp [slide]
          · change (0:ℝ) * _ = _; rw [zero_mul,h]
    have line : ∀ p : I × Above A, ¬ (((1 - p.1.val) • (F p.2).val + p.1.val • p.2.val).1 ∈ A ∧
        ((1 - p.1.val) • (F p.2).val + p.1.val • p.2.val).2 = 0) := by
      rintro ⟨t,q⟩ ⟨a,b⟩
      have b : (1 - t.val) * (F q).val.2 + t.val * q.val.2 = 0 := b
      have t0 := t.property.1
      have t1 := t.property.2
      rcases lt_trichotomy q.val.2 0 with h | h | h
      · have k := (sign q).2.1 h
        rcases t0.eq_or_lt with z | z
        · rw [← z] at b; linarith
        · nlinarith [mul_neg_of_pos_of_neg z h,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t1) k.le]
      · rw [(sign q).2.2 h] at a
        refine q.property ⟨?_,h⟩
        convert a using 1
        change _ = (1 - t.val) • q.val.1 + t.val • q.val.1
        rw [← add_smul,sub_add_cancel,one_smul]
      · have k := (sign q).1 h
        rcases t0.eq_or_lt with z | z
        · rw [← z] at b; linarith
        · nlinarith [mul_pos z h,mul_nonneg (sub_nonneg.mpr t1) k.le]
    refine ⟨⟨⟨fun p => ⟨_,line p⟩,?_⟩,fun q => Subtype.ext ?_,fun q => Subtype.ext ?_⟩⟩
    · exact Continuous.subtype_mk (by fun_prop) _
    · change (1 - (0:ℝ)) • (F q).val + (0:ℝ) • q.val = (F q).val
      simp
    · change (1 - (1:ℝ)) • (F q).val + (1:ℝ) • q.val = q.val
      simp
/-- A one-dimensional coordinate with its origin. -/
def oneLine : Rn 1 ≃ₜ ℝ :=
  (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Rn 1) (F := ℝ) (by simp)).toHomeomorph
lemma oneLine_zero (x : Rn 1) : oneLine x = 0 ↔ x = 0 :=
  (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Rn 1) (F := ℝ) (by simp)).map_eq_zero_iff

def aboveAxis {n : ℕ} (A : Set (Rn n)) : ↥((A ×ˢ {0})ᶜ : Set (Rn n × Rn 1)) ≃ₜ Above A :=
  ((Homeomorph.refl (Rn n)).prodCongr oneLine).subtype fun p =>
    not_congr (and_congr Iff.rfl (oneLine_zero p.2).symm)

/-- The complement of a line is the product of a punctured space and a line. -/
def offLine (n : ℕ) : ↥((({0} : Set (Rn n)) ×ˢ (univ : Set (Rn 1)))ᶜ : Set (Rn n × Rn 1)) ≃ₕ
    {x : Rn n // x ≠ 0} where
  toFun := ⟨fun p => ⟨p.val.1,fun e => p.property ⟨e,trivial⟩⟩,by fun_prop⟩
  invFun := ⟨fun x => ⟨(x.val,0),fun h => x.property h.1⟩,by fun_prop⟩
  left_inv := ⟨⟨⟨fun p => ⟨(p.2.val.1,p.1.val • p.2.val.2),fun e => p.2.property ⟨e.1,trivial⟩⟩,
    by fun_prop⟩,fun p => Subtype.ext (Prod.ext rfl (by simp)),
    fun p => Subtype.ext (Prod.ext rfl (by simp))⟩⟩
  right_inv := Homotopic.refl _

/-- A closed line in Euclidean three-space has complement with suspension a sphere. -/
theorem suspended_line {n : ℕ} {A : Set (Rn n)} (hA : IsClosed A) (e : A ≃ₜ Rn 1) (base : Away A) :
    Nonempty (Suspended (Away A) ≃ₕ {x : Rn n // x ≠ 0}) := by
  obtain ⟨H⟩ := theorem_3_2_6 hA isClosed_univ (e.trans (Homeomorph.Set.univ _).symm)
  exact ⟨((suspend hA ⟨_,(e.symm 0).property⟩ base).trans (aboveAxis A).symm.toHomotopyEquiv).trans
    (H.toHomotopyEquiv.trans (offLine n))⟩

def roundRim (n : ℕ) : ↥(Rim (n+1)) ≃ₜ ↥(UnitSphere n) :=
  Homeomorph.setCongr (Set.ext fun _ => rim_norm)

/-- Suspending the circle gives the two-sphere. -/
theorem suspended_circle : Nonempty (Suspended ↥(UnitSphere 1) ≃ₕ ↥(UnitSphere 2)) := by
  let L : (Rn 2 × ℝ) ≃L[ℝ] Rn 3 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let D : Above ({0} : Set (Rn 2)) ≃ₜ {x : Rn 3 // x ≠ 0} := L.toHomeomorph.subtype fun p =>
    not_congr (Iff.trans (b := p = 0) ⟨fun h => Prod.ext h.1 h.2,
      fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩ L.map_eq_zero_iff.symm)
  have b : Away ({0} : Set (Rn 2)) := ⟨EuclideanSpace.single 0 1,by simp⟩
  exact ⟨(Suspended.congr ((roundRim 1).symm.toHomotopyEquiv.trans (example_6_3_10_radial 2).symm)).trans
    ((suspend isClosed_singleton (singleton_nonempty _) b).trans (D.toHomotopyEquiv.trans
      ((example_6_3_10_radial 3).trans (roundRim 2).toHomotopyEquiv)))⟩

def openCircle : {z : Circle // z ≠ 1} ≃ₜ Rn 1 :=
  ((circleSphere.trans (roundRim 1).symm).subtype fun _ =>
    not_congr (circleSphere.trans (roundRim 1).symm).injective.eq_iff.symm).trans
      (sphereChart ((circleSphere.trans (roundRim 1).symm) 1))
end Raised

open Raised in
/-- Exercise 105 (remark): every circle in the three-sphere, knotted or not, has a complement
whose suspension is homotopy equivalent to the two-sphere, the suspension of the circle. -/
theorem p125_l11_stable (f : C(Circle,↥(UnitSphere 3))) (hf : IsEmbedding f) :
    Nonempty (Suspended {x // x ∉ range f} ≃ₕ ↥(UnitSphere 2)) ∧
    Nonempty (Suspended {x // x ∉ range f} ≃ₕ Suspended ↥(UnitSphere 1)) := by
  suffices h : Nonempty (Suspended {x // x ∉ range f} ≃ₕ ↥(UnitSphere 2)) by
    obtain ⟨H⟩ := h
    obtain ⟨K⟩ := suspended_circle
    exact ⟨⟨H⟩,⟨H.trans K.symm⟩⟩
  let j := (roundRim 3).symm
  let p : Round 3 := j (f 1)
  let c := sphereChart p
  let g : {z : Circle // z ≠ 1} → Rn 3 := fun z =>
    c ⟨j (f z.val),fun e => z.property (hf.injective (j.injective e))⟩
  have ge : IsEmbedding g := c.isEmbedding.comp (IsEmbedding.codRestrict (e := fun z : {z : Circle // z ≠ 1} => j (f z.val))
    (j.isEmbedding.comp (hf.comp IsEmbedding.subtypeVal)) (omitted p)
    fun z e => z.property (hf.injective (j.injective e)))
  let A := range g
  have mem : ∀ x : ↥(omitted p), c x ∈ A ↔ x.val ∈ range (j ∘ f) := by
    intro x
    constructor
    · rintro ⟨z,h⟩; exact ⟨z.val,congrArg Subtype.val (c.injective h)⟩
    · rintro ⟨z,h⟩
      exact ⟨⟨z,fun e => x.property (by rw [← h,e]; rfl)⟩,congrArg c (Subtype.ext h)⟩
  have hA : IsClosed A := by
    rw [← c.isClosed_preimage]
    have k : IsClosed (range (j ∘ f)) := (isCompact_range (j.continuous.comp f.continuous)).isClosed
    convert k.preimage (continuous_subtype_val (p := fun x => x ∈ omitted p)) using 1
    exact Set.ext mem
  let e : {x // x ∉ range f} ≃ₜ Away A := {
    toFun x := ⟨c ⟨j x.val,fun h => x.property ⟨1,(j.injective h).symm⟩⟩,fun h => x.property (by
      obtain ⟨z,h⟩ := (mem _).mp h
      exact ⟨z,j.injective h⟩)⟩
    invFun y := ⟨j.symm (c.symm y.val).val,by
      rintro ⟨z,h⟩
      refine y.property ?_
      rw [← c.apply_symm_apply y.val]
      exact (mem _).mpr ⟨z,by change j (f z) = _; rw [h,j.apply_symm_apply]⟩⟩
    left_inv x := Subtype.ext (by simp)
    right_inv y := Subtype.ext (by simp)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  by_cases ne : Nonempty (Away A)
  · obtain ⟨S⟩ := suspended_line hA (ge.toHomeomorph.symm.trans openCircle) ne.some
    exact ⟨(Suspended.congr e.toHomotopyEquiv).trans (S.trans
      ((example_6_3_10_radial 3).trans (roundRim 2).toHomotopyEquiv))⟩
  · have onto : Function.Surjective f := fun x => by
      by_contra h
      exact ne ⟨e ⟨x,h⟩⟩
    let H := (f.continuous.isClosedEmbedding hf.injective).isEmbedding.toHomeomorphOfSurjective onto
    haveI := theorem_7_2_8 3 (by norm_num)
    let G := (corollary_7_1_17 H.symm.toHomotopyEquiv (f 1)).trans (example_9_3_7_circle _)
    have z := G.symm.injective (Subsingleton.elim (G.symm (.ofAdd 0)) (G.symm (.ofAdd 1)))
    exact absurd (Multiplicative.ofAdd.injective z) zero_ne_one
abbrev KnotComplementStablySpherical := p125_l11_stable

end Laures.ABasicCourseInTopology.Chapter09
