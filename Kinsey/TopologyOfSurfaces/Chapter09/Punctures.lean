import Kinsey.TopologyOfSurfaces.Chapter09.Examples
import Kinsey.TopologyOfSurfaces.Chapter02.Stereographic
import Kinsey.TopologyOfSurfaces.Chapter01.Pieces
import Kinsey.TopologyOfSurfaces.Chapter04.Diagrams
import Kinsey.TopologyOfSurfaces.Chapter04.Polygons

namespace Kinsey.TopologyOfSurfaces.Chapter09
open Chapter03 Chapter04 Chapter06 Set Function Topology unitInterval CategoryTheory
noncomputable section

variable {X : Type} [TopologicalSpace X]

lemma deform {A : Set X} (F : I × X → X) (hc : Continuous F)
    (ha : ∀ x, F (0,x) ∈ A) (hb : ∀ x ∈ A, F (0,x) = x)
    (he : ∀ x, F (1,x) = x) : DeformationRetract A := by
  let r : C(X,A) := ⟨fun x => ⟨F (0,x),ha x⟩,
    (hc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  exact ⟨r,fun x => Subtype.ext (hb _ x.property),⟨⟨⟨F,hc⟩,fun _ => rfl,he⟩⟩⟩

namespace Radial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Disc (E : Type) [NormedAddCommGroup E] := ↥(Metric.closedBall (0 : E) 1)
def origin : Disc E := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
abbrev Without (x : X) := ↥({x}ᶜ : Set X)

lemma bound (x : Disc E) : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property

def factor (t : I) (r : ℝ) := (1-t.val)/r + t.val

lemma radius (t : I) (x : E) (hx : 0 < ‖x‖) :
    ‖factor t ‖x‖ • x‖ = 1-t.val + t.val*‖x‖ := by
  have hn : 0 ≤ factor t ‖x‖ :=
    add_nonneg (div_nonneg (sub_nonneg.mpr t.property.2) hx.le) t.property.1
  rw [norm_smul,Real.norm_of_nonneg hn,factor,add_mul,div_mul_cancel₀ _ hx.ne']

/-- The only possible non-singleton fibers of the assembling map are
on the rim. The homotopy fixes each of their representatives. -/
lemma punctured [T2Space X] (q : Disc E → X) (hq : IsQuotientMap q)
    (fib : ∀ x y, q x = q y → x = y ∨ (‖x.val‖ = 1 ∧ ‖y.val‖ = 1))
    (A : Set X) (rim : ∀ x, q x ∈ A ↔ ‖x.val‖ = 1) :
    DeformationRetract {x : Without (q origin) | x.val ∈ A} := by
  let S : Set X := {q origin}ᶜ
  let P := ↥(q ⁻¹' S)
  let π : P → S := S.restrictPreimage q
  have hp : IsQuotientMap π := hq.restrictPreimage_isOpen isClosed_singleton.isOpen_compl
  have pos (x : P) : 0 < ‖x.val.val‖ := norm_pos_iff.mpr fun e =>
    x.property (show q x.val = q origin from congrArg q (Subtype.ext e))
  have moves (t : I) (x : P) :
      0 < ‖factor t ‖x.val.val‖ • x.val.val‖ ∧ ‖factor t ‖x.val.val‖ • x.val.val‖ ≤ 1 := by
    rw [radius t _ (pos x)]
    have hr := bound x.val
    have h := t.property
    constructor
    · rcases h.2.eq_or_lt with e | e
      · simpa [e] using pos x
      · exact add_pos_of_pos_of_nonneg (sub_pos.mpr e) (mul_nonneg h.1 (pos x).le)
    · nlinarith [h.1]
  let D (t : I) (x : P) : Disc E :=
    ⟨factor t ‖x.val.val‖ • x.val.val,by
      rw [Metric.mem_closedBall,dist_zero_right]; exact (moves t x).2⟩
  have avoids (t : I) (x : P) : q (D t x) ∈ S := by
    intro e
    rcases fib _ _ e with he | he
    · have bad : ‖(D t x).val‖ = 0 := by rw [he]; exact norm_zero
      exact (moves t x).1.ne' bad
    · simpa [origin] using he.2
  let G (t : I) (x : P) : S := ⟨q (D t x),avoids t x⟩
  have gc : Continuous (fun p : I × P => G p.1 p.2) := by
    apply Continuous.subtype_mk
    apply hq.continuous.comp
    apply Continuous.subtype_mk
    unfold factor
    have time : Continuous (fun p : I × P => p.1.val) := continuous_subtype_val.comp continuous_fst
    have point : Continuous (fun p : I × P => p.2.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    exact (((continuous_const.sub time).div point.norm (fun p => (pos p.2).ne')).add time).smul point
  have fixed (t : I) (x : P) (h : ‖x.val.val‖ = 1) : G t x = π x := by
    have e : D t x = x.val := Subtype.ext (by simp [D,factor,h])
    exact Subtype.ext (congrArg q e)
  let F (u : I × S) := G u.1 (surjInv hp.surjective u.2)
  have eq (t : I) (x : P) : F (t,π x) = G t x := by
    let y := surjInv hp.surjective (π x)
    have hy : π y = π x := rightInverse_surjInv hp.surjective _
    change G t y = G t x
    rcases fib y.val x.val (congrArg Subtype.val hy) with e | ⟨a,b⟩
    · exact congrArg (G t) (Subtype.ext e)
    · rw [fixed t y a,fixed t x b,hy]
  apply deform F
  · apply hp.continuous_lift_prod_right
    simp only [eq]
    exact gc
  · intro x
    obtain ⟨y,rfl⟩ := hp.surjective x
    rw [eq]
    exact (rim _).2 (by
      change ‖factor 0 ‖y.val.val‖ • y.val.val‖ = 1
      rw [radius _ _ (pos y)]; simp)
  · intro x hx
    obtain ⟨y,rfl⟩ := hp.surjective x
    exact (eq 0 y).trans (fixed 0 y ((rim y.val).1 hx))
  · intro x
    obtain ⟨y,rfl⟩ := hp.surjective x
    rw [eq]
    exact Subtype.ext (congrArg q (show D 1 y = y.val from Subtype.ext (by simp [D,factor])))

abbrev Box := Disc (ℝ × ℝ)

private def shift (s : ℝ) (h : |s| ≤ 1) : I :=
  ⟨(s+1)/2,by constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]⟩

private lemma bounds (x : Box) : |x.val.1| ≤ 1 ∧ |x.val.2| ≤ 1 := by
  simpa [Prod.norm_def,Real.norm_eq_abs] using bound x

private def chart (x : Box) : Square :=
  (shift x.val.1 (bounds x).1,shift x.val.2 (bounds x).2)

private lemma chart_surj : Surjective chart := by
  rintro ⟨s,t⟩
  refine ⟨⟨(2*s.val-1,2*t.val-1),?_⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
    constructor <;> constructor <;> linarith [s.property.1,s.property.2,t.property.1,t.property.2]
  · change (2*s.val-1+1)/2 = s.val; ring
  · change (2*t.val-1+1)/2 = t.val; ring

private lemma chart_inj : Function.Injective chart := by
  intro x y e
  have a := congrArg (fun p : Square => p.1.val) e
  have b := congrArg (fun p : Square => p.2.val) e
  simp only [chart,shift] at a b
  exact Subtype.ext (Prod.ext (by linarith) (by linarith))

private lemma seam (s : ℝ) (h : |s| ≤ 1) :
    loopMap (shift s h) = 1 ↔ |s| = 1 := by
  have z : loopMap 0 = 1 := p057_l18.1
  rw [← z,loop_ker]
  have a : shift s h = 0 ↔ s = -1 := by
    rw [Subtype.ext_iff]
    change (s+1)/2 = 0 ↔ _
    constructor <;> intro e <;> linarith
  have b : shift s h = 1 ↔ s = 1 := by
    rw [Subtype.ext_iff]
    change (s+1)/2 = 1 ↔ _
    constructor <;> intro e <;> linarith
  simp only [Chapter03.ends,a,b,zero_ne_one,eq_self,and_false,or_false,false_or,and_true]
  rcases le_total 0 s with ha | ha
  · rw [abs_of_nonneg ha]
    exact ⟨fun e => e.resolve_left (by linarith),Or.inr⟩
  · rw [abs_of_nonpos ha]
    constructor
    · rintro (e | e) <;> linarith
    · exact fun e => Or.inl (by linarith)

def panel (x : Box) := torusMap (chart x)

private lemma panel_rim (x : Box) : panel x ∈ Chapter01.bouquet ↔ ‖x.val‖ = 1 := by
  change ((True ∧ loopMap (chart x).2 = 1) ∨ (loopMap (chart x).1 = 1 ∧ True)) ↔ _
  simp only [chart,seam,true_and,and_true,Prod.norm_def,Real.norm_eq_abs]
  have ⟨a,b⟩ := bounds x
  rcases le_total |x.val.1| |x.val.2| with h | h
  · rw [max_eq_right h]; constructor <;> intro e
    · rcases e with e | e <;> linarith
    · exact Or.inl e
  · rw [max_eq_left h]; constructor <;> intro e
    · rcases e with e | e <;> linarith
    · exact Or.inr e

private lemma inner (x : Box) (h : panel x ∉ Chapter01.bouquet) (y : Box)
    (e : panel x = panel y) : x = y := by
  have single (a b : I) (he : Chapter03.ends a b) (hn : loopMap a ≠ 1) : a = b := by
    rcases he with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · rfl
    · exact (hn p057_l18.1).elim
    · exact (hn p057_l18.2.2.2.1).elim
  obtain ⟨a,b⟩ := (figure_4_13.1 _ _).mp e
  exact chart_inj (Prod.ext (single _ _ a (fun z => h (Or.inr ⟨z,trivial⟩)))
    (single _ _ b (fun z => h (Or.inl ⟨trivial,z⟩))))

end Radial

open Radial

theorem exercise_9_5_retract :
    panel origin = ((-1,-1) : Torus) ∧
    DeformationRetract {x : Without (panel origin) | x.val ∈ Chapter01.bouquet} := by
  refine ⟨?_,punctured panel ?_ ?_ _ panel_rim⟩
  · have e : chart origin = (half,half) := by
      apply Prod.ext <;> apply Subtype.ext <;> norm_num [chart,origin,shift,half]
    rw [panel,e]
    exact Prod.ext p057_l18.2.2.1 p057_l18.2.2.1
  · exact IsQuotientMap.of_surjective_continuous (torus_surj.comp chart_surj)
      ((loop_cont.prodMap loop_cont).comp (show Continuous chart by unfold chart shift; fun_prop))
  · intro x y e
    by_cases h : panel x ∈ Chapter01.bouquet
    · exact Or.inr ⟨(panel_rim _).1 h,(panel_rim _).1 (e ▸ h)⟩
    · exact Or.inl (inner x h y e)
abbrev PunctureTorusAtSquareCenter := exercise_9_5_retract

theorem exercise_9_5_groups (x : Torus) :
    (∀ k, Nonempty (singular Chapter01.bouquet k ≅ singular (Without x) k)) ∧
    Answer (0 : Pair →ₗ[ℤ] ℤ) (0 : Null →ₗ[ℤ] Pair) Null Pair ℤ := by
  let A := {z : Without (panel origin) | z.val ∈ Chapter01.bouquet}
  have outside : panel origin ∉ Chapter01.bouquet := fun h => by
    simpa [origin] using (panel_rim _).1 h
  let j : ↥Chapter01.bouquet ≃ₜ A := {
    toFun := fun z => ⟨⟨z.val,fun e => outside ((show z.val = panel origin from e) ▸ z.property)⟩,
      z.property⟩
    invFun := fun z => ⟨z.val.val,z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let move := Homeomorph.mulLeft (x * (panel origin)⁻¹)
  have e : move (panel origin) = x := by
    change x * (panel origin)⁻¹ * panel origin = x
    rw [mul_assoc,inv_mul_cancel,mul_one]
  let transfer : Without (panel origin) ≃ₜ Without x :=
    move.subtype (fun y => by
      change y ≠ panel origin ↔ move y ≠ x
      rw [← e,move.injective.ne_iff])
  refine ⟨fun k => ?_,noCells _ _,freeResult _ _ _,freeResult _ _ _⟩
  obtain ⟨i⟩ := theorem_9_5 exercise_9_5_retract.2 k
  exact ⟨(homologyIso j.toHomotopyEquiv k).trans
    (i.trans (homologyIso transfer.toHomotopyEquiv k))⟩
abbrev TwoLoopSpineCalculation := exercise_9_5_groups

theorem exercise_9_6_sphere (v : Chapter02.Point 3) (hv : ‖v‖ = 1) :
    PointGroups (Chapter02.Puncture v) := by
  letI := (Chapter02.definition_2_21 hv).contractibleSpace
  exact p193_l26 _
abbrev SphereWithAnyPointRemoved := exercise_9_6_sphere

theorem exercise_9_6_polygon [T2Space X] (q : Radial.Box → X) (hq : IsQuotientMap q)
    (fib : ∀ x y, q x = q y → x = y ∨ (‖x.val‖ = 1 ∧ ‖y.val‖ = 1)) :
    DeformationRetract {x : Without (q origin) | x.val ∈ q '' {p | ‖p.val‖ = 1}} := by
  apply Radial.punctured q hq fib
  intro x
  constructor
  · rintro ⟨y,hy,e⟩
    exact (fib _ _ e).elim (fun h => h ▸ hy) And.right
  · exact fun h => ⟨x,h,rfl⟩
abbrev PuncturedPolygonRetractsToGluedRim := @exercise_9_6_polygon

theorem exercise_9_6_spine (twisted : Bool) (n : ℕ) :
    let w := if twisted then CrosscapWord n else HandleWord n
    let C := Fin (w.length / 2) → ℤ
    w.length / 2 = (if twisted then n else 2*n) ∧
    Answer (0 : C →ₗ[ℤ] ℤ) (0 : Null →ₗ[ℤ] C) Null C ℤ := by
  refine ⟨?_,noCells _ _,freeResult _ _ _,freeResult _ _ _⟩
  cases twisted <;> simp only [Bool.false_eq_true,if_false,if_true,
    (p076_l05 n).1,(p076_l05 n).2] <;> omega
abbrev PuncturedNormalWordGroups := exercise_9_6_spine

/-- One face. In each paired edge coordinate, opposite traversals cancel
and the two same-direction traversals add. -/
def pairedFace (twisted : Bool) (n : ℕ) : ℤ →ₗ[ℤ] (Fin n → ℤ) :=
  integral (fun m _ => if twisted then 2*m else 0) (by
    intro x y
    funext i
    cases twisted <;> simp [mul_add])

theorem p204_l08_normal (twisted : Bool) (n : ℕ) :
    Subsingleton (Homology (0 : (Fin n → ℤ) →ₗ[ℤ] ℤ) (pairedFace twisted n)) ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    let d := (0 : (Fin n → ℤ) →ₗ[ℤ] ℤ)
    let z : LinearMap.ker d := ⟨fun _ => 1,rfl⟩
    letI := h
    have e := (p137_l05 d (pairedFace twisted n) z 0).1 (Subsingleton.elim _ _)
    obtain ⟨m,hm⟩ := (p136_l09 (pairedFace twisted n) z.val).1 e
    have hm' := congrFun hm (⟨0,Nat.pos_of_ne_zero hn⟩ : Fin n)
    cases twisted <;> simp [z,pairedFace] at hm' <;> omega
  · rintro rfl
    constructor
    intro a b
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective (relations
      (0 : (Fin 0 → ℤ) →ₗ[ℤ] ℤ) (pairedFace twisted 0)) a
    obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective (relations
      (0 : (Fin 0 → ℤ) →ₗ[ℤ] ℤ) (pairedFace twisted 0)) b
    rw [Subsingleton.elim x y]
abbrev OnlyEmptyPairedSpineHasTrivialFirstGroup := p204_l08_normal

end
end Kinsey.TopologyOfSurfaces.Chapter09
