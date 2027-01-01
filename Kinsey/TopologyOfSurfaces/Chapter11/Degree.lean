import Kinsey.TopologyOfSurfaces.Chapter09.Invariance
import Kinsey.TopologyOfSurfaces.Chapter10.Balls
import Kinsey.TopologyOfSurfaces.Chapter07.Alternation
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.Group.Int.Units

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter07 Chapter09 Chapter10 CategoryTheory NormedSpace
noncomputable section

variable {n : ℕ}

abbrev Sphere (n : ℕ) := Skin (n+1)
abbrev Coordinate (n : ℕ) := singular (Sphere n) n ≃ₗ[ℤ] ℤ

def action (e : Coordinate n) (f : C(Sphere n, Sphere n)) : ℤ →ₗ[ℤ] ℤ :=
  e.toLinearMap.comp (((homology n).map (TopCat.ofHom f)).hom.comp e.symm.toLinearMap)

theorem p230_l38 (a : ℤ →ₗ[ℤ] ℤ) (z : ℤ) : a z = a 1 * z := by
  simpa [smul_eq_mul, mul_comm] using a.map_smul z (1 : ℤ)
abbrev IntegerActionIsMultiplication := p230_l38

def definition_11_3 (e : Coordinate n) (f : C(Sphere n, Sphere n)) := action e f 1
abbrev Degree := @definition_11_3

theorem p231_l04 (e : Coordinate n) (f : C(Sphere n, Sphere n)) (z : singular (Sphere n) n) :
    e (((homology n).map (TopCat.ofHom f)).hom z) = Degree e f * e z := by
  simpa [Degree, definition_11_3, action] using p230_l38 (action e f) (e z)
abbrev TopClassMultiplier := @p231_l04

theorem p231_l05 (e d : Coordinate n) (f : C(Sphere n,Sphere n)) :
    Degree e f = Degree d f := by
  have coordinateChange (z : singular (Sphere n) n) :
      d z = d (e.symm 1) * e z := by
    have multiplier := p230_l38 (d.toLinearMap.comp e.symm.toLinearMap) (e z)
    change d (e.symm (e z)) = d (e.symm 1) * e z at multiplier
    rwa [e.symm_apply_apply] at multiplier
  have comparison := p231_l04 d f (d.symm 1)
  rw [d.apply_symm_apply, mul_one, coordinateChange, p231_l04 e f,
    mul_left_comm, ← coordinateChange, d.apply_symm_apply, mul_one] at comparison
  exact comparison
abbrev IndependentOfHomologyGenerator := @p231_l05

theorem exercise_11_4 (e : Coordinate n) {f g : C(Sphere n, Sphere n)} (h : f.Homotopic g) :
    Degree e f = Degree e g := by
  unfold Degree definition_11_3 action
  rw [theorem_9_2 h]
abbrev DegreeHomotopyInvariant := @exercise_11_4

theorem exercise_11_5 (e : Coordinate n) (f g : C(Sphere n, Sphere n)) :
    Degree e (f.comp g) = Degree e f * Degree e g := by
  change e (((homology n).map (TopCat.ofHom (f.comp g))).hom (e.symm 1)) = _
  rw [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    p231_l04 e f] <;> rfl
abbrev DegreeProduct := @exercise_11_5

theorem exercise_11_6 (e : Coordinate n) : Degree e (ContinuousMap.id (Sphere n)) = 1 := by
  simp [Degree, definition_11_3, action, TopCat.ofHom_id]
abbrev IdentityDegree := @exercise_11_6

theorem exercise_11_7 (e : Coordinate n) (f : Sphere n ≃ₜ Sphere n) :
    Degree e f = 1 ∨ Degree e f = -1 := by
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v := Degree e f.symm)
  rw [← exercise_11_5, f.toContinuousMap_comp_symm, exercise_11_6]
abbrev HomeomorphismDegree := @exercise_11_7

theorem exercise_11_8 (hn : 0 < n) (e : Coordinate n) (z : Sphere n) :
    Degree e (ContinuousMap.const _ z) = 0 := by
  let f := ContinuousMap.const (Sphere n) ()
  let g := ContinuousMap.const Unit z
  letI := ModuleCat.subsingleton_of_isZero ((p193_l26 Unit).2 n hn)
  change Degree e (g.comp f) = 0
  change e (((homology n).map (TopCat.ofHom (g.comp f))).hom (e.symm 1)) = 0
  have hz : ((homology n).map (TopCat.ofHom f)).hom (e.symm 1) = 0 :=
    Subsingleton.elim _ _
  rw [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    hz, map_zero, map_zero]
abbrev ConstantDegree := @exercise_11_8

theorem p232_l08 {V : Type} (a b : V) (tail : List V) (f : V → V)
    (ha : f a = b) (hb : f b = a) (ht : tail.map f = tail) :
    push f (diff V (word (a::b::tail))) = -diff V (word (a::b::tail)) := by
  have hs : word (b::a::tail) = -word (a::b::tail) := by
    apply eq_neg_of_add_eq_zero_left
    unfold word
    rw [← map_add]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Rel.flip b a tail)
  rw [← LinearMap.comp_apply, ← p160_l09, LinearMap.comp_apply, pushWord,
    List.map_cons, List.map_cons, ha, hb, ht, hs, map_neg]
abbrev ReflectionNegatesOrientedBoundary := @p232_l08

def p232_l23 {X : Type} [TopologicalSpace X] (v : C(X, Point (n+1))) (h : ∀ p, v p ≠ 0) :
    C(X, Sphere n) := by
  refine ⟨fun x => ⟨NormedSpace.normalize (v x),
    mem_sphere_zero_iff_norm.mpr (norm_normalize (h x))⟩, ?_⟩
  apply Continuous.subtype_mk
  have inverseNorm := v.continuous.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (h x))
  exact inverseNorm.smul v.continuous
abbrev Direction := @p232_l23

def Winding {D : Type} [TopologicalSpace D] (e : Coordinate n)
    (v : C(D, Point (n+1))) (c : C(Sphere n, D)) (h : ∀ x, v (c x) ≠ 0) :=
  Degree e (Direction (v.comp c) h)

/-- Both charts and their orientation are part of the data. -/
def rimChart {D : Type} [TopologicalSpace D] (d : Solid (n+1) ≃ₜ D)
    (u : Sphere n ≃ₜ Sphere n) : C(Sphere n,D) :=
  ⟨fun x => d (includeSkin (u x)),d.continuous.comp
    ((continuous_subtype_val.comp u.continuous).subtype_mk _)⟩

def definition_11_5_corrected {D : Set (Point (n+1))} (e : Coordinate n)
    (d : Solid (n+1) ≃ₜ D) -- dimension changed because of Errata Kinsey-012
    (u : Sphere n ≃ₜ Sphere n) (v : C(D,Point (n+1)))
    (h : ∀ x, v (rimChart d u x) ≠ 0) := Winding e v (rimChart d u) h
abbrev WindingOnBallBoundary := @definition_11_5_corrected

variable {D : Type} [TopologicalSpace D]

theorem p233_l08 (e : Coordinate n) (v : C(D, Point (n+1))) (c : C(Sphere n,D))
    (h : ∀ x, v (c x) ≠ 0) (u : Sphere n ≃ₜ Sphere n) :
    Winding e v (c.comp (u : C(Sphere n, Sphere n))) (fun x => h (u x)) =
      Winding e v c h * Degree e u ∧
    (Degree e u = 1 ∨ Degree e u = -1) :=
  ⟨exercise_11_5 e (Direction (v.comp c) h) u, exercise_11_7 e u⟩
abbrev ReparametrizationSign := @p233_l08

theorem exercise_11_10 (e : Coordinate n) (v : C(Point (n+1), Point (n+1)))
    (g : Point (n+1) ≃ₜ Point (n+1)) (c : C(Sphere n, Point (n+1)))
    (h : ∀ x, v (c x) ≠ 0) :
    ∃ h' : ∀ x, (v.comp (g.symm : C(Point (n+1), Point (n+1))))
        (((g : C(Point (n+1), Point (n+1))).comp c) x) ≠ 0,
      Winding e v c h = Winding e (v.comp (g.symm : C(Point (n+1), Point (n+1))))
        ((g : C(Point (n+1), Point (n+1))).comp c) h' := by
  refine ⟨by simpa using h, ?_⟩
  apply congrArg (Degree e)
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp [Direction,p232_l23]
abbrev WindingWithTransportedOrientation := @exercise_11_10

theorem figure_11_9 (hn : 0 < n) (e : Coordinate n) (a : Point (n+1)) (ha : a ≠ 0)
    (c : C(Sphere n, D)) : Winding e (ContinuousMap.const D a) c (fun _ => ha) = 0 := by
  let direction : Sphere n :=
    ⟨NormedSpace.normalize a, mem_sphere_zero_iff_norm.mpr (norm_normalize ha)⟩
  have constantDirection : Direction ((ContinuousMap.const D a).comp c) (fun _ => ha) =
      ContinuousMap.const (Sphere n) direction := by
    apply ContinuousMap.ext
    intro x
    rfl
  unfold Winding
  rw [constantDirection]
  exact exercise_11_8 hn e direction
abbrev ConstantFieldWinding := @figure_11_9

theorem theorem_11_6 (hn : 0 < n) (e : Coordinate n) (d : D ≃ₜ Solid (n+1))
    (v : C(D, Point (n+1))) (c : C(Sphere n, D)) (h : ∀ p, v p ≠ 0) :
    Winding e v c (fun x => h (c x)) = 0 := by
  letI : ContractibleSpace (Solid (n+1)) :=
    (convex_closedBall (0 : Point (n+1)) 1).contractibleSpace
      ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  letI := d.contractibleSpace
  obtain ⟨z,hz⟩ := ((id_nullhomotopic D).comp_left c).comp_right (Direction v h)
  exact (exercise_11_4 e hz).trans (exercise_11_8 hn e z)
abbrev ZeroFreeBallWinding := @theorem_11_6

def definition_11_8 {B : Set (Point (n+1))} (e : Coordinate n)
    (d : Solid (n+1) ≃ₜ B) (u : Sphere n ≃ₜ Sphere n) (v : C(B,Point (n+1)))
    (p : B) (_ : v p = 0) (hz : ∀ q, v q = 0 → q = p)
    (hi : ∀ x, rimChart d u x ≠ p) : ℤ :=
  WindingOnBallBoundary e d u v (fun x h => hi x (hz _ h))
abbrev IndexInOrientedDisc := @definition_11_8

def roundIndex (e : Coordinate n) (v : C(Point (n+1), Point (n+1)))
    (p : Point (n+1)) (r : ℝ) (hr : 0 < r) (hp : v p = 0)
    (hz : ∀ q ∈ Metric.closedBall p r, v q = 0 → q = p) : ℤ :=
  Winding e v ⟨fun x => p + r • x.val, by fun_prop⟩ (by
    intro x h
    have hd : dist (p + r • x.val) p = r := by
      simp [dist_eq_norm,norm_smul,Real.norm_of_nonneg hr.le,Chapter10.unit]
    have he := hz _ (Metric.mem_closedBall.mpr hd.le) h
    rw [he,dist_self] at hd
    exact hr.ne hd)

theorem p234_l12_round (e : Coordinate n) (v : C(Point (n+1), Point (n+1)))
    (p : Point (n+1)) (hp : v p = 0) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hz : ∀ q ∈ Metric.closedBall p (max r s), v q = 0 → q = p) :
    roundIndex e v p r hr hp
      (fun q h => hz q (Metric.closedBall_subset_closedBall (le_max_left r s) h)) =
    roundIndex e v p s hs hp
      (fun q h => hz q (Metric.closedBall_subset_closedBall (le_max_right r s) h)) := by
  let R (t : unitInterval) := (1-t.val)*r + t.val*s
  let F : C(unitInterval × Sphere n,Point (n+1)) :=
    ⟨fun z => v (p + R z.1 • z.2.val),by unfold R; fun_prop⟩
  have hF : ∀ z, F z ≠ 0 := by
    rintro ⟨t,x⟩ h
    have ht := t.property
    have hpos : 0 < R t := by
      unfold R
      rcases eq_or_lt_of_le ht.1 with h0|h0
      · simp [← h0,hr]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hr.le)
          (mul_pos h0 hs)
    have hle : R t ≤ max r s := by
      unfold R
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left r s) (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left (le_max_right r s) ht.1]
    have hd : dist (p + R t • x.val) p = R t := by
      simp [dist_eq_norm,norm_smul,Real.norm_of_nonneg hpos.le,Chapter10.unit]
    have he := hz _ (Metric.mem_closedBall.mpr (hd.le.trans hle)) h
    rw [he,dist_self] at hd
    exact hpos.ne hd
  unfold roundIndex Winding
  apply exercise_11_4
  refine ⟨⟨Direction F hF,fun x => Subtype.ext ?_,fun x => Subtype.ext ?_⟩⟩ <;>
    simp [Direction,p232_l23,F,R]
abbrev IndependenceOfRoundRadius := @p234_l12_round

end
end Kinsey.TopologyOfSurfaces.Chapter11
