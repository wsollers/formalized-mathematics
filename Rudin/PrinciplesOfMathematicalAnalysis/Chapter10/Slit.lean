import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.SegmentPotential
import Mathlib.Analysis.Normed.Module.Connected

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "Q" => example_10_4_simplex
local notation "S" => definition_10_26_simplex
local notation "F" => definition_10_11_integral
variable {n : ℕ} {E : Set (R n)}
variable {ω : (Fin 1 → Fin n) → (R n) → ℝ}
local notation "L" => helper_covector
local notation "P" => helper_segment_period

theorem helper_fan (h : definition_10_34_closed E ω) (p x : R n)
    (s : MapsTo (S ![p,x,x]) (Q 2) E) :
    ∀ᶠ y in 𝓝 x, P ω p y - P ω p x = P ω x y := by
  let T := fun z : (R n) × (R 2) => p + z.2 0 • (x-p) + z.2 1 • (z.1-p)
  have e (y : R n) (u : R 2) : S ![p,x,y] u = T (y,u) := by
    simp [definition_10_26_simplex,Fin.sum_univ_two,T,add_assoc]
  have r : ({x} : Set (R n)) ×ˢ Q 2 ⊆ T ⁻¹' E := by
    rintro ⟨y,u⟩ ⟨hy,hu⟩
    change y = x at hy
    change T (y,u) ∈ E
    rw [hy,← e]
    exact s hu
  obtain ⟨O,V,i,_,j,l,q⟩ := generalized_tube_lemma isCompact_singleton example_10_4_compact
    (h.1.preimage (show Continuous T by unfold T; fun_prop)) r
  filter_upwards [i.mem_nhds (j rfl)] with y hy
  apply helper_triangle_stokes h
  refine definition_10_30_image h.1 h.1 contDiffOn_id (mapsTo_id E) _ ?_
  intro u hu
  rw [e]
  exact q (a := (y,u)) ⟨hy,l hu⟩
noncomputable abbrev NearbyTriangleIncrements := @helper_fan

def helper_slit (a : ℝ) : Set (R 3) := {x | (x 0 ≠ 0 ∨ x 1 ≠ 0) ∨ 0 < a * x 2}
noncomputable abbrev SpaceWithoutHalfAxis := @helper_slit
local notation "U" => helper_slit

def helper_pole (a : ℝ) : R 3 := ![0,0,a]
noncomputable abbrev VerticalPole := @helper_pole
local notation "A" => helper_pole
local notation "W" => ({0}ᶜ : Set (R 3))

theorem helper_slit_open (a : ℝ) : IsOpen (U a) :=
  ((isOpen_ne_fun (continuous_apply 0) continuous_const).union
    (isOpen_ne_fun (continuous_apply 1) continuous_const)).union
    (isOpen_lt continuous_const (continuous_const.mul (continuous_apply 2)))
noncomputable abbrev OpenSlitSpace := @helper_slit_open

theorem helper_slit_fan {a : ℝ} (ha : a ≠ 0) {x : R 3} (hx : x ∈ U a) :
    MapsTo (S ![A a,x,x]) (Q 2) W := by
  intro u hu
  let t := u 0 + u 1
  have l : 0 ≤ t := add_nonneg (hu.1 0) (hu.1 1)
  have b : t ≤ 1 := by simpa [Fin.sum_univ_two,t] using hu.2
  have e : S ![A a,x,x] u = (1-t) • A a + t • x := by
    simp [definition_10_26_simplex,Fin.sum_univ_two,t];module
  rw [e]
  intro h
  change (1-t) • A a + t • x = 0 at h
  have z := congrFun h 2
  simp [helper_pole] at z
  rcases l.eq_or_lt with r|r
  · simp [← r,ha] at z
  rcases hx with (v|v)|v
  · have q := congrFun h 0
    simp [helper_pole,r.ne',v] at q
  · have q := congrFun h 1
    simp [helper_pole,r.ne',v] at q
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (sq_nonneg a),mul_pos r v,congrArg (a * ·) z]
noncomputable abbrev SlitFanAvoidsOrigin := @helper_slit_fan

theorem helper_slit_overlap : IsConnected (U 1 ∩ U (-1)) := by
  let f := fun z : (R 2) × ℝ => ![z.1 0,z.1 1,z.2]
  have a : 1 < Module.rank ℝ (R 2) := by simp [rank_pi]
  have b := (isPathConnected_compl_singleton_of_one_lt_rank a 0).isConnected
  have c : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [f] <;> fun_prop
  have e : U 1 ∩ U (-1) = f '' (({0}ᶜ : Set (R 2)) ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨u,v⟩
      refine ⟨(![x 0,x 1],x 2),⟨?_,trivial⟩,?_⟩
      · intro h
        change (![x 0,x 1] : R 2) = 0 at h
        have p : x 0 = 0 := congrFun h 0
        have q : x 1 = 0 := congrFun h 1
        simp [helper_slit,p,q] at u v
        linarith
      funext i; fin_cases i <;> rfl
    rintro ⟨⟨y,t⟩,⟨hy,_⟩,rfl⟩
    have q : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
      by_contra! h
      apply hy
      change y = 0
      funext i;fin_cases i <;> simp [h]
    exact ⟨Or.inl q,Or.inl q⟩
  rw [e]
  exact (b.prod isConnected_univ).image _ c.continuousOn
noncomputable abbrev ConnectedAxisComplement := @helper_slit_overlap

theorem exercise_10_26 {η : (Fin 1 → Fin 3) → (R 3) → ℝ}
    (h : definition_10_34_closed W η) : definition_10_34 W η := by
  classical
  let f := P η (A 1)
  let g := P η (A (-1))
  have b {a : ℝ} (ha : a ≠ 0) {x : R 3} (hx : x ∈ U a) :=
    helper_fan h (A a) x (helper_slit_fan ha hx)
  have d (x) (hx : x ∈ U 1 ∩ U (-1)) :
      HasFDerivAt (fun y => f y - g y) (0 : (R 3) →L[ℝ] ℝ) x := by
    apply (hasFDerivAt_const (𝕜 := ℝ) (f x - g x) x).congr_of_eventuallyEq
    filter_upwards [b one_ne_zero hx.1,b (by norm_num : (-1:ℝ) ≠ 0) hx.2] with y u v
    change f y - g y = f x - g x
    unfold f g
    linarith
  obtain ⟨c,r⟩ := ((helper_slit_open 1).inter (helper_slit_open (-1))).exists_is_const_of_fderiv_eq_zero
    helper_slit_overlap.isPreconnected (fun x hx => (d x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (d x hx).fderiv)
  let G := fun x => if x ∈ U 1 then f x else g x + c
  have l (x) (hx : x ∈ U (-1)) : G x = g x + c := by
    unfold G
    split
    · rename_i m
      linarith [show f x - g x = c from r x ⟨m,hx⟩]
    rfl
  have a := fun I => (h.2.1 I).continuousOn
  refine (remarks_10_35_primitive h.1 a).mpr ⟨G,helper_increments h.1 a ?_⟩
  intro x hx
  by_cases t : x ∈ U 1
  · filter_upwards [(helper_slit_open 1).mem_nhds t,b one_ne_zero t] with y u v
    simpa [G,t,u,f] using v
  have m : x ∈ U (-1) := by
    by_contra q
    simp [helper_slit] at t q
    apply hx
    change x = 0
    funext i;fin_cases i <;> simp <;> linarith
  filter_upwards [(helper_slit_open _).mem_nhds m,b (by norm_num : (-1:ℝ) ≠ 0) m] with y u v
  rw [l _ u,l _ m,add_sub_add_right_eq_sub]
  exact v
noncomputable abbrev PuncturedSpacePotential := @exercise_10_26

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
