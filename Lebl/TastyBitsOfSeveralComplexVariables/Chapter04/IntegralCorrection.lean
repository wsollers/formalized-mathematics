import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cubical
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.CousinDomains

/-!
# Correcting the logarithms in the second Cousin problem

Lebl, p. 155, lines 26–35 and the second footnote. On the ball
refinement the logarithmic defect on triple overlaps takes integral
values after division by 2πi. The comparison with cubical singular
cochains produces integer changes of branch on pairs of balls.
Subtract them, solve the additive problem and exponentiate.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter02 Set Filter Function Cubical Complex
open scoped Topology Real

namespace IntegralCorrection
variable {n : ℕ} {U : Set (Space n)} (B : Cover U U)

def patch (i : U) : Set U := Subtype.val ⁻¹' B.W i

def line (x y : U) (t : J) := (1 - t.val) • x.val + t.val • y.val
lemma line_mem {i x y : U} (cv : Convex ℝ (B.W i))
    (hx : x ∈ patch B i) (hy : y ∈ patch B i) (t : J) :
    line x y t ∈ B.W i :=
  cv hx hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

def segmentPath (i x y : U) (cv : Convex ℝ (B.W i))
    (hx : x ∈ patch B i) (hy : y ∈ patch B i) : Edge U :=
  ⟨fun t => ⟨line x y t,B.sub i (line_mem B cv hx hy t)⟩,by unfold line; fun_prop⟩

variable {B}

-- Contract a path to the center by straight segments. The four
-- sides of the resulting square give an endpoint formula for every
-- closed edge cochain on this patch.
lemma primitive {i : U} (center : i ∈ patch B i) (cv : Convex ℝ (B.W i))
    {a : Edge U → ℤ} (norm : Normalized₁ a) (closed : ∀ Q, (∀ z, Q z ∈ patch B i) → δ a Q = 0) :
    ∃ F : U → ℤ, ∀ p : Edge U, (∀ t, p t ∈ patch B i) → a p = F (p 1) - F (p 0) := by
  classical
  let F (x : U) := if hx : x ∈ patch B i then a (segmentPath B i i x cv center hx) else 0
  refine ⟨F,fun p hp => ?_⟩
  let Q : Face U := ⟨fun z => segmentPath B i i (p z.2) cv center (hp z.2) z.1,
    by simp only [segmentPath,ContinuousMap.coe_mk,line]; fun_prop⟩
  have e := closed Q (fun z => line_mem B cv center (hp z.2) z.1)
  have start : edgeX Q 0 = ContinuousMap.const J i := by
    ext t : 1
    apply Subtype.ext
    simp [Q,edgeX,segmentPath,line]
  have finish : edgeX Q 1 = p := by
    ext t : 1
    apply Subtype.ext
    simp [Q,edgeX,segmentPath,line]
  have sides (t) : edgeY Q t = segmentPath B i i (p t) cv center (hp t) := rfl
  unfold δ at e
  rw [start,finish,norm,sides,sides] at e
  simp only [F,dif_pos (hp 1),dif_pos (hp 0)]
  linear_combination e

-- Subtract the global edge primitive from each local cochain.
-- The remaining closed cochains give integer potentials Fᵢ. Then
-- φᵢⱼ − Fᵢ + Fⱼ is constant on the convex overlap and has the same
-- triple defect as φ.
lemma correct (van : IntegralH2Vanishes U) (center : ∀ i, i ∈ patch B i)
    (cv : ∀ i, Convex ℝ (B.W i)) (φ : U → U → U → ℤ)
    (triple : ∀ i j k x y, x ∈ patch B i → x ∈ patch B j → x ∈ patch B k →
      y ∈ patch B i → y ∈ patch B j → y ∈ patch B k →
      φ i j x + φ j k x - φ i k x = φ i j y + φ j k y - φ i k y) :
    ∃ d : U → U → ℤ, ∀ i j k x, x ∈ patch B i → x ∈ patch B j → x ∈ patch B k →
      d i j + d j k - d i k = φ i j x + φ j k x - φ i k x := by
  classical
  have op (i) : IsOpen (patch B i) := (B.op i).preimage continuous_subtype_val
  obtain ⟨a,norm,closed,edge⟩ := solve_edges op (fun x => ⟨x,center x⟩) φ van triple
  choose F eval using fun i => primitive (center i) (cv i) (norm i) (closed i)
  let D (i j x : U) := φ i j x - F i x + F j x
  have same (i j x y : U) (hx : x ∈ patch B i ∩ patch B j) (hy : y ∈ patch B i ∩ patch B j) :
      D i j x = D i j y := by
    let p := segmentPath B i x y (cv i) hx.1 hy.1
    have left (t) : p t ∈ patch B i := line_mem B (cv i) hx.1 hy.1 t
    have right (t) : p t ∈ patch B j := line_mem B (cv j) hx.2 hy.2 t
    have relation := edge i j p left right
    have start : p 0 = x := by apply Subtype.ext; simp [p,segmentPath,line]
    have finish : p 1 = y := by apply Subtype.ext; simp [p,segmentPath,line]
    rw [eval i p left,eval j p right,start,finish] at relation
    unfold D
    linear_combination relation
  have value (i j) : ∃ c, ∀ x ∈ patch B i ∩ patch B j, c = D i j x := by
    rcases (patch B i ∩ patch B j).eq_empty_or_nonempty with h|⟨y,hy⟩
    · exact ⟨0,by simp [h]⟩
    exact ⟨D i j y,fun x hx => same i j y x hy hx⟩
  choose d hd using value
  refine ⟨d,fun i j k x hi hj hk => ?_⟩
  rw [hd i j _ ⟨hi,hj⟩,hd j k _ ⟨hj,hk⟩,hd i k _ ⟨hi,hk⟩]
  unfold D
  ring

variable {ι : Type*} {A : Cover U ι} {h : ι → ι → Space n → ℂ}

-- On an original patch use h(i,p(k)) v(k) wherever the refined patch k
-- is available. The cocycle identity makes these local formulas agree.
lemma descend (data : definition_4_6_7 A h) (p : U → ι)
    (sub : ∀ i, B.W i ⊆ A.W (p i))
    (solve : p154_l32 B (fun i j => h (p i) (p j))) : p154_l32 A h := by
  obtain ⟨v,dv,nz,ratio⟩ := solve
  have trans (i j k z) (hi : z ∈ A.W i) (hj : z ∈ A.W j) (hk : z ∈ A.W k) :
      h i j z * h j k z = h i k z := by
    apply mul_right_cancel₀ (data.2.1 k i z hk hi).1
    rw [data.2.2 i j k z hi hj hk,(data.2.1 i k z hi hk).2]
  let localUnit (i j z) := h i (p j) z * v j z
  have compatible (i j k) : EqOn (localUnit i j) (localUnit i k)
      ((A.W i ∩ B.W j) ∩ (A.W i ∩ B.W k)) := by
    intro z hz
    have e : v j z / v k z = h (p j) (p k) z := ratio j k ⟨hz.1.2,hz.2.2⟩
    unfold localUnit
    rw [← trans i (p j) (p k) z hz.1.1 (sub j hz.1.2) (sub k hz.2.2),
      mul_assoc,← e,div_mul_cancel₀ _ (nz k _ hz.2.2)]
  choose F onPatch using fun i => glue (fun k => A.W i ∩ B.W k) (localUnit i) (compatible i)
  have unit (i z) (hi : z ∈ A.W i) : F i z ≠ 0 := by
    obtain ⟨k,hk⟩ := B.hit z (A.sub i hi)
    rw [onPatch i k ⟨hi,hk⟩]
    exact mul_ne_zero (data.2.1 _ _ z hi (sub k hk)).1 (nz k z hk)
  refine ⟨F,fun i z hi => ?_,unit,fun i j z hz => ?_⟩
  · obtain ⟨k,hk⟩ := B.hit z (A.sub i hi)
    have d : DifferentiableOn ℂ (localUnit i k) (A.W i ∩ B.W k) :=
      ((data.1 i (p k)).mono (inter_subset_inter Subset.rfl (sub k))).mul
        ((dv k).mono inter_subset_right)
    exact ((d.congr (onPatch i k)).differentiableAt
      (((A.op i).inter (B.op k)).mem_nhds ⟨hi,hk⟩)).differentiableWithinAt
  obtain ⟨k,hk⟩ := B.hit z (A.sub i hz.1)
  apply (div_eq_iff (unit j z hz.2)).mpr
  rw [onPatch i k ⟨hz.1,hk⟩,onPatch j k ⟨hz.2,hk⟩]
  unfold localUnit
  rw [← mul_assoc,trans i j (p k) z hz.1 hz.2 (sub k hk)]

lemma correct_logs (van : IntegralH2Vanishes U) (center : ∀ i, i ∈ patch B i)
    (cv : ∀ i, Convex ℝ (B.W i))
    {k g : U → U → Space n → ℂ} (data : definition_4_6_7 B k)
    (logs : ∀ i j, g i j = -g j i ∧ DifferentiableOn ℂ (g i j) (B.W i ∩ B.W j) ∧
      EqOn (fun z => exp (g i j z)) (k i j) (B.W i ∩ B.W j)) :
    ∃ f, definition_4_6_1 B f ∧
      ∀ i j, EqOn (fun z => exp (f i j z)) (k i j) (B.W i ∩ B.W j) := by
  let τ : ℂ := 2 * π * I
  have nz : τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  let sum (i j k : U) (z : Space n) := g i j z + g j k z - g i k z
  have period (i j l z) (hi : z ∈ B.W i) (hj : z ∈ B.W j) (hl : z ∈ B.W l) :
      ∃ m : ℤ, sum i j l z = m * τ := by
    obtain ⟨m,eq⟩ := p155_l30 data (g := g) (fun a b => (logs a b).2.2) hi hj hl
    rw [(logs l i).1,Pi.neg_apply,← sub_eq_add_neg] at eq
    exact ⟨m,eq⟩
  -- Integrality and connectedness give constancy on each triple overlap.
  have constant (i j l x y) (xi : x ∈ B.W i) (xj : x ∈ B.W j) (xl : x ∈ B.W l)
      (yi : y ∈ B.W i) (yj : y ∈ B.W j) (yl : y ∈ B.W l) :
      sum i j l x = sum i j l y := by
    let V := (B.W i ∩ B.W j) ∩ B.W l
    have a : x ∈ V := ⟨⟨xi,xj⟩,xl⟩
    have b : y ∈ V := ⟨⟨yi,yj⟩,yl⟩
    haveI : PreconnectedSpace V :=
      (isPreconnected_iff_preconnectedSpace.mp (((cv i).inter (cv j)).inter (cv l)).isPreconnected)
    have cont : ContinuousOn (sum i j l) V :=
      ((((logs i j).2.1.continuousOn.mono inter_subset_left).add
        ((logs j l).2.1.continuousOn.mono fun _ h => ⟨h.1.2,h.2⟩))).sub
          ((logs i l).2.1.continuousOn.mono fun _ h => ⟨h.1.1,h.2⟩)
    have one (z : V) : exp (sum i j l z) = 1 :=
      exp_eq_one_iff.mpr (period _ _ _ _ z.property.1.1 z.property.1.2 z.property.2)
    exact isCoveringMap_exp.const_of_comp (continuousOn_iff_continuous_restrict.mp cont)
      (fun a b => Subtype.ext ((one a).trans (one b).symm)) ⟨x,a⟩ ⟨y,b⟩
  -- At x choose the ball centered at x as the third chart. Its
  -- integer defect gives φᵢⱼ(x). The extra terms involving this
  -- chosen chart cancel in φᵢⱼ + φⱼₖ − φᵢₖ.
  have atPoint (i j x : U) : ∃ m : ℤ, x ∈ patch B i → x ∈ patch B j →
      sum i j x x = m * τ := by
    by_cases hx : x ∈ patch B i ∩ patch B j
    · obtain ⟨m,e⟩ := period i j x x hx.1 hx.2 (center x)
      exact ⟨m,fun _ _ => e⟩
    exact ⟨0,fun a b => (hx ⟨a,b⟩).elim⟩
  choose φ eq using atPoint
  have defect (i j l x : U) (a : x ∈ patch B i) (b : x ∈ patch B j) (c : x ∈ patch B l) :
      ((φ i j x + φ j l x - φ i l x : ℤ) : ℂ) * τ = sum i j l x := by
    rw [Int.cast_sub,Int.cast_add,sub_mul,add_mul,← eq i j x a b,← eq j l x b c,← eq i l x a c]
    unfold sum
    ring
  obtain ⟨d,change⟩ := correct van center cv φ (by
    intro i j l x y a b c e f g
    apply Int.cast_injective (α := ℂ)
    apply mul_right_cancel₀ nz
    rw [defect i j l x a b c,defect i j l y e f g]
    exact constant _ _ _ _ _ a b c e f g)
  -- Subtract an integral multiple of 2πi. The exponential is
  -- unchanged and the new triple defects vanish.
  let f (i j : U) (z : Space n) := g i j z - d i j * τ
  have add (i j l z) (a : z ∈ B.W i) (b : z ∈ B.W j) (c : z ∈ B.W l) :
      f i j z + f j l z = f i l z := by
    let x : U := ⟨z,B.sub i a⟩
    have val := defect i j l x a b c
    rw [← change i j l x a b c,Int.cast_sub,Int.cast_add] at val
    dsimp only [sum,x] at val
    unfold f
    linear_combination -val
  have skew (i j z) (a : z ∈ B.W i) (b : z ∈ B.W j) : f i j z + f j i z = 0 := by
    rw [add i j i z a b a]
    linear_combination add i i i z a a a
  refine ⟨f,⟨fun i j => (logs i j).2.1.sub_const _,skew,?_⟩,?_⟩
  · intro i j l z a b c
    rw [add i j l z a b c,skew i l z a c]
  intro i j z hz
  simp only [f,τ,exp_sub,exp_int_mul_two_pi_mul_I,div_one]
  exact (logs i j).2.2 hz

end IntegralCorrection

open IntegralCorrection in
/-- Page 155, second footnote. Vanishing of H²(U, ℤ) on a domain
of holomorphy suffices to solve every multiplicative Cousin problem. -/
theorem p155_l45 {n : ℕ} {U : Set (Space n)} (domain : definition_2_1_1 U)
    (van : Cubical.IntegralH2Vanishes U) {ι : Type*} {A : Cover U ι}
    {h : ι → ι → Space n → ℂ} (data : definition_4_6_7 A h) : p154_l32 A h := by
  obtain ⟨B,p,g,refineCover,logs⟩ := p155_l27 data
  have sub (i) := (refineCover i).2.1
  have refined : definition_4_6_7 B (fun i j => h (p i) (p j)) :=
    ⟨fun i j => (data.1 _ _).mono (inter_subset_inter (sub i) (sub j)),
      fun i j x a b => data.2.1 _ _ x (sub i a) (sub j b),
      fun i j k x a b c => data.2.2 _ _ _ x (sub i a) (sub j b) (sub k c)⟩
  obtain ⟨f,additive,agree⟩ := correct_logs van (fun i => (refineCover i).1)
    (fun i => (refineCover i).2.2) refined logs
  exact descend data p sub (p155_l32 (p153_l04 domain additive) agree)
abbrev CousinIIFromSecondIntegralVanishing := @p155_l45

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
