import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Laurent
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Triangle
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.BallCuts

/-!
# Dolbeault vanishing on products with punctured factors

Exercise 4.4.18, p. 145. This supplied proof uses the products of
Exercise 1.2.4. We realize all the negative powers allowed there by
ordinary monomials in one extra coordinate t and the original ones.
This lets us apply Theorem 4.4.5 directly. We use the extension and
restriction argument of §4.5 to descend to the graph.
If f is the product of the punctured coordinates relative to their
centers, the graph t f(z) = 1 lies in an ordinary polydisc times ℂ.
We extend a closed column from a neighborhood of the graph, solve
on the whole cylinder, and take the trace in graph coordinates.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Set Function

namespace PuncturedProducts
open BallCuts Pullback
variable {n q : ℕ} {U : Set (Space n)} {f : Space n → ℂ}

lemma drop_face (x : Space n) (c : ℂ) : drop (face c x) = x := by
  funext i
  simp [drop,face]

lemma drop_shear (z : Space (n+1)) : drop (shear f z) = drop z := drop_face _ _

lemma shear_maps (U : Set (Space n)) (f : Space n → ℂ) :
    MapsTo (shear f) (drop ⁻¹' U) (drop ⁻¹' U) := by
  intro z hz
  change drop (shear f z) ∈ U
  rwa [drop_shear]

lemma shear_hol (hol : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (shear f) (drop ⁻¹' U) := by
  have projection : Differentiable ℂ (drop (n := n)) := by unfold drop; fun_prop
  apply differentiableOn_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [shear,face,Fin.cons_zero]
    exact (show Differentiable ℂ (fun z : Space (n+1) => z 0) by fun_prop).differentiableOn.add
      (hol.comp projection.differentiableOn (mapsTo_preimage _ _))
  | succ j =>
    simp only [shear,face,Fin.cons_succ]
    exact (differentiable_pi.mp projection j).differentiableOn

-- When a closed extension agrees with the inverse pullback on the
-- graph, shearing back gives the original column on the zero section.
lemma along_graph (o : IsOpen U) (hol : DifferentiableOn ℂ f U)
    {b : Column (n+1)} {a : Column n} {x : Space n} (hx : x ∈ U)
    (agreement : ∀ S, b S (shear f (face 0 x)) =
      pull (shear (-f)) (liftColumn a) S (shear f (face 0 x))) (S : Block n) :
    pull (shear f) b (liftSet S) (face 0 x) = a S x := by
  have v : IsOpen (drop ⁻¹' U) := o.preimage (by unfold drop; fun_prop)
  have point : face 0 x ∈ drop ⁻¹' U := by rwa [mem_preimage,drop_face]
  have inv : LeftInvOn (shear (-f)) (shear f) (drop ⁻¹' U) := fun z _ => shear_inverse z
  change action (rows (shear f) (face 0 x))
    (fun T => b T (shear f (face 0 x))) (liftSet S) = _
  rw [funext agreement]
  change action _ (action (rows (shear (-f)) (shear f (face 0 x)))
    (fun T => liftColumn a T (shear (-f) (shear f (face 0 x))))) _ = _
  rw [cancel _ _ (leftRows v v (shear_hol hol) (shear_hol hol.neg)
    (shear_maps U f) inv point),shear_inverse,lift_coeff,comp_apply,drop_face]

-- Remove the zero set by adding one coordinate. On the graph it is
-- forced to be the reciprocal, even when the zero set is not smooth.
lemma vanishing_off_zeros (hol : Differentiable ℂ f)
    (o : IsOpen U) (v : IsOpen (drop ⁻¹' U))
    (low : Subsingleton (Dolbeault v 0 q))
    (high : Subsingleton (Dolbeault v 0 (q+1))) :
    ∃ w : IsOpen (U ∩ {x | f x ≠ 0}), Subsingleton (Dolbeault w 0 q) := by
  let V := U ∩ {x | f x ≠ 0}
  have w : IsOpen V := o.inter (isOpen_ne_fun hol.continuous continuous_const)
  have t : IsOpen (drop ⁻¹' V) := w.preimage (by unfold drop; fun_prop)
  have sub : drop ⁻¹' V ⊆ drop ⁻¹' U := fun _ hz => hz.1
  let g := fun x => (f x)⁻¹
  have inv : DifferentiableOn ℂ g V := hol.differentiableOn.inv (fun _ hx => hx.2)
  let H := fun z : Space (n+1) => z 0 * f (drop z) - 1
  have dH : Differentiable ℂ H := by unfold H drop; fun_prop
  have hit (z) (hz : z ∈ drop ⁻¹' U) (zero : H z = 0) : z ∈ drop ⁻¹' V := by
    refine ⟨hz,fun bad => ?_⟩
    simp [H,bad] at zero
  refine ⟨w,(p139_l07 _).mpr ?_⟩
  intro a closed
  have nearGraph := pull_cycle t t (shear_hol inv.neg) (shear_maps V (-g)) (lift_closed w closed)
  obtain ⟨b,cl,onGraph⟩ := p148_l26 v t sub dH.differentiableOn hit high nearGraph
  have maps : MapsTo (shear g) (drop ⁻¹' V) (drop ⁻¹' U) :=
    fun _ hz => sub (shear_maps V g hz)
  obtain ⟨c,regularity,primitive⟩ := pull_boundary t v (shear_hol inv) maps ((p139_l07 v).mp low b cl)
  obtain ⟨smooth,commutes⟩ := trace_db t regularity 0
  have sectionSub : V ⊆ face 0 ⁻¹' (drop ⁻¹' V) := by
    intro x hx
    rwa [mem_preimage,mem_preimage,drop_face]
  refine ⟨_,graded_restrict smooth sectionSub,fun S x hx => ?_⟩
  refine (commutes S (sectionSub hx)).trans ((primitive (liftSet S) (sectionSub hx)).trans ?_)
  apply along_graph w inv hx
  intro T
  apply onGraph T _ (maps (sectionSub hx))
  have cancels : g x * f x = 1 := inv_mul_cancel₀ hx.2
  have first (a : ℂ) (y : Space n) : face a y 0 = a := Fin.cons_zero _ _
  simp [H,shear,drop_face,first,cancels]

lemma plane_product {a : Space n} (base : p022_l06 a U) :
    p022_l06 (face 0 a) (drop ⁻¹' U) := by
  obtain ⟨D,rfl,valid⟩ := base
  refine ⟨Fin.cons univ D,?_,?_⟩
  · ext z
    constructor
    · intro hz i _
      cases i using Fin.cases with
      | zero => simp
      | succ j => simpa [drop] using hz j (mem_univ j)
    intro hz j _
    simpa [drop] using hz j.succ (mem_univ _)
  intro i
  cases i using Fin.cases with
  | zero => simp
  | succ j => simpa only [face,Fin.cons_succ] using valid j

lemma base_product (a : Space n) {B : Fin n → Set ℂ} (valid : Laurent.shape B) :
    p022_l06 a {x | ∀ i, (x-a) i ∈ B i} := by
  refine ⟨fun i => {z | z - a i ∈ B i},by ext x; simp [Set.pi],?_⟩
  intro i
  rcases valid i with e|⟨r,pos,e⟩
  · left; simp [e]
  right
  refine ⟨r,pos,?_⟩
  ext z
  simp [e,Metric.mem_ball,dist_eq_norm]

end PuncturedProducts

open PuncturedProducts Laurent in
theorem exercise_4_4_18 {n q : ℕ} (a : Space n) (B : Fin n → Set ℂ) (S : Finset (Fin n))
    (valid : shape B) (p : ℕ) (positive : 1 ≤ q) :
    ∃ o : IsOpen {x | x-a ∈ region B S}, Subsingleton (Dolbeault o p q) := by
  let U := {x : Space n | ∀ i, (x-a) i ∈ B i}
  -- On the graph the inverse of a selected difference is t times the
  -- product of the other differences. An empty product gives t = 1.
  let f := fun x : Space n => ∏ i ∈ S, (x i - a i)
  have hol : Differentiable ℂ f := by unfold f; fun_prop
  have domain : {x | x-a ∈ region B S} = U ∩ {x | f x ≠ 0} := by
    ext x
    simp only [region,U,f,mem_inter_iff,mem_setOf_eq,Pi.sub_apply,Finset.prod_ne_zero_iff]
    exact forall_and
  have base := base_product a valid
  have cylinder := plane_product base
  obtain ⟨o,_⟩ := theorem_4_4_5 base 0 positive
  obtain ⟨v,low⟩ := theorem_4_4_5 cylinder 0 positive
  obtain ⟨_,high⟩ := theorem_4_4_5 cylinder 0 (show 1 ≤ q+1 by omega)
  rw [domain]
  obtain ⟨w,vanish⟩ := vanishing_off_zeros hol o v low high
  exact ⟨w,(exercise_4_4_6 w).mp vanish p⟩

abbrev DolbeaultVanishingOnPuncturedProducts := @exercise_4_4_18

-- Exercise 4.4.20, p. 145. The ratio w/z identifies the Hartogs
-- triangle with a bidisc punctured in its first factor only.
open Chapter02 Laurent in
theorem exercise_4_4_20 {q : ℕ} (p : ℕ) (positive : 1 ≤ q) :
    ∃ o : IsOpen triangle, Subsingleton (Dolbeault o p q) := by
  let discs : Fin 2 → Set ℂ := fun _ => Metric.ball 0 1
  have valid : shape discs := fun _ => Or.inr ⟨1,one_pos,rfl⟩
  have product : regularSet (UnitPolydisc 2) (fun z => z 0) =
      {z | z - 0 ∈ region discs {0}} := by
    ext z
    change z ∈ UnitPolydisc 2 ∧ z 0 ≠ 0 ↔ _
    rw [p013_l32]
    simp [region,discs,Metric.mem_ball,forall_and]
  have vanishing := exercise_4_4_18 0 discs {0} valid p positive
  rw [← product] at vanishing
  obtain ⟨_,trivialGroup⟩ := vanishing
  obtain ⟨domain,F,G,chart⟩ := triangle_coordinates
  obtain ⟨transfer⟩ := exercise_4_4_5 exercise_2_6_10_a.1 domain chart p q
  exact ⟨exercise_2_6_10_a.1.1,⟨fun x y => transfer.injective (trivialGroup.elim _ _)⟩⟩

abbrev DolbeaultVanishingOnHartogsTriangle := @exercise_4_4_20

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
