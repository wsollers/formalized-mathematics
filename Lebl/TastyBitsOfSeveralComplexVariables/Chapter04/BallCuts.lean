import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Hyperplanes
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Dolbeault

/-!
# The Dolbeault–Grothendieck lemma on nested Euclidean balls

For Exercise 4.4.16, enclose the smaller ball in a polydisc cut by a
finite family of inequalities |f| < 1. Choose the cuts so that the
result lies in the larger ball. Introducing an extra disc coordinate
realizes each cut as a coordinate section after a holomorphic shear.
We use Theorem 4.4.5 and the coordinate case of Corollary 4.5.4.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Set Function Metric

namespace BallCuts
variable {n k : ℕ} {U : Set (Space n)} {f : Space n → ℂ}

def cut (U : Set (Space n)) (f : Space n → ℂ) := U ∩ {x | ‖f x‖ < 1}

-- Count the extra inequalities, leaving the initial polydisc arbitrary.
def Region : ℕ → Set (Space n) → Prop
  | 0, U => ∃ r : Radius n, U = definition_1_1_1 0 r
  | k+1, U => ∃ V f, Region k V ∧ Differentiable ℂ f ∧ U = cut V f

def cylinder (U : Set (Space n)) : Set (Space (n+1)) := {z | drop z ∈ U ∧ ‖z 0‖ < 1}

-- Taking the product with a disc leaves the number of cuts unchanged.
lemma Region.cylinder (valid : Region k U) : Region k (BallCuts.cylinder U) := by
  induction k generalizing U with
  | zero =>
    rw [Region] at valid ⊢
    obtain ⟨r,rfl⟩ := valid
    let s : Radius (n+1) := ⟨Fin.cons 1 r.val,by
      intro i
      cases i using Fin.cases
      · simp
      simpa using r.property _⟩
    refine ⟨s,?_⟩
    ext z
    constructor
    · rintro ⟨hz,low⟩ i
      cases i using Fin.cases with
      | zero => simpa [s] using low
      | succ j => simpa [s,drop] using hz j
    intro hz
    exact ⟨fun j => by simpa [s,drop] using hz j.succ,by simpa [s] using hz 0⟩
  | succ k ih =>
    rw [Region] at valid ⊢
    obtain ⟨V,f,previous,hol,rfl⟩ := valid
    refine ⟨BallCuts.cylinder V,f ∘ drop,ih previous,hol.comp (by unfold drop; fun_prop),?_⟩
    ext z
    simp only [BallCuts.cylinder,cut,mem_setOf_eq,mem_inter_iff,comp_apply]
    tauto

def shear (f : Space n → ℂ) (z : Space (n+1)) := face (z 0 + f (drop z)) (drop z)

lemma shear_inverse (z : Space (n+1)) : shear (-f) (shear f z) = z := by
  simp [shear,face]
  funext i
  cases i using Fin.cases <;> simp [drop]

lemma shear_diff (hol : Differentiable ℂ f) : Differentiable ℂ (shear f) := by
  have dropHol : Differentiable ℂ (drop (n := n)) := by unfold drop; fun_prop
  apply differentiable_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [shear,face,Fin.cons_zero]
    exact (show Differentiable ℂ (fun z : Space (n+1) => z 0) by fun_prop).add (hol.comp dropHol)
  | succ j =>
    simp only [shear,face,Fin.cons_succ]
    exact differentiable_pi.mp dropHol j

-- In the sheared cylinder |t + f(z)| < 1 the section t = 0 is the
-- desired cut. Vanishing in two consecutive degrees descends to it.
lemma cut_vanishing (hol : Differentiable ℂ f)
    (cyl : ∀ j : ℕ, ∃ o : IsOpen (cylinder U), Subsingleton (Dolbeault o 0 (j+1)))
    (q : ℕ) : ∃ o : IsOpen (cut U f), Subsingleton (Dolbeault o 0 (q+1)) := by
  let T := shear f ⁻¹' cylinder U
  have inverse (z) : shear f (shear (-f) z) = z := by simpa using (shear_inverse (f := -f) z)
  have back : MapsTo (shear (-f)) (cylinder U) T := by
    intro z hz
    change shear f (shear (-f) z) ∈ cylinder U
    rwa [inverse]
  have opened := (cyl 0).choose
  have openT : IsOpen T := opened.preimage (shear_diff hol).continuous
  have vanish (j : ℕ) : Subsingleton (Dolbeault openT 0 (j+1)) := by
    let e := Pullback.equivalence openT opened (shear_diff hol).differentiableOn
      (shear_diff hol.neg).differentiableOn (mapsTo_preimage _ _) back
      (fun z _ => shear_inverse z) (fun z _ => inverse z) 0 (j+1)
    exact ⟨fun x y => e.symm.injective ((cyl j).choose_spec.elim _ _)⟩
  have sectionEq : face 0 ⁻¹' T = cut U f := by
    ext x
    simp [T,cylinder,shear,face,cut]
  rw [← sectionEq]
  exact ⟨face_open openT 0,corollary_4_5_4_coordinate openT 0 (vanish q) (vanish (q+1))⟩

lemma Region.vanish (valid : Region k U) (j : ℕ) :
    ∃ o : IsOpen U, Subsingleton (Dolbeault o 0 (j+1)) := by
  induction k generalizing n U j with
  | zero =>
    rw [Region] at valid
    obtain ⟨r,rfl⟩ := valid
    exact theorem_4_4_5 (ordinary _ _) 0 (by omega)
  | succ k ih =>
    rw [Region] at valid
    obtain ⟨V,f,previous,hol,rfl⟩ := valid
    exact cut_vanishing hol (ih previous.cylinder) j

lemma finiteCuts {ι : Type*} (r : Radius n) (g : ι → Space n → ℂ)
    (hol : ∀ i, Differentiable ℂ (g i)) (s : Finset ι) :
    Region s.card {z ∈ definition_1_1_1 0 r | ∀ i ∈ s, ‖g i z‖ < 1} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,Region]
    exact ⟨r,by ext; simp⟩
  | @insert i s fresh ih =>
    rw [Finset.card_insert_of_notMem fresh,Region]
    refine ⟨_,g i,ih,hol i,?_⟩
    ext z
    simp [cut,and_left_comm,and_comm]

-- A norm-one complex functional attaining the norm of x - w gives
-- an inequality that keeps the smaller ball and excludes x strictly.
lemma separate {w x : Space n} {s r : ℝ} (positive : 0 < s) (nested : s < r)
    (outside : x ∉ EuclideanBall w r) :
    ∃ g : Space n → ℂ, Differentiable ℂ g ∧
      (∀ z ∈ EuclideanBall w s, ‖g z‖ < 1) ∧ 1 < ‖g x‖ := by
  let E := euclid n
  have lower : r ≤ ‖E (x-w)‖ := by rw [norm_euclid]; exact le_of_not_gt outside
  obtain ⟨L,unit,attains⟩ := exists_dual_vector ℂ (E (x-w))
    (positive.trans_le (nested.le.trans lower)).ne'
  obtain ⟨t,st,tr⟩ := exists_between nested
  have pos := positive.trans st
  let g := fun z => L (E (z-w)) / (t : ℂ)
  refine ⟨g,by unfold g; fun_prop,fun z hz => ?_,?_⟩
  · unfold g
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,div_lt_one pos]
    apply (L.le_opNorm _).trans_lt
    rw [unit,one_mul,norm_euclid]
    exact lt_trans hz st
  unfold g
  rw [attains,norm_div]
  change 1 < ‖(‖E (x-w)‖ : ℂ)‖ / ‖(t : ℂ)‖
  rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),abs_of_pos pos,one_lt_div pos]
  exact tr.trans_le lower

lemma enclosure (w : Space n) {s r : ℝ} (positive : 0 < s) (nested : s < r) :
    ∃ k V, Region k V ∧ EuclideanBall w s ⊆ V ∧ V ⊆ EuclideanBall w r := by
  have bounded : Bornology.IsBounded (EuclideanBall w s) := by
    have compact := (euclid n).toHomeomorph.isCompact_preimage.mpr
      (isCompact_closedBall (euclid n w) s)
    refine compact.isBounded.subset fun z hz => ?_
    change dist (euclid n z) (euclid n w) ≤ s
    rw [dist_eq_norm_sub,← map_sub,norm_euclid]
    exact (show EuclideanLength (z-w) < s from hz).le
  obtain ⟨R,pos,bound⟩ := bounded.exists_pos_norm_lt
  let radius : Radius n := ⟨fun _ => R,fun _ => pos⟩
  have box : EuclideanBall w s ⊆ definition_1_1_1 0 radius := by
    intro z hz i
    exact mem_ball_zero_iff.mpr ((norm_le_pi_norm z i).trans_lt (bound z hz))
  have op : IsOpen (EuclideanBall w r) := by
    have eq : EuclideanBall w r = euclid n ⁻¹' ball (euclid n w) r := by
      ext z
      simp [EuclideanBall,p014_l09,mem_ball,dist_eq_norm_sub,← map_sub,norm_euclid]
    rw [eq]
    exact isOpen_ball.preimage (euclid n).continuous
  -- Only the compact part of the closed polydisc outside the larger
  -- ball needs to be excluded, so finitely many separators suffice.
  let shell := closure (definition_1_1_1 0 radius) \ EuclideanBall w r
  have compact : IsCompact shell := (compact_box _ _).diff op
  choose g hol keep excludePoint using fun x : shell => separate positive nested x.property.2
  let outside (i : shell) := {z | 1 < ‖g i z‖}
  have cover : shell ⊆ ⋃ i, outside i := fun z hz =>
    mem_iUnion.mpr ⟨⟨z,hz⟩,excludePoint ⟨z,hz⟩⟩
  obtain ⟨indices,finite⟩ := compact.elim_finite_subcover outside
    (fun i => isOpen_lt continuous_const (hol i).continuous.norm) cover
  refine ⟨_,_,finiteCuts radius g hol indices,fun z hz => ⟨box hz,fun i _ => keep i z hz⟩,?_⟩
  intro z hz
  by_contra out
  obtain ⟨i,hi,large⟩ := mem_iUnion₂.mp (finite (show z ∈ shell from ⟨subset_closure hz.1,out⟩))
  exact (hz.2 i hi).not_ge (show 1 < ‖g i z‖ from large).le

end BallCuts

/-- Exercise 4.4.16, p. 144. Treat each unbarred slot independently. -/
theorem exercise_4_4_16 {n p q : ℕ} {s r : ℝ} {w : Space n}
    (positive : 0 < s) (nested : s < r) {a : Slot n p → Column n}
    (closed : ∀ T, Cycle (EuclideanBall w r) (q+1) (a T)) :
    ∃ b : Biform (EuclideanBall w s) p q,
      ∀ T S, EqOn (db (b.val T) S) (a T S) (EuclideanBall w s) := by
  obtain ⟨k,V,valid,small,large⟩ := BallCuts.enclosure w positive nested
  obtain ⟨op,vanish⟩ := valid.vanish q
  choose b reg solution using fun T => (p139_l07 op).mp vanish _ (cycle_restrict (closed T) large)
  exact ⟨⟨b,fun T => graded_restrict (reg T) small⟩,fun T S => (solution T S).mono small⟩

abbrev DolbeaultGrothendieckOnBalls := @exercise_4_4_16

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
