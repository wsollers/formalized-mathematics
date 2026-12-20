import Lebl.BasicAnalysis2.Chapter09.Examples
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Set.Card

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Real Chapter08 Lebl.BasicAnalysis1.Chapter05
variable {a b : ℝ} {γ : ℝ → E 2}

def radius (z : E 2) := √(z 0^2+z 1^2)
def phase (z : E 2) (θ : ℝ) := z 0/radius z = cos θ ∧ z 1/radius z = sin θ

private theorem radiusPos {z : E 2} (h : z ∈ punctured) : 0 < radius z :=
  Real.sqrt_pos.2 (radialPositive h)

private theorem direction {z : E 2} (h : z ∈ punctured) :
    ∃ θ ∈ Icc (-π) π, phase z θ := by
  let x := z 0/radius z
  let y := z 1/radius z
  have q : x^2+y^2 = 1 := by
    unfold x y radius
    rw [div_pow,div_pow,← add_div,Real.sq_sqrt (radialPositive h).le,div_self (radialPositive h).ne']
  have X : cos (arccos x) = x :=
    cos_arccos (by nlinarith [sq_nonneg y]) (by nlinarith [sq_nonneg y])
  have Y : sin (arccos x) = |y| := by
    rw [sin_arccos,show 1-x^2 = y^2 by linarith,Real.sqrt_sq_eq_abs]
  have L := arccos_nonneg x
  have R := arccos_le_pi x
  rcases le_total 0 y with i|i
  · exact ⟨arccos x,⟨by linarith [pi_pos],R⟩,X.symm,(abs_of_nonneg i).symm.trans Y.symm⟩
  exact ⟨-arccos x,⟨by linarith,by linarith [pi_pos]⟩,
    by rw [cos_neg,X],by rw [sin_neg,Y,abs_of_nonpos i,neg_neg]⟩

private theorem phaseSmooth (k : Regular γ a b) (m : MapsTo γ (Icc a b) punctured)
    (θ : ℝ) (h : phase (γ a) θ) : phase (γ b) (θ+Work angular γ a b) := by
  obtain ⟨p,v,V,_⟩ := k
  let X := fun t => γ t 0/radius (γ t)
  let Y := fun t => γ t 1/radius (γ t)
  let w := fun t => pairing angular (γ t) (v t)
  let A := fun t => θ+area w a t
  let G := fun t => (X t-cos (A t))^2+(Y t-sin (A t))^2
  have C : ContinuousOn w (Icc a b) := workOn example_9_2_8 _ _ _ _ m V
  have J (t) (ht : t ∈ Icc a b) : HasDerivWithinAt G 0 (Icc a b) t := by
    have D := vectorWithin.mp (V.1 _ ht)
    have R := (((D 0).pow 2).add ((D 1).pow 2)).sqrt (radialPositive (m ht)).ne'
    have N := (radiusPos (m ht)).ne'
    have S : radius (γ t)^2 = γ t 0^2+γ t 1^2 := Real.sq_sqrt (radialPositive (m ht)).le
    have dx : HasDerivWithinAt X (-Y t*w t) (Icc a b) t := by
      convert! (D 0).div R N using 1
      change -Y t*w t = (_ * radius (γ t) - _ * (_ / (2 * radius (γ t)))) / radius (γ t)^2
      simp only [w,Y,pairing,angular,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
        ← S]
      field_simp
      norm_num
      linarith [congrArg (fun z => v t 0*z) S]
    have dy : HasDerivWithinAt Y (X t*w t) (Icc a b) t := by
      convert! (D 1).div R N using 1
      change X t*w t = (_ * radius (γ t) - _ * (_ / (2 * radius (γ t)))) / radius (γ t)^2
      simp only [w,X,pairing,angular,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
        ← S]
      field_simp
      norm_num
      linarith [congrArg (fun z => v t 1*z) S]
    have dA : HasDerivWithinAt A (w t) (Icc a b) t :=
      (exercise_5_3_4 C (left_mem_Icc.mpr p.le) _ ht).const_add θ
    convert! (((dx.sub dA.cos).pow 2).add ((dy.sub dA.sin).pow 2)) using 1
    simp [Pi.sub_apply]
    ring
  have e := theorem_5_3_1 (F := G) (f := fun _ => 0)
    (fun t ht => (J _ ht).continuousWithinAt)
    (fun t ht => (J _ (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (example_5_1_11 p.le 0).1
  have z : G a = 0 := by simp [G,X,Y,A,(p188_l49 w a a).2,h.1,h.2]
  rw [z,(example_5_1_11 p.le 0).2,zero_mul,sub_zero] at e
  have E : Work angular γ a b = area w a b := (p077_l53 p.le V C).2
  rw [E]
  unfold G at e
  exact ⟨show X b = cos (A b) by nlinarith [sq_nonneg (Y b-sin (A b))],
    show Y b = sin (A b) by nlinarith [sq_nonneg (X b-cos (A b))]⟩

theorem p090_l20 (k : Pieces γ a b) (m : MapsTo γ (Icc a b) punctured)
    (θ : ℝ) (h : phase (γ a) θ) : phase (γ b) (θ+Work angular γ a b) := by
  have I := p074_l73 k (workOn example_9_2_8) m
  refine k.induct (P := fun x y => ∀ φ, phase (γ x) φ → phase (γ y) (φ+Work angular γ x y))
    ?_ (fun _ _ l r p => phaseSmooth p (fun _ ht => m (Icc_subset_Icc l r ht))) θ h
  intro x y z l i j r H J φ u
  have e : Work angular γ x z = Work angular γ x y+Work angular γ y z :=
    exercise_5_2_8 I ⟨l,(i.trans j).le.trans r⟩ ⟨l.trans i.le,j.le.trans r⟩ ⟨l.trans (i.trans j).le,r⟩
  rw [e,← add_assoc]; exact J _ (H _ u)
abbrev TransportAngle := @p090_l20 -- 90:20-21 The accumulated angular integral lifts the direction of the moving radius, with positive angle measured counterclockwise.

theorem p090_l14 (k : Pieces γ a b) (m : MapsTo γ (Icc a b) punctured)
    (h : ClosedPath γ a b) : ∃ l : ℤ, Work angular γ a b = 2*π*l := by
  obtain ⟨θ,_,e⟩ := direction (m (left_mem_Icc.mpr k.1.le))
  have H := p090_l20 k m θ e
  rw [← show γ a = γ b from h] at H
  have c : cos (Work angular γ a b) = 1 := by
    rw [show Work angular γ a b = θ+Work angular γ a b-θ by ring,cos_sub,
      ← H.1,← H.2,e.1,e.2,← sq,← sq,add_comm,sin_sq_add_cos_sq]
  obtain ⟨l,u⟩ := (cos_eq_one_iff _).mp c
  exact ⟨l,by rw [← u,mul_comm]⟩
abbrev IntegerPeriods := @p090_l14 -- 90:9-15 Every closed piecewise regular traversal in the punctured plane has integral an integer multiple of two pi, even without a finiteness hypothesis.

private theorem cutDirection {z : E 2} (m : z ∈ punctured) {θ : ℝ} (e : phase z θ)
    (c : cos θ = -1) (s : sin θ = 0) : z ∈ slitᶜ := by
  have u := (div_eq_iff (radiusPos m).ne').mp (e.1.trans c)
  have v := (div_eq_iff (radiusPos m).ne').mp (e.2.trans s)
  rw [slit,compl_compl]
  exact ⟨by linarith [radiusPos m],by linarith⟩

private theorem intermediatePhase (k : Pieces γ a b) (m : MapsTo γ (Icc a b) punctured)
    {θ : ℝ} (h : phase (γ a) θ) (t) (ht : t ∈ Icc a b) :
    phase (γ t) (θ+Work angular γ a t) := by
  rcases ht.1.eq_or_lt with e|l
  · subst t
    have eq : Work angular γ a a = 0 := (p188_l49 _ a a).2
    simpa [eq] using h
  exact p090_l20 (k.restrict le_rfl l ht.2) (fun _ hz => m (Icc_subset_Icc le_rfl ht.2 hz)) θ h

theorem p090_l16 (k : Pieces γ a b) (m : MapsTo γ (Icc a b) punctured)
    (u : γ a ∈ slitᶜ) (v : γ b ∈ slitᶜ) (h : MapsTo γ (Ioo a b) slit) :
    Work angular γ a b ∈ ({-(2*π),0,2*π} : Set ℝ) := by
  have P {z : E 2} (i : z ∈ punctured) (l : z ∈ slitᶜ) : phase z π := by
    rw [slit,compl_compl] at l
    have R : radius z = -z 0 := by simp [radius,l.2,Real.sqrt_sq_eq_abs,abs_of_nonpos l.1]
    have t := radiusPos i
    rw [R] at t
    simp [phase,l.2,R,div_neg,div_self (show z 0 ≠ 0 by linarith)]
  have A := P (m (left_mem_Icc.mpr k.1.le)) u
  have B := P (m (right_mem_Icc.mpr k.1.le)) v
  have W := p090_l20 k m π A
  have E : cos (Work angular γ a b) = 1 := by
    have e := W.1.symm.trans B.1
    rw [add_comm,cos_add_pi,cos_pi] at e
    linarith
  have C : ContinuousOn (Work angular γ a) (Icc a b) :=
    (theorem_5_3_3 (p074_l73 k (workOn example_9_2_8) m)).1
  have Z : Work angular γ a a = 0 := (p188_l49 _ a a).2
  have avoid (t) (ht : t ∈ Ioo a b) (e : Work angular γ a t = 2*π ∨ Work angular γ a t = -(2*π)) :
      False := by
    have D := intermediatePhase k m A t (Ioo_subset_Icc_self ht)
    apply (show γ t ∈ slitᶜ from cutDirection (m (Ioo_subset_Icc_self ht)) D ?_ ?_) (h ht)
    all_goals rcases e with e|e <;> simp [e,← sub_eq_add_neg,cos_add_two_pi,sin_add_two_pi,
      cos_sub_two_pi,sin_sub_two_pi]
  rcases lt_trichotomy (Work angular γ a b) (2*π) with l|l|l
  · rcases lt_trichotomy (Work angular γ a b) (-(2*π)) with r|r|r
    · obtain ⟨t,ht,e⟩ := intermediate_value_Ioo' k.1.le C
        (show -(2*π) ∈ Ioo _ _ from ⟨r,by rw [Z]; linarith [pi_pos]⟩)
      exact (avoid t ht (.inr e)).elim
    · simp [r]
    simp [(cos_eq_one_iff_of_lt_of_lt r l).mp E]
  · simp [l]
  obtain ⟨t,ht,e⟩ := intermediate_value_Ioo k.1.le C
    (show 2*π ∈ Ioo _ _ from ⟨by rw [Z]; exact two_pi_pos,l⟩)
  exact (avoid t ht (.inl e)).elim
abbrev OneExcursion := @p090_l16 -- 90:16-19 A path meeting the cut only at its ends cannot accumulate more than one turn in either direction.

theorem exercise_9_3_10_corrected (k : Pieces γ a b) (m : MapsTo γ (Icc a b) punctured)
    (h : ClosedPath γ a b) (f : (slitᶜ ∩ Trace γ a b).Finite) :
    let visits := Icc a b ∩ γ ⁻¹' slitᶜ
    visits.Finite ∧ ∃ l : ℤ, Work angular γ a b = 2*π*l ∧ l.natAbs ≤ visits.ncard := by
  intro visits
  have F : visits.Finite := (f.biUnion fun z _ => finiteVisits k z).subset
    (fun t ht => mem_biUnion (show γ t ∈ slitᶜ ∩ Trace γ a b from
      ⟨ht.2,mem_image_of_mem _ ht.1⟩) ⟨ht.1,rfl⟩)
  obtain ⟨l,e⟩ := p090_l14 k m h
  refine ⟨F,l,e,?_⟩
  obtain ⟨θ,H,A⟩ := direction (m (left_mem_Icc.mpr k.1.le))
  let W := fun t => θ+Work angular γ a t
  have C : ContinuousOn W (Icc a b) := continuousOn_const.add
    (theorem_5_3_3 (p074_l73 k (workOn example_9_2_8) m)).1
  have Z : W a = θ := by rw [show W a = θ+0 from congrArg (θ+·) (p188_l49 _ a a).2,add_zero]
  have B : W b = θ+2*π*l := by unfold W; rw [e]
  let level := fun i : Fin l.natAbs =>
    if 0 ≤ l then π+(i.val:ℝ)*(2*π) else -(π+(i.val:ℝ)*(2*π))
  have visit (i : Fin l.natAbs) : ∃ t ∈ visits, W t = level i := by
    have T : level i ∈ W '' Icc a b := by
      have q : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
      have u : (i.val:ℝ)+1 ≤ l.natAbs := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
      by_cases p : 0 ≤ l
      · have n : (l.natAbs:ℝ) = l := by simpa using congrArg (Int.cast (R := ℝ)) (show (l.natAbs:ℤ) = l by omega)
        apply intermediate_value_Icc k.1.le C
        rw [Z,B]; simp only [level,if_pos p,mem_Icc]
        rw [n] at u
        constructor <;> nlinarith [H.1,H.2,pi_pos,mul_nonneg q pi_pos.le,mul_le_mul_of_nonneg_right u pi_pos.le]
      have n : (l.natAbs:ℝ) = -l := by simpa using congrArg (Int.cast (R := ℝ)) (show (l.natAbs:ℤ) = -l by omega)
      apply intermediate_value_Icc' k.1.le C
      rw [Z,B]; simp only [level,if_neg p,mem_Icc]
      rw [n] at u
      constructor <;> nlinarith [H.1,H.2,pi_pos,mul_nonneg q pi_pos.le,mul_le_mul_of_nonneg_right u pi_pos.le]
    obtain ⟨t,ht,L⟩ := T
    have E : phase (γ t) (level i) := L ▸ (show phase (γ t) (W t) from intermediatePhase k m A t ht)
    refine ⟨t,⟨ht,cutDirection (m ht) E ?_ ?_⟩,L⟩ <;>
      unfold level <;> split <;> simp only [cos_neg,sin_neg,cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi,cos_pi,sin_pi] <;> norm_num
  choose t T L using visit
  have I : Function.Injective t := by
    intro i j eq
    have u := (L i).symm.trans ((congrArg W eq).trans (L j))
    simp only [level] at u
    split at u <;> have v : (i.val:ℝ) = j.val := by
      apply mul_right_cancel₀ two_pi_pos.ne'; linarith
    all_goals exact Fin.ext (by exact_mod_cast v)
  simpa using ncard_le_ncard_of_injOn (s := univ) t (fun i _ => T i) I.injOn F
abbrev CountParameterVisits := @exercise_9_3_10_corrected -- 90:3-21 Count parameter visits instead of distinct image points. Each full turn forces a different odd multiple of pi in the angle lift.

end Lebl.BasicAnalysis2.Chapter09
