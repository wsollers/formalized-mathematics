import Bartle.RealAnalysis.Chapter11.Thirds
import Bartle.RealAnalysis.Chapter04.Clusters
import Bartle.RealAnalysis.Chapter02.Periodic

namespace Bartle.RealAnalysis.Chapter11
noncomputable section
open Set Filter Topology Chapter02 Chapter03 Chapter04 Real

variable {x : ℝ} {n k : ℕ}

theorem liftCell (hk : k ∈ codes n) (p : localCoord n k x ∈ cantorSet) : x ∈ cantorSet := by
  have hx := localCell.mpr (cantorSet_subset_unitInterval p)
  exact mem_iInter.mpr fun m => preCantorSet_antitone (Nat.le_add_left m n)
    ((inCell hk hx m).mpr (mem_iInter.mp p m))

theorem cellEnds (hk : k ∈ codes n) :
    (k:ℝ)/3^n ∈ cantorSet ∧ ((k:ℝ)+1)/3^n ∈ cantorSet := by
  have e : (1:ℝ) ∈ cantorSet := by
    rw [← ofDigits_const_last_eq_one 2]
    exact ofDigits_zero_two_sequence_mem_cantorSet (fun _ => by decide)
  constructor
  · apply liftCell hk
    rw [show localCoord n k ((k:ℝ)/3^n) = 0 by unfold localCoord; field_simp <;> ring]
    exact zero_mem_cantorSet
  · apply liftCell hk
    rw [show localCoord n k (((k:ℝ)+1)/3^n) = 1 by unfold localCoord; field_simp <;> ring]
    exact e

def edge (n k : ℕ) (d : ℕ) : ℝ := ((3*k+d : ℕ):ℝ)/3^(n+1)

theorem p328_l43 : IsClosed cantorSet ∧
    ¬ ∃ S : Set (Set ℝ), S.Countable ∧ (∀ I ∈ S, IsClosed I ∧ I.OrdConnected) ∧
      ⋂₀ S = cantorSet := by
  refine ⟨p329_l22,?_⟩
  rintro ⟨S,_,h,e⟩
  have one : (1:ℝ) ∈ cantorSet := by
    simpa using (cellEnds (show 0 ∈ codes 0 by simp [codes])).2
  apply p329_l54 zero_lt_one
  intro x hx
  rw [← e]
  apply mem_sInter.mpr
  intro I hi
  have s : cantorSet ⊆ I := e ▸ sInter_subset_of_mem hi
  exact (h I hi).2.out (s zero_mem_cantorSet) (s one) ⟨hx.1.le,hx.2.le⟩

theorem p329_l62_corrected (hk : k ∈ codes n) :
    edge n k 1 ∈ cantorSet ∧ edge n k 2 ∈ cantorSet ∧
    ∀ x ∈ cell n k, x ∉ preCantorSet (n+1) ↔ x ∈ Ioo (edge n k 1) (edge n k 2) := by
  have l : 3*k ∈ codes (n+1) := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)
  have r : 3*k+2 ∈ codes (n+1) := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)
  refine ⟨by simpa [edge] using (cellEnds l).2,(cellEnds r).1,fun y hy => ?_⟩
  rw [removeMiddle hk hy]
  simp only [localCoord,edge,mem_Ioo,div_lt_iff₀ (show 0 < (3:ℝ)^(n+1) by positivity),
    lt_div_iff₀ (show 0 < (3:ℝ)^(n+1) by positivity)]
  rw [pow_succ]
  push_cast
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> nlinarith

theorem p329_l62_counterexample : 2 ∈ codes 1 ∧ edge 1 2 1 = 7/9 ∧
    (7/9:ℝ) ∈ cantorSet ∧
    (∀ x ∈ cell 1 2, x ∉ preCantorSet 2 ↔ x ∈ Ioo (7/9:ℝ) (8/9)) ∧
    ∀ k n : ℕ, (7/9:ℝ) ≠ 2^k/3^n := by
  have c : 2 ∈ codes 1 := by simp [codes]
  have t := p329_l62_corrected c
  have l : edge 1 2 1 = 7/9 := by norm_num [edge]
  have r : edge 1 2 2 = 8/9 := by norm_num [edge]
  rw [l,r] at t
  refine ⟨c,l,t.1,t.2.2,fun k n e => ?_⟩
  have p : (7:ℕ)*3^n = 2^k*9 := by
    exact_mod_cast ((div_eq_div_iff (by norm_num : (9:ℝ) ≠ 0) (by positivity)).mp e)
  have prime : Nat.Prime 7 := by decide
  have h : 7 ∣ 2^k*9 := by rw [← p]; exact dvd_mul_right _ _
  rcases prime.dvd_mul.mp h with l|r
  · exact (by decide : ¬ (7:ℕ) ∣ 2) (prime.dvd_of_dvd_pow l)
  · exact (by decide : ¬ (7:ℕ) ∣ 9) r

theorem p329_l64 : (range (fun n => edge n 0 1)).Infinite ∧
    range (fun n => edge n 0 1) ⊆ cantorSet := by
  have e : StrictAnti (fun n => edge n 0 1) := by
    intro i j h
    simp only [edge,Nat.mul_zero,zero_add,Nat.cast_one]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
  have z (n : ℕ) : 0 ∈ codes n := by
    induction n with
    | zero => simp [codes]
    | succ n ih => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,ih,rfl⟩)
  exact ⟨infinite_range_of_injective e.injective,range_subset_iff.mpr fun n =>
    (p329_l62_corrected (z n)).1⟩

theorem p330_l04 : SurjOn (@ofDigits 3) univ (Icc 0 1) := ofDigits_SurjOn (by decide)

theorem p330_l10 (d : ℕ → Fin 3) (h : ofDigits d ∉ cantorSet) : ∃ i, d i = 1 := by
  by_contra! e
  exact h (ofDigits_zero_two_sequence_mem_cantorSet e)

theorem p330_l11 (d : ℕ → Fin 3) (h : ofDigits d ∈ Ioo (1/3:ℝ) (2/3)) : d 0 = 1 := by
  have e := scaleDigits (by decide : 1 < 3) d 1
  norm_num [numeral] at e
  have a := ofDigits_le_one (tailAt d 1)
  have b := ofDigits_nonneg (tailAt d 1)
  rcases h with ⟨l,r⟩
  generalize d 0 = j at *
  fin_cases j <;> norm_num at * <;> linarith

theorem p330_l12 (hk : k ∈ codes n) (d : ℕ) (hd : d = 1 ∨ d = 2) :
    twoChoices 3 (edge n k d) ∧ ∃! a : ℕ → Fin 3, (∀ i, a i ≠ 1) ∧ ofDigits a = edge n k d := by
  have m := p329_l62_corrected hk
  have e : edge n k d ∈ cantorSet := by rcases hd with rfl|rfl; exact m.1; exact m.2.1
  have endpt := cantorSet_subset_unitInterval (cellEnds hk).2
  have b : edge n k d ∈ Ioo (0:ℝ) 1 := by
    have dp : 0 < d := by omega
    refine ⟨by unfold edge; positivity,lt_of_lt_of_le ?_ endpt.2⟩
    unfold edge
    rw [pow_succ,div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have dd : (d:ℝ) < 3 := by exact_mod_cast (show d < 3 by omega)
    nlinarith [mul_pos (sub_pos.mpr dd) (show 0 < (3:ℝ)^n by positivity)]
  refine ⟨p061_l36 (by decide) _ b (n+1) (3*k+d) (by unfold edge; push_cast; field_simp),?_⟩
  obtain ⟨u,hu,eu⟩ := (Set.ext_iff.mp cantorSet_eq_zero_two_ofDigits _).mp e
  exact ⟨u,⟨hu,eu⟩,fun v hv => ofDigits_zero_two_sequence_unique hv.1 hu (hv.2.trans eu.symm)⟩

theorem p330_l12_third_counterexample (a : ℕ → Fin 3) : (3:ℝ) ≠ ofDigits a :=
  ne_of_gt ((ofDigits_le_one a).trans_lt (by norm_num))

theorem p330_l12_third_corrected :
    ofDigits (fun i => if i = 0 then (1:Fin 3) else 0) = 1/3 ∧
    ofDigits (fun i => if i = 0 then (0:Fin 3) else 2) = 1/3 := by
  constructor
  · rw [ofDigits_eq_sum_add_ofDigits _ 1]
    norm_num [ofDigits,ofDigitsTerm]
  · rw [ofDigits_eq_sum_add_ofDigits _ 1]
    have h : ofDigits (fun _ => (2:Fin 3)) = 1 := ofDigits_const_last_eq_one 2
    norm_num [ofDigitsTerm,h]

theorem p330_l13 : x ∈ cantorSet ↔ ∃ a : ℕ → Fin 3, (∀ i, a i ≠ 1) ∧ ofDigits a = x := by
  rw [cantorSet_eq_zero_two_ofDigits] <;> rfl

def halfDigit (a : Fin 3) : Fin 2 := ⟨a.val/2, by omega⟩
def binaryMap (x : ℝ) := ofDigits fun i => halfDigit ((cantorToTernary x).get i)

theorem p330_l15 (a : ℕ → Fin 3) (h : ∀ i, a i ≠ 1) :
    binaryMap (ofDigits a) = ofDigits (halfDigit ∘ a) ∧
    ∀ i, 2 * (halfDigit (a i)).val = (a i).val := by
  have eq := ofDigits_zero_two_sequence_unique
    (fun i => cantorToTernary_ne_one (x := ofDigits a) (n := i)) h
    (ofDigits_cantorToTernary (ofDigits_zero_two_sequence_mem_cantorSet h))
  refine ⟨by unfold binaryMap; rw [eq] <;> rfl,fun i => ?_⟩
  have hi := h i
  change 2 * ((a i).val / 2) = (a i).val
  omega

theorem p330_l20 : MapsTo binaryMap cantorSet (Icc 0 1) ∧
    SurjOn binaryMap cantorSet (Icc 0 1) := by
  refine ⟨fun x _ => ⟨ofDigits_nonneg _,ofDigits_le_one _⟩,fun y hy => ?_⟩
  obtain ⟨d,rfl,_⟩ := p060_l57 y hy
  let a : ℕ → Fin 3 := fun i => ⟨2*(d i).val,by have := (d i).isLt; omega⟩
  have h (i : ℕ) : a i ≠ 1 := by
    intro e
    have v := congrArg Fin.val e
    change 2*(d i).val = 1 at v
    omega
  have e : halfDigit ∘ a = d := by funext i; apply Fin.ext; simp [a,halfDigit]
  exact ⟨_,ofDigits_zero_two_sequence_mem_cantorSet h,by rw [(p330_l15 a h).1,e]⟩

theorem p330_l21 : ¬ cantorSet.Countable := fun h =>
  theorem_2_5_5 ((h.image binaryMap).mono p330_l20.2)

theorem p330_l03 :
    ¬ (cantorSet \ range (fun p : ℕ × ℕ => (2:ℝ)^p.1/3^p.2)).Countable :=
  fun h => p330_l21 (h.of_sdiff (countable_range _))

theorem nearby (hx : x ∈ cantorSet) (n : ℕ) :
    ∃ k ∈ codes n, x ∈ cell n k ∧
      (∃ y ∈ cantorSet, (y = (k:ℝ)/3^n ∨ y = ((k:ℝ)+1)/3^n) ∧ y ≠ x ∧
        |y-x| ≤ (1/3:ℝ)^n) ∧
      let z := ((k:ℝ)+1/2)/3^n
      z ∉ cantorSet ∧ |z-x| ≤ (1/3:ℝ)^n := by
  have m : x ∈ preCantorSet n := mem_iInter.mp hx n
  rw [cellCover] at m
  obtain ⟨k,p⟩ := mem_iUnion.mp m
  obtain ⟨hk,u⟩ := mem_iUnion.mp p
  have pow : 0 < (3:ℝ)^n := by positivity
  have bound (y : ℝ) (v : y ∈ cell n k) : |y-x| ≤ (1/3:ℝ)^n := by
    rw [div_pow,one_pow,abs_le]
    unfold cell at u v
    simp only [mem_Icc] at u v
    rw [add_div] at u v
    constructor <;> linarith [u.1,u.2,v.1,v.2]
  have lt : (k:ℝ)/3^n < ((k:ℝ)+1)/3^n := (div_lt_div_iff_of_pos_right pow).mpr (by linarith)
  refine ⟨k,hk,u,?_,?_⟩
  · by_cases e : (k:ℝ)/3^n = x
    · exact ⟨_,(cellEnds hk).2,Or.inr rfl,by linarith,bound _ ⟨lt.le,le_rfl⟩⟩
    · exact ⟨_,(cellEnds hk).1,Or.inl rfl,e,bound _ ⟨le_rfl,lt.le⟩⟩
  · intro z
    have v : z ∈ cell n k := ⟨div_le_div_of_nonneg_right (by linarith) pow.le,
      div_le_div_of_nonneg_right (by linarith) pow.le⟩
    refine ⟨fun h => (removeMiddle hk v).mpr ?_ (mem_iInter.mp h _),bound _ v⟩
    rw [show localCoord n k z = 1/2 by unfold localCoord z; field_simp <;> ring]
    norm_num

theorem approachByCells {u : ℕ → ℝ} (h : ∀ n, |u n-x| ≤ (1/3:ℝ)^n) : Lim u x :=
  smallError (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    (Eventually.of_forall h)

theorem hint_11_1_23 (hx : x ∈ cantorSet) :
    ∃ u, PathTo cantorSet x u ∧ ∀ n, ∃ k ∈ codes n, x ∈ cell n k ∧
      (u n = (k:ℝ)/3^n ∨ u n = ((k:ℝ)+1)/3^n) := by
  choose k hk using nearby hx
  choose u hu using fun n => (hk n).2.2.1
  exact ⟨u,⟨approachByCells fun n => (hu n).2.2.2,fun n _ => ⟨(hu n).1,(hu n).2.2.1⟩⟩,
    fun n => ⟨_,(hk n).1,(hk n).2.1,(hu n).2.1⟩⟩

theorem hint_11_1_24 (hx : x ∈ cantorSet) :
    ∃ u, PathTo cantorSetᶜ x u ∧ ∀ n, ∃ k ∈ codes n, x ∈ cell n k ∧
      u n = ((k:ℝ)+1/2)/3^n := by
  choose k hk using nearby hx
  have p := fun n => (hk n).2.2.2
  exact ⟨fun n => ((k n:ℝ)+1/2)/3^n,⟨approachByCells fun n => (p n).2,
    fun n _ => ⟨(p n).1,fun e => (p n).1 (by dsimp only at e; rw [e]; exact hx)⟩⟩,
    fun n => ⟨_,(hk n).1,(hk n).2.1,rfl⟩⟩

theorem exercise_11_1_23 (hx : x ∈ cantorSet) : Accum cantorSet x :=
  theorem_4_1_2.mpr ((hint_11_1_23 hx).imp fun _ h => h.1)

theorem exercise_11_1_24 (hx : x ∈ cantorSet) : Accum cantorSetᶜ x :=
  theorem_4_1_2.mpr ((hint_11_1_24 hx).imp fun _ h => h.1)

abbrev CantorIntersectionObstruction := @p328_l43
abbrev RemovedEdgesSurvive := @p329_l62_corrected
abbrev SevenNinthsWitness := @p329_l62_counterexample
abbrev InfinitelyManyRemovedEdges := @p329_l64
abbrev TernaryRepresentation := @p330_l04
abbrev MissingPointsUseOne := @p330_l10
abbrev MiddleThirdStartsWithOne := @p330_l11
abbrev AmbiguousEdges := @p330_l12
abbrev NoFractionalTernaryThree := @p330_l12_third_counterexample
abbrev TwoExpansionsOfOneThird := @p330_l12_third_corrected
abbrev CantorDigitTest := @p330_l13
abbrev HalveCantorDigits := @p330_l15
abbrev CantorOntoSegment := @p330_l20
abbrev CantorByBinarySurjection := @p330_l21
abbrev BeyondPowerRatios := @p330_l03
abbrev OtherEndpointsConverge := @hint_11_1_23
abbrev DeletedMidpointsConverge := @hint_11_1_24
abbrev CantorSelfAccumulation := @exercise_11_1_23
abbrev CantorExteriorAccumulation := @exercise_11_1_24

end
end Bartle.RealAnalysis.Chapter11
