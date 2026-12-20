import Zorich.MathematicalAnalysis1.Chapter06.NodalError
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.Polynomial.Taylor

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Polynomial
variable {a b : ℝ}

-- Solution of Exercise 5.3.11(d), PDF 253, lines 16–28.
-- A multiset lists each node once for every prescribed derivative,
-- starting with order zero. Part (c) supplies the Rolle step.

-- The multiplicity of a node is its count in the multiset.
def hermiteProduct (s : Multiset ℝ) : ℝ[X] :=
  (s.map fun t => X - C t).prod

private lemma hMonic (s : Multiset ℝ) : (hermiteProduct s).Monic := by
  induction s using Multiset.induction_on with
  | empty => simp [hermiteProduct]
  | cons t s ih =>
    simpa [hermiteProduct] using (monic_X_sub_C t).mul ih

private lemma hCount (s : Multiset ℝ) (t : ℝ) :
    (hermiteProduct s).rootMultiplicity t = s.count t := by
  rw [← count_roots,hermiteProduct,roots_multiset_prod_X_sub_C]

private lemma hZero {s : Multiset ℝ} {t : ℝ} {k : ℕ} (lt : k < s.count t) :
    (derivative^[k] (hermiteProduct s)).eval t = 0 :=
  isRoot_iterate_derivative_of_lt_rootMultiplicity (by rwa [hCount])

private lemma hNonzero (s : Multiset ℝ) (t : ℝ) :
    (derivative^[s.count t] (hermiteProduct s)).eval t ≠ 0 := by
  intro z
  have h : s.count t < (hermiteProduct s).rootMultiplicity t := by
    apply lt_rootMultiplicity_of_isRoot_iterate_derivative (hMonic s).ne_zero
    intro k le
    rcases le.eq_or_lt with rfl|lt
    · exact z
    exact hZero lt
  rw [hCount] at h
  exact lt_irrefl _ h

-- Add one condition at a time. The old product annihilates all earlier
-- data, but its next derivative at the chosen node is nonzero.
theorem hermiteInterpolation (s : Multiset ℝ) (F : ℕ → ℝ → ℝ) :
    ∃! P : ℝ[X], P.degree < s.card ∧
      ∀ t, ∀ k < s.count t, (derivative^[k] P).eval t = F k t := by
  have existsP : ∃ P : ℝ[X], P.degree < s.card ∧
      ∀ t, ∀ k < s.count t, (derivative^[k] P).eval t = F k t := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨0,by simp,by simp⟩
    | cons t s ih =>
      obtain ⟨P,deg,jets⟩ := ih
      let W := hermiteProduct s
      let c := ((derivative^[s.count t] P).eval t - F (s.count t) t) /
        (derivative^[s.count t] W).eval t
      refine ⟨P - c • W,?_,?_⟩
      · have wd : W.degree = s.card := by
          rw [degree_eq_natDegree (hMonic s).ne_zero]
          exact congrArg _ (natDegree_multiset_prod_X_sub_C_eq_card s)
        rw [Multiset.card_cons]
        refine lt_of_le_of_lt ((degree_sub_le _ _).trans
          (max_le deg.le ((degree_smul_le c W).trans wd.le))) ?_
        exact_mod_cast Nat.lt_succ_self s.card
      intro u k hk
      rw [iterate_derivative_sub,iterate_derivative_smul,eval_sub,eval_smul,smul_eq_mul]
      rw [Multiset.count_cons] at hk
      by_cases lt : k < s.count u
      · rw [jets u k lt,show (derivative^[k] W).eval u = 0 from hZero lt,mul_zero,sub_zero]
      have e : u = t := by by_contra ne; simp [ne,lt] at hk
      subst u
      simp only [if_true] at hk
      obtain rfl : k = s.count t := by omega
      dsimp [c,W]
      rw [div_mul_cancel₀ _ (hNonzero s t),sub_sub_cancel]
  obtain ⟨P,deg,jets⟩ := existsP
  refine ⟨P,⟨deg,jets⟩,?_⟩
  rintro Q ⟨dq,jq⟩
  by_contra neq
  have nz := sub_ne_zero.mpr neq
  have sub : s ≤ (Q-P).roots := by
    apply Multiset.le_iff_count.mpr
    intro t
    rw [count_roots]
    by_contra! lt
    have h := lt_rootMultiplicity_of_isRoot_iterate_derivative
      (t := t) (n := (Q-P).rootMultiplicity t) nz (by
        intro k hk
        have e := hk.trans_lt lt
        rw [IsRoot,iterate_derivative_sub,eval_sub,jq t k e,jets t k e,sub_self])
    exact lt_irrefl _ h
  have le : (s.card : WithBot ℕ) ≤ (Q-P).degree :=
    le_trans (by exact_mod_cast Multiset.card_le_card sub) (card_roots nz)
  exact (not_lt_of_ge le) ((degree_sub_le Q P).trans_lt (max_lt dq deg))

private lemma sortedNodes {s : Multiset ℝ} {m : ℕ} (h : s.card = m) :
    ∃ z : Fin m → ℝ, Monotone z ∧ Finset.univ.val.map z = s := by
  have e : (s.sort (· ≤ ·)).length = m := (Multiset.length_sort _).trans h
  rw [← e]
  refine ⟨(s.sort (· ≤ ·)).get,?_,?_⟩
  · intro i j ij
    rcases ij.eq_or_lt with rfl|lt
    · exact le_rfl
    exact List.pairwise_iff_get.mp (s.pairwise_sort (· ≤ ·)) i j lt
  rw [Finset.val_univ_fin,Multiset.map_coe,List.map_get_finRange,Multiset.sort_eq]

private lemma blockCount {m : ℕ} {z : Fin m → ℝ} (mono : Monotone z)
    {i j : Fin m} (ij : i ≤ j) (e : z i = z j) :
    j.val - i.val < (Finset.univ.val.map z).count (z i) := by
  rw [Multiset.count_map,← Finset.filter_val]
  have sub : Finset.Icc i j ⊆ Finset.univ.filter (fun k => z i = z k) := by
    intro k hk
    obtain ⟨ik,kj⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_antisymm (mono ik) ((mono kj).trans e.ge)⟩
  apply lt_of_lt_of_le _ (Finset.card_le_card sub)
  rw [Fin.card_Icc]
  omega

private lemma hTop (s : Multiset ℝ) :
    derivative^[s.card] (hermiteProduct s) = C (s.card.factorial : ℝ) := by
  let W := hermiteProduct s
  have deg : W.natDegree = s.card := natDegree_multiset_prod_X_sub_C_eq_card s
  have top : W.coeff s.card = 1 := by
    rw [← deg,coeff_natDegree]
    exact hMonic s
  change derivative^[s.card] W = _
  ext i
  rw [coeff_iterate_derivative]
  cases i with
  | zero => simp [top,Nat.descFactorial_self,nsmul_eq_mul]
  | succ i =>
    rw [coeff_eq_zero_of_natDegree_lt (show W.natDegree < i+1+s.card by omega)]
    simp

-- 253:16-28 Each occurrence contributes one factor, so a node of
-- multiplicity r contributes (x-t)^r, including at repeated endpoints.
theorem hermiteRemainderOn (ab : a < b) (s : Multiset ℝ) (hm : 0 < s.card)
    (mem : ∀ t ∈ s, t ∈ Icc a b) (F : ℕ → ℝ → ℝ)
    (c : ∀ i < s.card, ContinuousOn (F i) (Icc a b))
    (d : ∀ i < s.card, ∀ t ∈ Ioo a b, HasDerivAt (F i) (F (i+1) t) t)
    (P : ℝ[X]) (deg : P.degree < s.card)
    (jets : ∀ t, ∀ k < s.count t, (derivative^[k] P).eval t = F k t)
    (x : ℝ) (hx : x ∈ Icc a b) :
    ∃ y ∈ Ioo a b, F 0 x - P.eval x =
      F s.card y / s.card.factorial * (s.map fun t => x-t).prod := by
  let W := hermiteProduct s
  have val : W.eval x = (s.map fun t => x-t).prod := by
    simp [W,hermiteProduct,eval_multiset_prod,Multiset.map_map]
  rw [← val]
  by_cases r : x ∈ s
  · obtain ⟨y,l,k⟩ := exists_between ab
    have pos := Multiset.count_pos.mpr r
    have z : W.eval x = 0 := hZero pos
    exact ⟨y,⟨l,k⟩,by rw [z,mul_zero,sub_eq_zero]; exact (jets x 0 pos).symm⟩
  have nz : W.eval x ≠ 0 := by
    rw [val]
    apply Multiset.prod_ne_zero
    rintro h
    obtain ⟨t,ht,e⟩ := Multiset.mem_map.mp h
    exact r ((sub_eq_zero.mp e).symm ▸ ht)
  let K := (F 0 x-P.eval x)/W.eval x
  let A (j : ℕ) (t : ℝ) := F j t -
    (derivative^[j] P).eval t - K*(derivative^[j] W).eval t
  have C₀ (j : ℕ) (hj : j < s.card) : ContinuousOn (A j) (Icc a b) :=
    ((c j hj).sub (derivative^[j] P).continuous.continuousOn).sub
      (continuousOn_const.mul (derivative^[j] W).continuous.continuousOn)
  have D (j : ℕ) (hj : j < s.card) (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (A j) (A (j+1) t) t := by
    simpa only [A,Pi.sub_def,Function.iterate_succ_apply'] using
      ((d j hj t ht).sub ((derivative^[j] P).hasDerivAt t)).sub
        (((derivative^[j] W).hasDerivAt t).const_mul K)
  obtain ⟨z,mono,enum⟩ := sortedNodes (Multiset.card_cons x s)
  have loc (i) : z i ∈ Icc a b := by
    have h : z i ∈ x ::ₘ s := enum ▸ Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
    rcases Multiset.mem_cons.mp h with e|e
    · exact e.symm ▸ hx
    exact mem _ e
  have roots (i j) (ij : i ≤ j) (e : z i = z j) : A (j.val-i.val) (z i) = 0 := by
    have lt := blockCount mono ij e
    rw [enum,Multiset.count_cons] at lt
    by_cases eq : z i = x
    · rw [eq,Multiset.count_eq_zero.mpr r,if_pos rfl] at lt
      rw [eq,show j.val-i.val = 0 by omega]
      simp [A,K,div_mul_cancel₀ _ nz]
    rw [if_neg eq,add_zero] at lt
    simp only [A,jets _ _ lt,show (derivative^[j.val-i.val] W).eval (z i) = 0 from hZero lt,
      sub_self,mul_zero]
  have span : z 0 < z (Fin.last s.card) := by
    have between (t) (ht : t ∈ x ::ₘ s) : z 0 ≤ t ∧ t ≤ z (Fin.last s.card) := by
      rw [← enum] at ht
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ht
      exact ⟨mono (Fin.zero_le i),mono (Fin.le_last i)⟩
    obtain ⟨t,ht⟩ := Multiset.card_pos_iff_exists_mem.mp hm
    have u := between x (Multiset.mem_cons_self _ _)
    have v := between t (Multiset.mem_cons_of_mem ht)
    by_contra! bad
    have e : x = t := le_antisymm (u.2.trans (bad.trans v.1)) (v.2.trans (bad.trans u.1))
    exact r (e.symm ▸ ht)
  obtain ⟨y,_,Y,inside⟩ := rolleWithMultiplicityInterior A s.card C₀ D z mono loc roots
  have Z := iterate_derivative_eq_zero_of_degree_lt deg
  have eq : F s.card y = K*s.card.factorial := by
    simpa [A,Z,W,hTop,sub_eq_zero] using Y
  refine ⟨y,⟨(loc _).1.trans_lt (inside span).1,(inside span).2.trans_le (loc _).2⟩,?_⟩
  rw [eq,mul_div_cancel_right₀ _ (show (s.card.factorial:ℝ) ≠ 0 by positivity)]
  exact (div_mul_cancel₀ _ nz).symm

-- The smallest interval containing the nodes and the evaluation point.
-- When all points coincide it is a singleton and the error is zero.
theorem exercise_5_3_11_d (s : Multiset ℝ) (hm : 0 < s.card)
    (F : ℕ → ℝ → ℝ) (P : ℝ[X]) (deg : P.degree < s.card)
    (jets : ∀ t, ∀ k < s.count t, (derivative^[k] P).eval t = F k t) (x : ℝ) :
    let S := insert x s.toFinset
    let ne : S.Nonempty := ⟨x,Finset.mem_insert_self _ _⟩
    let l := S.min' ne
    let r := S.max' ne
    (∀ i < s.card, ContinuousOn (F i) (Icc l r)) →
    (∀ i < s.card, ∀ t ∈ Ioo l r, HasDerivAt (F i) (F (i+1) t) t) →
    ∃ y ∈ Icc l r, (l < r → y ∈ Ioo l r) ∧ F 0 x - P.eval x =
      F s.card y / s.card.factorial * (s.map fun t => x-t).prod := by
  intro S ne l r c d
  have loc (t) (ht : t ∈ S) : t ∈ Icc l r :=
    ⟨Finset.min'_le _ _ ht,Finset.le_max' _ _ ht⟩
  have mem (t) (ht : t ∈ s) : t ∈ Icc l r :=
    loc t (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ht))
  have hx := loc x (Finset.mem_insert_self _ _)
  rcases (hx.1.trans hx.2).eq_or_lt with e|lt
  · obtain ⟨t,ht⟩ := Multiset.card_pos_iff_exists_mem.mp hm
    have h := mem t ht
    have tx : t = x := le_antisymm (h.2.trans (e.ge.trans hx.1)) (hx.2.trans (e.ge.trans h.1))
    subst t
    have z : P.eval x = F 0 x := jets x 0 (Multiset.count_pos.mpr ht)
    have zero : (s.map fun t => x-t).prod = 0 :=
      Multiset.prod_eq_zero_iff.mpr (Multiset.mem_map.mpr ⟨x,ht,sub_self _⟩)
    exact ⟨x,hx,fun v => (v.ne e).elim,by rw [z,sub_self,zero,mul_zero]⟩
  obtain ⟨y,hy,err⟩ := hermiteRemainderOn lt s hm mem F c d P deg jets x hx
  exact ⟨y,Ioo_subset_Icc_self hy,fun _ => hy,err⟩

abbrev HermiteRemainder := @exercise_5_3_11_d

-- The printed degree n-1 is an upper bound. For zero data uniqueness
-- forces the zero polynomial, which cannot have degree exactly n-1.
theorem hermiteZeroData (s : Multiset ℝ) (P : ℝ[X]) (deg : P.degree < s.card)
    (jets : ∀ t, ∀ k < s.count t, (derivative^[k] P).eval t = 0) :
    P = 0 := by
  apply (hermiteInterpolation s (fun _ _ => 0)).unique ⟨deg,jets⟩
  exact ⟨by simp,fun _ _ _ => by simp⟩

-- Recover the ordinary Taylor sum and the single power in its error.
theorem hermiteSingleNode {m : ℕ} (hm : 0 < m) (u : ℝ) (F : ℕ → ℝ → ℝ)
    (P : ℝ[X]) (deg : P.degree < m)
    (jets : ∀ t, ∀ k < (Multiset.replicate m u).count t,
      (derivative^[k] P).eval t = F k t) (x : ℝ) :
    P.eval x = ∑ k ∈ Finset.range m, F k u / k.factorial * (x-u)^k ∧
    ((Multiset.replicate m u).map fun t => x-t).prod = (x-u)^m := by
  refine ⟨?_,by simp⟩
  have lt : (taylor u P).natDegree < m := by
    rw [natDegree_taylor]
    by_cases z : P = 0
    · simpa [z] using hm
    rw [degree_eq_natDegree z] at deg
    exact_mod_cast deg
  rw [← taylor_eval_sub u P x,eval_eq_sum_range' lt]
  apply Finset.sum_congr rfl
  intro k hk
  have jet := jets u k (by rw [Multiset.count_replicate_self]; exact Finset.mem_range.mp hk)
  rw [← factorial_smul_hasseDeriv,LinearMap.smul_apply,eval_smul,nsmul_eq_mul] at jet
  rw [taylor_coeff,← jet,mul_div_cancel_left₀ _ (show (k.factorial:ℝ) ≠ 0 by positivity)]

-- For simple nodes the interpolant and product are Lagrange's.
theorem hermiteSimpleNodes {m : ℕ} {u : Fin m → ℝ} (inj : Function.Injective u)
    (F : ℕ → ℝ → ℝ) (P : ℝ[X]) (deg : P.degree < m)
    (jets : ∀ t, ∀ k < (Finset.univ.val.map u).count t,
      (derivative^[k] P).eval t = F k t) (x : ℝ) :
    P = Lagrange.interpolate Finset.univ u (F 0 ∘ u) ∧
    ((Finset.univ.val.map u).map fun t => x-t).prod = ∏ i, (x-u i) := by
  refine ⟨?_,by rw [Finset.prod_eq_multiset_prod,Multiset.map_map]; rfl⟩
  apply Lagrange.eq_interpolate_of_eval_eq _ inj.injOn (by simpa using deg)
  intro i _
  exact jets (u i) 0 (Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩))

end
end Zorich.MathematicalAnalysis1.Chapter06
