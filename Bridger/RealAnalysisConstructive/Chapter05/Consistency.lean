import Bridger.RealAnalysisConstructive.Chapter05.Partitions

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Finset Chapter02 Chapter04

variable {a b c d l u v w : ℝ} {f : ℝ → ℝ} {n m : ℕ} {p L U : ℕ → ℝ}

-- The indices are the number of remaining cells, endpoints and accumulated bounds.
inductive Strip (f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ → Prop
  | nil (a : ℝ) : Strip f 0 a a 0 0
  | cons {n : ℕ} {a b c l u L U : ℝ} (ac : a ≤ c) (bound : BetweenBounds f a c L U)
      (tail : Strip f n c b l u) :
      Strip f (n+1) a b (L*(c-a)+l) (U*(c-a)+u)

def definition_5_1_9 (f : ℝ → ℝ) (a b : ℝ) : Set Panel :=
  {I | ∃ n, Strip f n a b I.1 I.2}
abbrev IntegralFamily := definition_5_1_9

lemma stripOf (P : Partition a b n p) (B : Bounds f p L U n) :
    Strip f n a b (weighted p L n) (weighted p U n) := by
  induction n generalizing a p L U with
  | zero =>
    have eq := P.1.symm.trans P.2.1
    rw [← eq]; simpa [weighted] using Strip.nil (f := f) a
  | succ n ih =>
    have t := ih (p := fun i => p (i+1)) (L := fun i => L (i+1)) (U := fun i => U (i+1))
      (a := p 1) ⟨rfl,P.2.1,fun i k => P.2.2 (i+1) (by omega)⟩
      (fun i k => B (i+1) (by omega))
    unfold weighted
    rw [sum_range_succ',sum_range_succ',add_comm (∑ i ∈ range n, L (i+1)*stepSize p (i+1)),
      add_comm (∑ i ∈ range n, U (i+1)*stepSize p (i+1))]
    rw [← P.1]
    exact .cons (P.2.2 0 (by omega)) (B 0 (by omega)) t

lemma indexedStrip (T : Strip f n a b l u) :
    ∃ p L U, Partition a b n p ∧ Bounds f p L U n ∧
      weighted p L n = l ∧ weighted p U n = u := by
  induction T with
  | nil a => exact ⟨fun _ => a,0,0,⟨rfl,rfl,by simp⟩,by simp [Bounds],by simp [weighted],
      by simp [weighted]⟩
  | @cons n a b c l u A B ac h t ih =>
    obtain ⟨p,L,U,P,F,rfl,rfl⟩ := ih
    let push (x : ℝ) (s : ℕ → ℝ) : ℕ → ℝ := fun i => Nat.casesOn i x s
    refine ⟨push a p,push A L,push B U,⟨rfl,P.2.1,?_⟩,?_,?_,?_⟩
    · rintro (_|i) k
      · change a ≤ p 0; rwa [P.1]
      · exact P.2.2 i (by omega)
    · rintro (_|i) k
      · change BetweenBounds f a (p 0) A B; rwa [P.1]
      · exact F i (by omega)
    · rw [weighted,sum_range_succ',add_comm]
      change A*(p 0-a)+weighted p L n = _
      rw [P.1]
    · rw [weighted,sum_range_succ',add_comm]
      change B*(p 0-a)+weighted p U n = _
      rw [P.1]

theorem p184_l28 {I : Panel} : I ∈ IntegralFamily f a b ↔
    ∃ n p L U, Partition a b n p ∧ Bounds f p L U n ∧
      weighted p L n = I.1 ∧ weighted p U n = I.2 := by
  constructor
  · rintro ⟨n,h⟩; exact ⟨n,indexedStrip h⟩
  · rintro ⟨n,p,L,U,P,B,r,s⟩
    exact ⟨n,by rw [← r,← s]; exact stripOf P B⟩
abbrev IndexedIntegralPanels := @p184_l28

theorem p184_l05 {J : ℝ → ℝ → ℝ} (r : RectangleLaw J f (Icc a b))
    (s : CutLaw J (Icc a b)) : Common (IntegralFamily f a b) (J a b) := by
  intro I i
  obtain ⟨_,_,_,_,P,B,l,u⟩ := p184_l28.mp i
  rw [← l,← u]; exact p183_l26 P B r s
abbrev EveryRuleInAllPanels := @p184_l05

lemma Strip.ordered (T : Strip f n a b l u) : a ≤ b := by
  induction T with
  | nil => exact le_rfl
  | cons h _ _ ih => exact h.trans ih

lemma Strip.point (T : Strip f n a b l u) (e : a = b) : l = 0 ∧ u = 0 := by
  induction T with
  | nil => exact ⟨rfl,rfl⟩
  | @cons n a b c l u L U ac _ t ih =>
    have r : c = b := le_antisymm t.ordered (e ▸ ac : b ≤ c)
    simp [e,r,(ih r).1,(ih r).2]

theorem p185_l03 (T : Strip f 1 a b l u) (R : Strip f 1 a b v w) : l ≤ w := by
  cases T with
  | cons h t z =>
    cases z
    cases R with
    | cons _ r z =>
      cases z
      exact add_le_add (mul_le_mul_of_nonneg_right
        ((t a ⟨le_rfl,h⟩).1.trans (r a ⟨le_rfl,h⟩).2) (sub_nonneg.mpr h)) le_rfl
abbrev OneCellComparison := @p185_l03

theorem p185_l11 {A B C D : ℝ} (r : a ≤ c) (s : a ≤ d)
    (h : BetweenBounds f a c A B) (k : BetweenBounds f a d C D)
    (x : ℝ) (i : a ≤ x) : A*(x-a) ≤ D*(x-a) :=
  mul_le_mul_of_nonneg_right ((h a ⟨le_rfl,r⟩).1.trans (k a ⟨le_rfl,s⟩).2) (sub_nonneg.mpr i)
abbrev CommonFirstPiece := @p185_l11

theorem p184_l64 (T : Strip f m a b l u) (R : Strip f n a b v w) : l ≤ w := by
  suffices aux : ∀ k : ℕ, ∀ {m n : ℕ} {a l u v w : ℝ}, m+n ≤ k →
      Strip f m a b l u → Strip f n a b v w → l ≤ w from aux _ le_rfl T R
  intro k
  induction k with
  | zero =>
    intro i j a l u v w z t r
    have i0 : i = 0 := by omega
    subst i; cases t
    exact (r.point rfl).2.ge
  | succ k ih =>
    intro i j a l u v w z t r
    cases t with
    | nil => exact (r.point rfl).2.ge
    | @cons i a b c l u A B ac h t =>
      cases r with
      | nil => simp [((t.point (le_antisymm t.ordered ac)).1),le_antisymm t.ordered ac]
      | @cons j _ _ d v w C D ad g r =>
        rcases le_total c d with cd|dc
        · have tail := ih (by omega : i+(j+1) ≤ k) t
            (.cons cd (L := C) (U := D) (fun x s => g x ⟨ac.trans s.1,s.2⟩) r)
          linarith [p185_l11 ac ad h g c ac]
        · have tail := ih (by omega : i+1+j ≤ k)
            (.cons dc (L := A) (U := B) (fun x s => h x ⟨ad.trans s.1,s.2⟩) t) r
          linarith [p185_l11 ac ad h g d ad]
abbrev CompareByDegree := @p184_l64

theorem p184_l69_counterexample :
    UC (fun x => x) (Icc 0 1) ∧
    ∃ p q : ℕ → ℝ, Partition 0 1 3 p ∧ Partition 0 1 3 q ∧
      Bounds (fun x => x) p p (fun i => p (i+1)) 3 ∧
      Bounds (fun x => x) q q (fun i => q (i+1)) 3 ∧
      weighted p (fun i => q (i+1)) 3 < weighted p p 3 := by
  let p : ℕ → ℝ := fun i => if i = 0 then 0 else if i = 1 then 1/2 else 1
  let q : ℕ → ℝ := fun i => if i < 3 then 0 else 1
  refine ⟨example_4_1_10_id _,p,q,⟨rfl,rfl,?_⟩,⟨rfl,rfl,?_⟩,
    fun _ _ _ j => j,fun _ _ _ j => j,?_⟩
  · intro i h; interval_cases i <;> norm_num [p]
  · intro i h; interval_cases i <;> norm_num [q]
  · norm_num [weighted,stepSize,p,q,sum_range_succ]
abbrev WrongPartitionWidths := @p184_l69_counterexample

theorem p184_l55 (f : ℝ → ℝ) (a b : ℝ) : Coherent (IntegralFamily f a b) := by
  rintro _ ⟨_,h⟩ _ ⟨_,k⟩; exact p184_l64 h k
abbrev DarbouxConsistency := @p184_l55

theorem p185_l20_counterexample : (1:ℕ)-1 = 0 ∧ ¬ 0 < (1:ℕ)-1 ∧
    (∃ p : ℕ → ℝ, Partition 0 1 1 p ∧ ∃ q : ℕ → ℝ, Partition 0 1 2 q ∧ p 1 ≤ q 1) :=
  ⟨rfl,by decide,fun i => if i = 0 then 0 else 1,⟨rfl,rfl,by intro i h; interval_cases i; norm_num⟩,
    fun i => if i = 0 then 0 else 1,⟨rfl,rfl,by intro i h; interval_cases i <;> norm_num⟩,le_rfl⟩
abbrev ExhaustedFirstPartition := @p185_l20_counterexample

theorem p185_l47_counterexample : (Finset.Icc 2 (2:ℕ)).card ≠ 2 := by decide
abbrev TailCountFailure := @p185_l47_counterexample

theorem p185_l47_corrected (n : ℕ) : (Finset.Icc 2 n).card = n-1 := by
  rw [Nat.card_Icc]; omega
abbrev TailCount := @p185_l47_corrected

theorem p186_l36 (o : a ≤ b) (h : BetweenBounds f a b l u) :
    (l*(b-a),u*(b-a)) ∈ IntegralFamily f a b := by
  refine ⟨1,?_⟩
  simpa using Strip.cons o h (Strip.nil b)
abbrev SingleRectangle := @p186_l36

theorem p186_l68 (T : Strip f n a c l u) (R : Strip f m c b v w) :
    Strip f (n+m) a b (l+v) (u+w) := by
  induction T with
  | nil => simpa using R
  | cons h k t ih =>
    simpa only [Nat.succ_add,Nat.zero_add,add_assoc] using Strip.cons h k (ih R)
abbrev AppendCells := @p186_l68

theorem p186_l94 {I K : Panel} (i : I ∈ IntegralFamily f a c) (k : K ∈ IntegralFamily f c b) :
    (I.1+K.1,I.2+K.2) ∈ IntegralFamily f a b := by
  obtain ⟨n,t⟩ := i
  obtain ⟨m,r⟩ := k
  exact ⟨n+m,p186_l68 t r⟩
abbrev AddPanels := @p186_l94

end
end Bridger.RealAnalysisConstructive.Chapter05
