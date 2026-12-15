import Mathlib.Data.Set.Disjoint
import Tao.Analysis1.Chapter03.Functions

/-! §3.5. Construction without an order or a prior recursion theorem.
The graph is the intersection of all relations containing the seed and
closed under the specified step. Its inversion law gives single-valuedness. -/

namespace Tao.Analysis1.Chapter03

variable {X : Type*}

def exercise_3_5_12_cut (N : ℕ) (p : Set ℕ × Set ℕ) : Prop :=
  p.1 ∩ p.2 = ∅ ∧ p.1 ∪ p.2 = Set.univ ∧ 0 ∈ p.1 ∧ N.succ ∈ p.2 ∧
  (∀ n ∈ p.2, n.succ ∈ p.2) ∧ (∀ n ∈ p.1, n ≠ N → n.succ ∈ p.1)

abbrev PeanoCutConditions := exercise_3_5_12_cut

private theorem inLeft {N : ℕ} {p : Set ℕ × Set ℕ} (h : exercise_3_5_12_cut N p) (n : ℕ) :
    n ∈ p.1 ↔ n ∉ p.2 := by
  have u : n ∈ p.1 ∪ p.2 := by rw [h.2.1]; trivial
  exact ⟨fun a b => Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr h.1) a b,
    Or.resolve_right u⟩

private theorem cutStep {N : ℕ} {p : Set ℕ × Set ℕ} (h : exercise_3_5_12_cut N p) (n : ℕ) :
    n.succ ∈ p.1 ↔ n ∈ p.1 ∧ n ≠ N := by
  refine ⟨fun k => ⟨(inLeft h n).mpr fun hn =>
    (inLeft h _).mp k (h.2.2.2.2.1 n hn), ?_⟩, fun k => h.2.2.2.2.2 n k.1 k.2⟩
  rintro rfl
  exact (inLeft h _).mp k h.2.2.2.1

theorem exercise_3_5_12_partition (N : ℕ) : ∃! p, exercise_3_5_12_cut N p := by
  have existsCut : ∀ m, ∃ p, exercise_3_5_12_cut m p := by
    apply Chapter02.axiom_2_5
    · refine ⟨({0},{0}ᶜ), by simp, by simp, rfl, Chapter02.axiom_2_3 0,
        fun n _ => Chapter02.axiom_2_3 n, fun _ h k => (k h).elim⟩
    · rintro m ⟨p,h⟩
      let A : Set ℕ := insert 0 (Nat.succ '' p.1)
      have step (n : ℕ) : n.succ ∈ A ↔ n ∈ p.1 := by
        constructor
        · rintro (e | ⟨k,hk,e⟩)
          · exact (Chapter02.axiom_2_3 n e).elim
          · exact Chapter02.axiom_2_4 e ▸ hk
        · exact fun k => .inr ⟨n,k,rfl⟩
      refine ⟨(A,Aᶜ), by simp, by simp, Or.inl rfl,
        fun k => (inLeft h _).mp ((step _).mp k) h.2.2.2.1, ?_, ?_⟩
      · intro n hn
        apply Chapter02.axiom_2_5 (fun i => i ∉ A → i.succ ∉ A) _ _ n hn
        · exact fun k => (k (Or.inl rfl)).elim
        · intro i _ k w
          exact k ((step i).mpr (((cutStep h i).mp ((step _).mp w)).1))
      · intro n hn ne
        apply (step n).mpr
        rcases hn with e | ⟨k,hk,e⟩
        · rw [e]; exact h.2.2.1
        · subst n
          exact (cutStep h k).mpr ⟨hk, fun eq => ne (congrArg Nat.succ eq)⟩
  obtain ⟨p,h⟩ := existsCut N
  refine ⟨p,h,fun q k => ?_⟩
  have left : q.1 = p.1 := by
    apply Set.ext
    apply Chapter02.axiom_2_5
    · exact iff_of_true k.2.2.1 h.2.2.1
    · intro n ih; rw [cutStep k, cutStep h, ih]
  refine Prod.ext left (Set.ext fun n => ?_)
  have a := inLeft k n
  have b := inLeft h n
  rw [left] at a
  exact not_iff_not.mp (a.symm.trans b)

abbrev UniqueOrderFreeCut := exercise_3_5_12_partition

def exercise_3_5_12_graph (c : X) (F : ℕ × X → X) (n : ℕ) (x : X) : Prop :=
  ∀ P : ℕ → X → Prop, P 0 c → (∀ i y, P i y → P i.succ (F (i,y))) → P n x

abbrev LeastClosedGraph := @exercise_3_5_12_graph

theorem exercise_3_5_12_challenge (c : X) (F : ℕ × X → X) :
    ∃! a : ℕ → X, a 0 = c ∧ ∀ n, a n.succ = F (n,a n) := by
  let R := exercise_3_5_12_graph c F
  have root : R 0 c := fun _ p _ => p
  have step : ∀ n x, R n x → R n.succ (F (n,x)) :=
    fun n x h P z s => s n x (h P z s)
  have invert (n : ℕ) (x : X) (hx : R n x) :
      (n = 0 ∧ x = c) ∨ ∃ (i : ℕ) (y : X), n = i.succ ∧ R i y ∧ x = F (i,y) := by
    let Q := fun m v => (m = (0 : ℕ) ∧ v = c) ∨
      ∃ (i : ℕ) (y : X), m = i.succ ∧ R i y ∧ v = F (i,y)
    refine hx Q (.inl ⟨rfl,rfl⟩) ?_
    intro i y h
    refine .inr ⟨i,y,rfl,?_,rfl⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨j,z,rfl,hz,rfl⟩
    · exact root
    · exact step j z hz
  have unique : ∀ n, ∃! x, R n x := by
    apply Chapter02.axiom_2_5
    · refine ⟨c,root,fun x hx => ?_⟩
      rcases invert _ _ hx with k | ⟨i,_,e,_⟩
      · exact k.2
      · exact (Chapter02.axiom_2_3 i e.symm).elim
    · rintro n ⟨x,hx,k⟩
      refine ⟨_, step n x hx, fun v hv => ?_⟩
      rcases invert _ _ hv with h | ⟨i,y,e,hy,rfl⟩
      · exact (Chapter02.axiom_2_3 n h.1).elim
      · obtain rfl := Chapter02.axiom_2_4 e
        rw [k y hy]
  let a := definition_3_3_1_map (P := R) unique
  have ha (n) : R n (a n) := (definition_3_3_1_spec (P := R) unique n _).mp rfl
  have z : a 0 = c := (unique 0).unique (ha 0) root
  have s (i : ℕ) : a i.succ = F (i,a i) := (unique _).unique (ha _) (step _ _ (ha _))
  refine ⟨a,⟨z,s⟩,fun b hb => funext ?_⟩
  apply Chapter02.axiom_2_5
  · exact hb.1.trans z.symm
  · intro n ih; rw [hb.2, s, ih]

abbrev PeanoOnlyRecursion := @exercise_3_5_12_challenge

theorem exercise_3_5_12_cut_trace (c : X) (F : ℕ × X → X) (N : ℕ)
    (p : Set ℕ × Set ℕ) (h : exercise_3_5_12_cut N p) :
    ∃! a : p.1 → X, a ⟨0,h.2.2.1⟩ = c ∧
      ∀ n (hn : n ∈ p.1) (ne : n ≠ N),
        a ⟨n.succ,h.2.2.2.2.2 n hn ne⟩ = F (n,a ⟨n,hn⟩) := by
  obtain ⟨a,⟨z,s⟩,_⟩ := exercise_3_5_12_challenge c F
  refine ⟨fun n => a n.val, ⟨z,fun n _ _ => s n⟩, fun b hb => ?_⟩
  have k : ∀ n (hn : n ∈ p.1), b ⟨n,hn⟩ = a n := by
    apply Chapter02.axiom_2_5
    · exact fun _ => hb.1.trans z.symm
    · intro n ih hn
      obtain ⟨m,ne⟩ := (cutStep h n).mp hn
      exact (hb.2 n m ne).trans ((congrArg (fun y => F (n,y)) (ih m)).trans (s n).symm)
  exact funext fun n => k n.val n.property

abbrev UniqueTraceOnPeanoCut := @exercise_3_5_12_cut_trace

theorem exercise_3_5_12_finite (c : X) (F : ℕ × X → X) (N : ℕ) :
    ∃! a : {n : ℕ // n ≤ N} → X, a ⟨0,Nat.zero_le _⟩ = c ∧
      ∀ n (hn : n < N), a ⟨n.succ,hn⟩ = F (n,a ⟨n,hn.le⟩) := by
  induction N with
  | zero =>
    refine ⟨fun _ => c, ⟨rfl,fun n h => by omega⟩, fun b hb => ?_⟩
    funext n
    rw [show n = ⟨0,Nat.zero_le 0⟩ from Subtype.ext (by simp <;> omega)]
    exact hb.1
  | succ N ih =>
    obtain ⟨a,ha,unique⟩ := ih
    let u : {n : ℕ // n ≤ N.succ} → X := fun n =>
      if h : n.val ≤ N then a ⟨n.val,h⟩ else F (N,a ⟨N,le_rfl⟩)
    refine ⟨u,⟨by simp [u,ha.1], ?_⟩, ?_⟩
    · intro n hn
      by_cases k : n < N
      · simpa [u, k, k.le, show n.succ ≤ N from k] using ha.2 n k
      · obtain rfl : n = N := by omega
        simp [u]
    · intro b hb
      let v : {n : ℕ // n ≤ N} → X := fun n => b ⟨n.val,by omega⟩
      have e : v = a := unique v ⟨hb.1,fun n hn => hb.2 n (by omega)⟩
      funext n
      by_cases k : n.val ≤ N
      · simpa [u,k,v] using congrFun e ⟨n.val,k⟩
      · have en : n = ⟨N.succ,le_rfl⟩ := Subtype.ext (by simp <;> omega)
        rw [en]
        have w := congrFun e ⟨N,le_rfl⟩
        simpa [u,v] using (hb.2 N (by omega)).trans (congrArg (fun y => F (N,y)) w)

abbrev FiniteTraceByExtension := @exercise_3_5_12_finite

theorem exercise_3_5_12 (c : ℕ) (F : ℕ × ℕ → ℕ) :
    ∃! a : ℕ → ℕ, a 0 = c ∧ ∀ n, a n.succ = F (n,a n) := by
  let u := fun N => Classical.choose (exercise_3_5_12_finite c F N).exists
  have h := fun N => Classical.choose_spec (exercise_3_5_12_finite c F N).exists
  let a := fun n => u n ⟨n,le_rfl⟩
  have z : a 0 = c := (h 0).1
  have s (n : ℕ) : a n.succ = F (n,a n) := by
    let v : {i : ℕ // i ≤ n} → ℕ := fun i => u n.succ ⟨i.val,by omega⟩
    have e : v = u n := (exercise_3_5_12_finite c F n).unique
      ⟨(h n.succ).1,fun i hi => (h n.succ).2 i (by omega)⟩ (h n)
    exact ((h n.succ).2 n (by omega)).trans (congrArg (fun y => F (n,y)) (congrFun e ⟨n,le_rfl⟩))
  refine ⟨a,⟨z,s⟩, fun b hb => funext fun n => ?_⟩
  induction n with
  | zero => exact hb.1.trans z.symm
  | succ n ih => rw [hb.2,s,ih]

abbrev AssembleConsistentTraces := exercise_3_5_12

theorem exercise_3_5_13 (z : X) (s : X → X) (h : Chapter02.p038_l04 z s) :
    ∃ f : ℕ → X, Function.Bijective f ∧ f 0 = z ∧
      ∀ n y, f n = y ↔ f n.succ = s y := by
  obtain ⟨f,⟨hz,hs⟩,_⟩ := exercise_3_5_12_challenge z (fun p => s p.2)
  have step (n : ℕ) : f n.succ = s (f n) := hs n
  have onto : Function.Surjective f := by
    apply h.2.2 (fun x => ∃ n, f n = x) ⟨0,hz⟩
    rintro _ ⟨n,rfl⟩; exact ⟨n.succ,step n⟩
  have inj : ∀ n m, f n = f m → n = m := by
    intro n
    induction n with
    | zero =>
      rintro (_|m) e
      · rfl
      · exact (h.1 _ ((step m).symm.trans (e.symm.trans hz))).elim
    | succ n ih =>
      rintro (_|m) e
      · exact (h.1 _ ((step n).symm.trans (e.trans hz))).elim
      · rw [step,step] at e
        exact congrArg Nat.succ (ih m (h.2.1 e))
  exact ⟨f,⟨fun n m => inj n m,onto⟩,hz,
    fun n y => by rw [step]; exact h.2.1.eq_iff.symm⟩

abbrev ConstructAlternativeNumerals := @exercise_3_5_13

end Tao.Analysis1.Chapter03
