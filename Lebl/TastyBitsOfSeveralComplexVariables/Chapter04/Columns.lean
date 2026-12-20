import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Dolbeault

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Complex Filter Set Function
open scoped Topology ComplexConjugate ContDiff
variable {n p q : ℕ} {U V : Set (Space n)}

def p138_l15 (U : Set (Space n)) (k : ℕ) :=
  (p : Fin (k+1)) → Biform U p.val (k-p.val)
abbrev TotalForm := @p138_l15

lemma conjugate_bar {x : Space n} {f : Space n → ℂ} (d : DifferentiableAt ℝ f x)
    (i : Fin n) : conj (B i (fun z => conj (f z)) x) = DzAt i f x := by
  have e : fderiv ℝ (fun z => conj (f z)) x =
      conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x) :=
    (conjCLE.toContinuousLinearMap.hasFDerivAt.comp x d.hasFDerivAt).fderiv
  simp [B,p132_l37,barred,e,DzAt,p132_l28,map_ofNat]
  <;> ring

def flipColumn (a : Block n → Column n) (S : Block n) : Column n :=
  fun T z => conj (a T S z)

lemma flipped_d (a : Block n → Column n) (o : IsOpen U)
    (d : ∀ T S, ContDiffOn ℝ ∞ (a T S) U) (T S) {x} (hx : x ∈ U) :
    UnbarredExterior a T S x = (-1:ℂ)^S.card * conj (db (flipColumn a S) T x) := by
  unfold UnbarredExterior p138_l18 db p138_l30
  rw [map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,show conj (signAt T i) = signAt T i by simp [signAt]]
  rw [← conjugate_bar (((d (T.erase i) S).contDiffAt (o.mem_nhds hx)).differentiableAt
    (by simp))]
  rfl

theorem p138_l40_unbarred (o : IsOpen U) {a : Block n → Column n}
    (t : ∀ T, degree U q (a T)) (s : ∀ T, T.card ≠ p → ∀ S, EqOn (a T S) 0 U) :
    (∀ T, degree U q (UnbarredExterior a T)) ∧
      ∀ T, T.card ≠ p+1 → ∀ S, EqOn (UnbarredExterior a T S) 0 U := by
  have h (S) : degree U p (flipColumn a S) :=
    ⟨fun T => conjCLE.contDiff.comp_contDiffOn ((t T).1 S),
      fun T b x hx => by simp [flipColumn,s T b S hx]⟩
  have e (T S) := fun x (hx : x ∈ U) => flipped_d a o (fun T => (t T).1) T S hx
  constructor
  · refine fun T => ⟨fun S => ?_,fun S b x hx => ?_⟩
    · exact (contDiffOn_const.mul (conjCLE.contDiff.comp_contDiffOn
        ((p138_l40 o (h S)).1 T))).congr (fun x hx => e T S x hx)
    rw [e T S x hx]
    have z : db (flipColumn a S) T x = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [bar_zero_on o (show EqOn (flipColumn a S (T.erase i)) 0 U from
        fun y hy => by simp [flipColumn,(t _).2 S b hy]) i hx,mul_zero]
    simp [z]
  intro T b S x hx
  rw [e T S x hx,(p138_l40 o (h S)).2 T b hx]
  simp
abbrev UnbarredRaisesDegree := @p138_l40_unbarred

theorem exercise_4_4_2_unbarred (o : IsOpen U) {a : Block n → Column n}
    (t : ∀ T, degree U q (a T)) (s : ∀ T, T.card ≠ p → ∀ S, EqOn (a T S) 0 U)
    (T S) {x} (hx : x ∈ U) :
    UnbarredExterior (UnbarredExterior a) T S x = 0 := by
  have d (T) : ContDiffOn ℝ ∞ (flipColumn a S T) U :=
    conjCLE.contDiff.comp_contDiffOn ((t T).1 S)
  have h : degree U p (flipColumn a S) :=
    ⟨d,fun T b y hy => by simp [flipColumn,s T b S hy]⟩
  have e (R) : flipColumn (UnbarredExterior a) S R =ᶠ[𝓝 x]
      (((-1:ℂ)^S.card • db (flipColumn a S)) R) := by
    filter_upwards [o.mem_nhds hx] with y hy
    simp [flipColumn,flipped_d a o (fun T => (t T).1) R S hy]
  rw [flipped_d _ o (fun R => ((p138_l40_unbarred o t s).1 R).1) T S hx,
    db_local e,db_smul o _ (p138_l40 o h) T hx,exercise_4_4_2 o d T hx]
  simp
abbrev UnbarredSquaredZero := @exercise_4_4_2_unbarred

lemma degree_local {a : Column n} (h : ∀ x ∈ U, ∃ V ∈ 𝓝 x, degree V q a) :
    degree U q a := by
  constructor
  · intro S x hx
    obtain ⟨V,b,r⟩ := h x hx
    exact ((r.1 S).contDiffAt b).contDiffWithinAt
  intro S e x hx
  obtain ⟨V,b,r⟩ := h x hx
  exact r.2 S e (mem_of_mem_nhds b)

lemma vanish_at_slot (o : IsOpen U) (i : Slot n p) :
    Subsingleton (Dolbeault o p q) ↔ Subsingleton (Dolbeault o 0 q) := by
  refine ⟨fun h => ⟨fun a b => funext fun j => ?_⟩, fun h => (exercise_4_4_6 o).mp h p⟩
  exact congrFun (h.elim (fun _ => a j) (fun _ => b j)) i

theorem exercise_4_4_7 (o : IsOpen U) :
    Subsingleton (Dolbeault o p q) ↔
      ∀ x ∈ U, Subsingleton (Dolbeault (o.connectedComponentIn (x := x)) p q) := by
  classical
  cases isEmpty_or_nonempty (Slot n p) with
  | inl h =>
    have t {V : Set (Space n)} (o : IsOpen V) : Subsingleton (Dolbeault o p q) :=
      ⟨fun _ _ => funext fun i => isEmptyElim i⟩
    exact ⟨fun _ _ _ => t _,fun _ => t _⟩
  | inr h =>
    obtain ⟨i⟩ := h
    simp_rw [vanish_at_slot _ i,p139_l07]
    constructor
    · intro solve x hx a d
      let C := connectedComponentIn U x
      let b : Column n := fun S => C.indicator (a S)
      have c : IsOpen C := o.connectedComponentIn
      have outside (y) (hy : y ∈ U) (ny : y ∉ C) :
          ∃ V ∈ 𝓝 y, ∀ S, EqOn (b S) 0 V := by
        refine ⟨connectedComponentIn U y,o.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy),
          fun S z hz => indicator_of_notMem (s := C) ?_ _⟩
        intro q
        apply ny
        rw [show C = connectedComponentIn U y from
          (connectedComponentIn_eq q).trans (connectedComponentIn_eq hz).symm]
        exact mem_connectedComponentIn hy
      have eq (S) : EqOn (b S) (a S) C := fun _ hz => indicator_of_mem hz _
      have cl : Cycle U q b := by
        constructor
        · apply degree_local
          intro y hy
          by_cases t : y ∈ C
          · exact ⟨C,c.mem_nhds t,fun S => (d.1.1 S).congr (eq S),
              fun S z => (eq S).trans (d.1.2 S z)⟩
          obtain ⟨V,w,l⟩ := outside y hy t
          exact ⟨V,w,fun S => contDiffOn_const.congr (l S),fun S _ => l S⟩
        intro S y hy
        by_cases t : y ∈ C
        · exact (db_local (fun T => (eq T).eventuallyEq_of_mem (c.mem_nhds t)) S).trans
            (d.2 S t)
        obtain ⟨V,w,l⟩ := outside y hy t
        exact (db_local (d := 0) (fun T => (l T).eventuallyEq_of_mem w) S).trans (db_zero S)
      obtain ⟨u,v,m⟩ := solve b cl
      have sub := connectedComponentIn_subset U x
      exact ⟨u,graded_restrict v sub,fun S => ((m S).mono sub).trans (eq S)⟩
    intro solve a d
    let J := {C : Set (Space n) // ∃ x ∈ U, C = connectedComponentIn U x}
    have localSol (C : J) : Boundary C.val q a := by
      obtain ⟨x,hx,e⟩ := C.property
      rw [e]
      exact solve x hx a (cycle_restrict d (connectedComponentIn_subset U x))
    choose u v e using localSol
    choose b m using fun S => glue (fun C : J => C.val) (fun C => u C S) (by
      intro C D z hz
      obtain ⟨x,hx,h⟩ := C.property
      obtain ⟨y,hy,k⟩ := D.property
      have a := connectedComponentIn_eq (show z ∈ connectedComponentIn U x from h ▸ hz.1)
      have t := connectedComponentIn_eq (show z ∈ connectedComponentIn U y from k ▸ hz.2)
      rw [show C = D from Subtype.ext (h.trans (a.trans (t.symm.trans k.symm)))])
    refine ⟨b,degree_local (fun x hx => ?_),fun S x hx => ?_⟩
    · let C : J := ⟨_,x,hx,rfl⟩
      exact ⟨C.val,o.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx),
        fun S => ((v C).1 S).congr (m S C),fun S t => (m S C).trans ((v C).2 S t)⟩
    let C : J := ⟨_,x,hx,rfl⟩
    have w : x ∈ C.val := mem_connectedComponentIn hx
    exact (db_local (fun T => (m T C).eventuallyEq_of_mem (o.connectedComponentIn.mem_nhds w))
      S).trans (e C S w)
abbrev ComponentwiseVanishing := @exercise_4_4_7

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
