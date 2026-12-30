import Laures.ABasicCourseInTopology.Chapter09.Exactness

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter07 Chapter08 Set Topology
open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  {p : C(X,Y)} {x : X} {a b : ↥(GenLoop (Fin (n+1)) Y (p x))}

-- Concatenate in a transverse direction, not the coordinate used for lifting.
private def tracks (lift : MarkedLift p x a) :
    ↥(GenLoop (Fin n) C(I,X) (ContinuousMap.const I x)) :=
  ⟨(⟨fun u : Box n × I => lift.map (u.2,u.1),
    lift.map.continuous.comp (continuous_snd.prodMk continuous_fst)⟩ : C(Box n × I,X)).curry,
    fun z edge => ContinuousMap.ext fun t => lift.fixed (t,z) (.inr edge)⟩

private lemma readTrans {y : Y} (i : Fin n) (f g : ↥(GenLoop (Fin n) Y y)) (z : Box n) :
    (GenLoop.transAt i f g).val z = if (z i).val ≤ 1 / 2 then
      f.val (Function.update z i (projIcc 0 1 zero_le_one (2 * (z i).val))) else
      g.val (Function.update z i (projIcc 0 1 zero_le_one (2 * (z i).val - 1))) := rfl

private lemma tailUpdate (i : Fin n) (u : I × Box n) (t : I) :
    Function.update ((splitBox n).symm u) i.succ t =
      (splitBox n).symm (u.1,Function.update u.2 i t) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]
    rfl
  | succ j =>
    change Function.update ((splitBox n).symm u) i.succ t j.succ = Function.update u.2 i t j
    by_cases h : j = i
    · subst j; simp
    · rw [Function.update_of_ne (show j.succ ≠ i.succ by simpa using h),Function.update_of_ne h]
      rfl

private def pairedLift (i : Fin n) (first : MarkedLift p x a) (last : MarkedLift p x b) :
    MarkedLift p x (GenLoop.transAt i.succ a b) where
  map := ⟨fun z => (GenLoop.transAt i (tracks first) (tracks last)).val z.2 z.1,
    continuous_eval.comp (((GenLoop.transAt i (tracks first) (tracks last)).val.continuous.comp
      continuous_snd).prodMk continuous_fst)⟩
  over := by
    intro z
    change p ((GenLoop.transAt i (tracks first) (tracks last)).val z.2 z.1) = _
    rw [readTrans,readTrans,tailUpdate,tailUpdate]
    have coord : (splitBox n).symm z i.succ = z.2 i := rfl
    simp only [coord]
    split
    · exact first.over _
    · exact last.over _
  fixed := by
    intro z member
    change (GenLoop.transAt i (tracks first) (tracks last)).val z.2 z.1 = x
    rcases member with bottom|side
    · rw [readTrans]
      split
      · exact first.fixed _ (.inl bottom)
      · exact last.fixed _ (.inl bottom)
    · rw [(GenLoop.transAt i (tracks first) (tracks last)).property _ side]
      rfl

private lemma pairedTop (i : Fin n) (first : MarkedLift p x a) (last : MarkedLift p x b) :
    (pairedLift i first last).top = GenLoop.transAt i first.top last.top := by
  apply GenLoop.ext
  intro z
  apply Subtype.ext
  change (GenLoop.transAt i (tracks first) (tracks last)).val z 1 =
    ((GenLoop.transAt i first.top last.top).val z).val
  rw [readTrans,readTrans]
  split <;> rfl

def connectingHom (fibration : SerreFibration p) (x : X) (n : ℕ) :
    HigherGroup (n+2) (p x) →* HigherGroup (n+1) (markedPoint p x) where
  toFun := ConnectingMap fibration x (n+1)
  map_one' := (figure_9_7 (n := n+1) fibration x 1).mpr ⟨1,rfl⟩
  map_mul' := by
    intro left right
    obtain ⟨f,rfl⟩ := Quotient.exists_rep left
    obtain ⟨g,rfl⟩ := Quotient.exists_rep right
    obtain ⟨first⟩ := markedLiftExists fibration x f
    obtain ⟨last⟩ := markedLiftExists fibration x g
    have product := HomotopyGroup.mul_spec (i := (0 : Fin (n+1)).succ) (p := f) (q := g)
    refine (congrArg (ConnectingMap fibration x (n+1)) product).trans ?_
    refine (connectingOfLift fibration (pairedLift 0 last first)).trans ?_
    refine (congrArg Quotient.mk' (pairedTop 0 last first)).trans ?_
    refine (p142_l33 n (markedPoint p x) first.top last.top).symm.trans ?_
    exact congrArg₂ (fun u v : HigherGroup (n+1) (markedPoint p x) => u * v)
      (connectingOfLift fibration first).symm (connectingOfLift fibration last).symm

theorem theorem_9_5_9 (fibration : SerreFibration p) (x : X) (n : ℕ) :
    let i := inducedMap (fiberInclusion p x) (markedPoint p x) n
    let project := inducedMap p x n
    let boundary := ConnectingMap fibration x n
    (∀ c, c ∈ range boundary ↔ i c = baseClass n x) ∧
    (∀ c, c ∈ range i ↔ project c = baseClass n (p x)) ∧
    (∀ c, c ∈ range (inducedMap p x (n+1)) ↔ boundary c = baseClass n (markedPoint p x)) ∧
    (∀ u v, ConnectingMap fibration x (n+1) (u * v) =
      ConnectingMap fibration x (n+1) u * ConnectingMap fibration x (n+1) v) := by
  intro i project boundary
  refine ⟨p210_l18 fibration x,fun c => ⟨?_,p210_l19 fibration x c⟩,
    fun c => (figure_9_7 fibration x c).symm,fun u v => (connectingHom fibration x n).map_mul u v⟩
  rintro ⟨d,rfl⟩
  obtain ⟨a,rfl⟩ := Quotient.exists_rep d
  have constant : loopImage p (loopImage (fiberInclusion p x) a) = GenLoop.const :=
    GenLoop.ext _ _ fun z => (a.val z).property
  exact congrArg Quotient.mk' constant
abbrev FibrationExactSequence := @theorem_9_5_9

-- Prefix paths give an explicit lift. Evaluating their terminal face
-- recovers the original cube, even at the pointed-set end of the sequence.
private def prefixLift (base : X) (loop : ↥(GenLoop (Fin (n+1)) X base)) :
    MarkedLift (endpoint base) (stationary base) loop := by
  let follow : C((I × Box n) × I,X) :=
    ⟨fun u => loop.val ((splitBox n).symm (u.1.1 * u.2,u.1.2)),
      loop.val.continuous.comp ((splitBox n).symm.continuous.comp
        ((continuous_fst.fst.mul continuous_snd).prodMk continuous_fst.snd))⟩
  have starts (z : I × Box n) : follow.curry z 0 = base := by
    change loop.val ((splitBox n).symm (z.1 * 0,z.2)) = base
    rw [mul_zero]
    exact loop.property _ ((boxEdge (0,z.2)).mpr (.inl (.inl rfl)))
  refine ⟨⟨fun z => ⟨follow.curry z,starts z⟩,follow.curry.continuous.subtype_mk _⟩,?_,?_⟩
  · intro z
    change loop.val ((splitBox n).symm (z.1 * 1,z.2)) = _
    rw [mul_one]
  · intro z member
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change loop.val ((splitBox n).symm (z.1 * t,z.2)) = base
    apply loop.property
    apply (boxEdge _).mpr
    rcases member with bottom|edge
    · exact .inl (.inl (show z.1 * t = 0 by rw [bottom,zero_mul]))
    · exact .inr edge

private lemma prefixTop (base : X) (loop : ↥(GenLoop (Fin (n+1)) X base)) (z : Box (n+1)) :
    ((prefixLift base loop).top.val (splitBox n z).2).val.val (splitBox n z).1 = loop.val z := by
  change loop.val ((splitBox n).symm (1 * (splitBox n z).1,(splitBox n z).2)) = _
  rw [one_mul]
  exact congrArg loop.val ((splitBox n).symm_apply_apply z)

theorem example_9_5_10 (base : X) (n : ℕ) :
    Function.Bijective (ConnectingMap (corollary_9_5_8 base).1 (stationary base) n) := by
  have fibration := (corollary_9_5_8 base).1
  constructor
  · intro left right equal
    obtain ⟨a,rfl⟩ := Quotient.exists_rep left
    obtain ⟨b,rfl⟩ := Quotient.exists_rep right
    rw [connectingOfLift fibration (prefixLift base a),connectingOfLift fibration (prefixLift base b)]
      at equal
    have related : GenLoop.Homotopic (prefixLift base a).top (prefixLift base b).top :=
      Quotient.exact equal
    obtain ⟨H⟩ := related
    let read (s : I) (z : Box (n+1)) :=
      (H (s,(splitBox n z).2)).val.val (splitBox n z).1
    have start (z : Box (n+1)) : read 0 z = a.val z := by
      unfold read
      rw [H.apply_zero]
      exact prefixTop base a z
    apply Quotient.sound
    change GenLoop.Homotopic a b
    refine ⟨{ toFun := fun u => read u.1 u.2
              continuous_toFun := ?_
              map_zero_left := start
              map_one_left := ?_
              prop' := ?_ }⟩
    · have hs : Continuous (fun u : I × Box (n+1) => splitBox n u.2) :=
        (splitBox n).continuous.comp continuous_snd
      exact continuous_eval.comp ((H.continuous.comp
        (continuous_fst.prodMk hs.snd)).subtype_val.subtype_val.prodMk hs.fst)
    · intro z
      unfold read
      rw [H.apply_one]
      exact prefixTop base b z
    · intro s z edge
      change read s z = a.val z
      have faces := boxEdge (splitBox n z)
      rw [Homeomorph.symm_apply_apply] at faces
      rcases faces.mp edge with (low|high)|side
      · rw [a.property z edge]
        unfold read
        rw [low]
        exact (H (s,(splitBox n z).2)).val.property
      · rw [a.property z edge]
        unfold read
        rw [high]
        exact (H (s,(splitBox n z).2)).property
      · unfold read
        rw [H.eq_fst s side]
        exact prefixTop base a z
  · intro c
    obtain ⟨unique⟩ := example_9_5_10_vanishing base n
    exact (p210_l18 fibration (stationary base) c).mpr (unique _ _)
abbrev BasedPathConnectingBijection := @example_9_5_10

def basedPathConnectingIso (base : X) (n : ℕ) :
    HigherGroup (n+2) base ≃*
      HigherGroup (n+1) (markedPoint (endpoint base) (stationary base)) :=
  MulEquiv.ofBijective (connectingHom (corollary_9_5_8 base).1 (stationary base) n)
    (example_9_5_10 base (n+1))

end Laures.ABasicCourseInTopology.Chapter09
