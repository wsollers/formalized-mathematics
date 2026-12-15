import Zorich.MathematicalAnalysis1.Chapter01.ImageExercises
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

/-! §1.3.5, Exercise 8. Empty and singleton factors matter. -/

namespace Zorich.MathematicalAnalysis1.Chapter01

noncomputable section

open Function Set

variable {X Y : Type*}

private theorem scaledPower (k : ℝ) (hk : 0 < k) (n : ℕ) (hn : n ≠ 0) :
    Bijective (fun r : Radius => (⟨k*r.val^n, mul_pos hk (pow_pos r.property _)⟩ : Radius)) := by
  constructor
  · intro x y h
    have e : x.val^n = y.val^n := mul_left_cancel₀ hk.ne' (congrArg Subtype.val h)
    exact Subtype.ext (by
      rw [← Real.pow_rpow_inv_natCast x.property.le hn, e,
        Real.pow_rpow_inv_natCast y.property.le hn])
  · intro y
    have h : 0 < y.val/k := div_pos y.property hk
    refine ⟨⟨(y.val/k)^((n : ℝ)⁻¹), Real.rpow_pos_of_pos h _⟩, Subtype.ext ?_⟩
    change k*((y.val/k)^((n : ℝ)⁻¹))^n = y.val
    rw [Real.rpow_inv_natCast_pow h.le hn, mul_div_cancel₀ _ hk.ne']

theorem exercise_1_3_8_a_1 : Bijective example_1_3_1_l ∧ Bijective example_1_3_1_v := by
  constructor
  · simpa [example_1_3_1_l, Function.Bijective, Function.Injective, Function.Surjective]
      using scaledPower (2*Real.pi) (by positivity) 1 (by decide)
  · exact scaledPower (4/3*Real.pi) (by positivity) 3 (by decide)

private theorem constantClass (f : X → ℝ) (c : ℝ) (hc : ∀ x, f x = c) :
    ¬ Surjective f ∧ (Injective f ↔ Subsingleton X) := by
  refine ⟨fun h => ?_, ⟨fun i => ⟨fun x y => i ((hc x).trans (hc y).symm)⟩,
    fun h _ _ _ => h.elim _ _⟩⟩
  obtain ⟨x,e⟩ := h (c+1)
  linarith [hc x]

theorem exercise_1_3_8_a_2 (Frame : Type*) (c : ℝ) :
    ¬ Surjective (example_1_3_2 Frame c) ∧
      (Injective (example_1_3_2 Frame c) ↔ Subsingleton Frame) :=
  constantClass _ c (fun _ => rfl)

theorem exercise_1_3_8_c_g (v : ℝ) :
    LeftInverse (example_1_3_3_g (-v)) (example_1_3_3_g v) ∧
    RightInverse (example_1_3_3_g (-v)) (example_1_3_3_g v) := by
  constructor <;> rintro ⟨x,t⟩ <;> simp [example_1_3_3_g] <;> ring

private theorem undoBoost (v c : ℝ) (hc : 0 < c) (hv : |v| < c) :
    LeftInverse (example_1_3_3_l (-v) c) (example_1_3_3_l v c) := by
  have hv' := abs_lt.mp hv
  have hd : 0 < 1 - (v/c)^2 := by
    rw [div_pow, sub_pos, div_lt_one (by positivity : 0 < c^2)]
    nlinarith [mul_pos (sub_pos.mpr hv'.2) (show 0 < c + v by linarith)]
  let d := Real.sqrt (1 - (v/c)^2)
  have dn : d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have ed : d^2*c^2 = c^2-v^2 := by
    rw [show d^2 = 1 - (v/c)^2 from Real.sq_sqrt hd.le]
    field_simp
    <;> ring
  rintro ⟨x,t⟩
  simp only [example_1_3_3_l, neg_div, neg_sq]
  change (((x-v*t)/d - -v*((t-v/c^2*x)/d))/d,
    ((t-v/c^2*x)/d - -(v/c^2)*((x-v*t)/d))/d) = (x,t)
  apply Prod.ext <;> dsimp only <;> field_simp <;> first
    | linear_combination -x * ed
    | linear_combination -t * ed

theorem exercise_1_3_8_c_l (v c : ℝ) (hc : 0 < c) (hv : |v| < c) :
    LeftInverse (example_1_3_3_l (-v) c) (example_1_3_3_l v c) ∧
    RightInverse (example_1_3_3_l (-v) c) (example_1_3_3_l v c) := by
  refine ⟨undoBoost v c hc hv, ?_⟩
  simpa [RightInverse] using undoBoost (-v) c hc (by simpa using hv)

theorem exercise_1_3_8_a_3 (v c : ℝ) (hc : 0 < c) (hv : |v| < c) :
    Bijective (example_1_3_3_g v) ∧ Bijective (example_1_3_3_l v c) :=
  ⟨⟨(exercise_1_3_8_c_g v).1.injective,(exercise_1_3_8_c_g v).2.surjective⟩,
    ⟨(exercise_1_3_8_c_l v c hc hv).1.injective,(exercise_1_3_8_c_l v c hc hv).2.surjective⟩⟩

theorem p034_l38_obstruction (p : ℝ × ℝ) : example_1_3_3_l 1 1 p = (0,0) := by
  simp [example_1_3_3_l]

theorem exercise_1_3_8_a_4 (A B : Type*) :
    (Surjective (@Prod.fst A B) ↔ IsEmpty A ∨ Nonempty B) ∧
    (Injective (@Prod.fst A B) ↔ IsEmpty A ∨ Subsingleton B) ∧
    (Surjective (@Prod.snd A B) ↔ IsEmpty B ∨ Nonempty A) ∧
    (Injective (@Prod.snd A B) ↔ IsEmpty B ∨ Subsingleton A) := by
  refine ⟨⟨fun h => ?_, ?_⟩,⟨fun h => ?_, ?_⟩,⟨fun h => ?_, ?_⟩,⟨fun h => ?_, ?_⟩⟩
  · rcases isEmpty_or_nonempty A with e|⟨a⟩
    · exact .inl e
    · obtain ⟨p,_⟩ := h a.some; exact .inr ⟨p.2⟩
  · rintro (e|⟨b⟩) a
    · exact (e.false a).elim
    · exact ⟨(a,b.some),rfl⟩
  · rcases isEmpty_or_nonempty A with e|⟨a⟩
    · exact .inl e
    · exact .inr ⟨fun b c => congrArg Prod.snd (@h (a.some,b) (a.some,c) rfl)⟩
  · rintro (e|s) p q h
    · exact (e.false p.1).elim
    · exact Prod.ext h (s.elim _ _)
  · rcases isEmpty_or_nonempty B with e|⟨b⟩
    · exact .inl e
    · obtain ⟨p,_⟩ := h b.some; exact .inr ⟨p.1⟩
  · rintro (e|⟨a⟩) b
    · exact (e.false b).elim
    · exact ⟨(a.some,b),rfl⟩
  · rcases isEmpty_or_nonempty B with e|⟨b⟩
    · exact .inl e
    · exact .inr ⟨fun a c => congrArg Prod.fst (@h (a,b.some) (c,b.some) rfl)⟩
  · rintro (e|s) p q h
    · exact (e.false p.2).elim
    · exact Prod.ext (s.elim _ _) h

theorem exercise_1_3_8_a_5 (A : Type*) : Bijective (@example_1_3_5 A) :=
  (show Involutive (@example_1_3_5 A) from fun _ => compl_compl _).bijective

theorem exercise_1_3_8_a_6 (E : Set X) :
    let f := E.indicator (fun _ => (1 : ℝ))
    ¬ Surjective f ∧ (Injective f ↔ E.Subsingleton ∧ (Eᶜ).Subsingleton) := by
  intro f
  constructor
  · intro h
    obtain ⟨x,e⟩ := h 2
    by_cases a : x ∈ E <;> norm_num [f, indicator, a] at e
  · constructor
    · intro h
      constructor
      · intro x hx y hy; apply h; simp [f,hx,hy]
      · intro x hx y hy
        change x ∉ E at hx
        change y ∉ E at hy
        apply h; simp [f,hx,hy]
    · rintro ⟨a,b⟩ x y h
      by_cases hx : x ∈ E <;> by_cases hy : y ∈ E
      · exact a hx hy
      · simp [f,hx,hy] at h
      · simp [f,hx,hy] at h
      · exact b hx hy

theorem exercise_1_3_8_a_7 (x : X) (B : Type*) :
    Surjective (example_1_3_7 (Y := B) x) ∧
    (Injective (example_1_3_7 (Y := B) x) ↔ Subsingleton X ∨ Subsingleton B) := by
  classical
  refine ⟨fun b => ⟨fun _ => b,rfl⟩, ?_⟩
  constructor
  · intro h
    by_cases e : ∀ y, y = x
    · exact .inl ⟨fun y z => (e y).trans (e z).symm⟩
    obtain ⟨y,hy⟩ := not_forall.mp e
    refine .inr ⟨fun b c => ?_⟩
    have eq : (fun _ : X => b) = fun z => if z = x then b else c :=
      h (by simp [example_1_3_7])
    simpa [hy] using congrFun eq y
  · rintro (e|e) f g h
    · exact funext fun y => by rw [e.elim y x]; exact h
    · exact funext fun _ => e.elim _ _

private theorem pause {S : Type*} [MetricSpace S] {a b : S} (γ : Curve a b)
    (φ : ℝ → ℝ) (hm : Monotone φ) (hc : Continuous φ) (l : φ 0 = 0) (r : φ 1 = 1) :
    ∃ δ : Curve a b, δ.val = γ.val ∘ φ ∧ example_1_3_8 δ = example_1_3_8 γ := by
  have onto : φ '' Icc 0 1 = Icc 0 1 := by
    rw [hc.continuousOn.image_Icc_of_monotoneOn zero_le_one (hm.monotoneOn _),l,r]
  have eq : eVariationOn (γ.val ∘ φ) (Icc 0 1) = eVariationOn γ.val (Icc 0 1) := by
    rw [eVariationOn.comp_eq_of_monotoneOn _ _ (hm.monotoneOn _),onto]
  obtain ⟨c,d,e,h,lo,hi⟩ := γ.property
  have maps : MapsTo φ (Icc 0 1) (Icc 0 1) := fun x hx => by
    have hy : φ x ∈ φ '' Icc 0 1 := ⟨x,hx,rfl⟩
    rwa [onto] at hy
  refine ⟨⟨γ.val ∘ φ,c.comp hc.continuousOn maps,by simp [l,d],by simp [r,e],?_,
    fun t ht => lo _ ((hm ht).trans_eq l),fun t ht => hi _ (r.symm.trans_le (hm ht))⟩,rfl,?_⟩
  · unfold BoundedVariationOn; rw [eq]; exact h
  · exact congrArg ENNReal.toReal eq

theorem exercise_1_3_8_a_8 {S : Type*} [MetricSpace S] (a b : S) :
    ¬ Surjective (example_1_3_8 (a := a) (b := b)) ∧
    (a ≠ b → Nonempty (Curve a b) → ¬ Injective (example_1_3_8 (a := a) (b := b))) := by
  constructor
  · intro h
    obtain ⟨γ,e⟩ := h (-1)
    have h0 : 0 ≤ example_1_3_8 γ := ENNReal.toReal_nonneg
    linarith
  · rintro ne ⟨γ⟩ h
    obtain ⟨u,hu,eu⟩ := pause γ (fun x => min (2*x) 1)
      (fun _ _ e => min_le_min (by linarith) le_rfl) (by fun_prop) (by norm_num) (by norm_num)
    obtain ⟨v,hv,ev⟩ := pause γ (fun x => max (2*x-1) 0)
      (fun _ _ e => max_le_max (by linarith) le_rfl) (by fun_prop) (by norm_num) (by norm_num)
    have he := congrFun (congrArg Subtype.val (h (eu.trans ev.symm))) (1/2 : ℝ)
    rw [hu,hv] at he
    norm_num [γ.property.2.1, γ.property.2.2.1] at he
    exact ne he.symm

theorem exercise_1_3_8_a_8_loops {S : Type*} [MetricSpace S] (a b : S) :
    Injective (example_1_3_8 (a := a) (b := b)) ↔ ∀ γ : Curve a b, ∀ t, γ.val t = a := by
  constructor
  · intro h γ t
    obtain ⟨u,hu,eu⟩ := pause γ (fun x => min (2*x) 1)
      (fun _ _ e => min_le_min (by linarith) le_rfl) (by fun_prop) (by norm_num) (by norm_num)
    obtain ⟨v,hv,ev⟩ := pause γ (fun x => max (2*x-1) 0)
      (fun _ _ e => max_le_max (by linarith) le_rfl) (by fun_prop) (by norm_num) (by norm_num)
    have e := congrArg Subtype.val (h (eu.trans ev.symm))
    rw [hu,hv] at e
    have const (s : ℝ) (hs : s ≤ 1) : γ.val s = a := by
      have h' := congrFun e (s/2)
      simp only [comp_apply,show 2*(s/2) = s by ring,min_eq_left hs,
        max_eq_right (sub_nonpos.mpr hs),γ.property.2.1] at h'
      exact h'
    rcases le_total t 1 with l|r
    · exact const t l
    exact (γ.property.2.2.2.2.2 t r).trans (γ.property.2.2.1.symm.trans (const 1 le_rfl))
  · exact fun h γ δ _ => Subtype.ext (funext fun t => (h γ t).trans (h δ t).symm)

theorem exercise_1_3_8_a_9 (a : ℝ) : Bijective (example_1_3_9 a) := by
  refine bijective_iff_has_inverse.mpr ⟨example_1_3_9 (-a),?_,?_⟩ <;>
    intro f <;> funext x <;> simp [example_1_3_9,add_assoc]

theorem exercise_1_3_8_a_10 :
    let rest : example_1_3_10_particle := fun _ _ => 0
    let line : example_1_3_10_particle := fun t _ => t
    ¬ Injective rest ∧ ¬ Surjective rest ∧ Injective line ∧ ¬ Surjective line := by
  intro rest line
  refine ⟨fun h => zero_ne_one (@h 0 1 rfl), ?_,
    fun _ _ h => congrFun h 0, ?_⟩
  · intro h
    obtain ⟨t,e⟩ := h (fun _ => 1)
    exact zero_ne_one (congrFun e 0)
  · intro h
    obtain ⟨t,e⟩ := h (fun i => if i = 0 then 0 else 1)
    have z : t = 0 := congrFun e 0
    have o : t = 1 := congrFun e 1
    exact zero_ne_one (z.symm.trans o)

theorem exercise_1_3_8_a_11 {n : ℕ} (Q : Set (Config n)) (e : Q ≃ ℝ) :
    ∃ U V : example_1_3_11 Q, Bijective U ∧ ¬ Injective V ∧ ¬ Surjective V := by
  refine ⟨e,fun _ => 0,e.bijective,?_,(constantClass _ 0 (fun _ => rfl)).1⟩
  intro h
  exact zero_ne_one (e.symm.injective (@h (e.symm 0) (e.symm 1) rfl))

theorem exercise_1_3_8_a_12 (E : X → ℝ) (c : ℝ) (h : ∀ s, E s = c) :
    ¬ Surjective E ∧ (Injective E ↔ Subsingleton X) := constantClass E c h

theorem exercise_1_3_8_a_12_free {n : ℕ} (Q : Set (Config n)) (e : Q ≃ ℝ) :
    ∃ (U : example_1_3_11 Q) (K : Config n → ℝ) (Φ : Set (Q × Config n)),
      Bijective (example_1_3_12 U K Φ) := by
  let Φ := {p : Q × Config n | p.2 = 0}
  refine ⟨e,fun v => ∑ i, ∑ j, (v i j)^2 / 2,Φ,?_⟩
  have value (x : Φ) : example_1_3_12 e (fun v => ∑ i, ∑ j, (v i j)^2 / 2) Φ x =
      e x.val.1 := by
    have hx : x.val.2 = 0 := x.property
    simp [example_1_3_12,hx]
  constructor
  · intro x y h
    rw [value,value] at h
    have hx : x.val.2 = 0 := x.property
    have hy : y.val.2 = 0 := y.property
    exact Subtype.ext (Prod.ext (e.injective h) (hx.trans hy.symm))
  · intro y
    refine ⟨⟨(e.symm y,0),rfl⟩,?_⟩
    rw [value]
    exact e.apply_symm_apply y

theorem exercise_1_3_8_b :
    ∃ O : ℝ × Radius → ℝ, ∀ (V : ℝ) (R : Radius) (I : ℝ),
      ((V,R),I) ∈ graph O ↔ I * R.val = V := by
  refine ⟨fun p => p.1/p.2.val,fun V R I => ?_⟩
  exact eq_comm.trans (eq_div_iff R.property.ne')

abbrev PositiveRadiusBijections := @exercise_1_3_8_a_1
abbrev FrameClassification := @exercise_1_3_8_a_2
abbrev GalileanInverse := @exercise_1_3_8_c_g
abbrev LorentzInverse := @exercise_1_3_8_c_l
abbrev CoordinateBijections := @exercise_1_3_8_a_3
abbrev LightSpeedDegeneracy := @p034_l38_obstruction
abbrev ProjectionClassification := @exercise_1_3_8_a_4
abbrev ComplementBijection := @exercise_1_3_8_a_5
abbrev IndicatorClassification := @exercise_1_3_8_a_6
abbrev EvaluationClassification := @exercise_1_3_8_a_7
abbrev LengthClassification := @exercise_1_3_8_a_8
abbrev LengthInjectivityCriterion := @exercise_1_3_8_a_8_loops
abbrev ShiftBijection := @exercise_1_3_8_a_9
abbrev TrajectoryClassification := @exercise_1_3_8_a_10
abbrev PotentialClassification := @exercise_1_3_8_a_11
abbrev ConservedEnergyClassification := @exercise_1_3_8_a_12
abbrev UnrestrictedTotalEnergy := @exercise_1_3_8_a_12_free
abbrev OhmGraph := @exercise_1_3_8_b

end

end Zorich.MathematicalAnalysis1.Chapter01
