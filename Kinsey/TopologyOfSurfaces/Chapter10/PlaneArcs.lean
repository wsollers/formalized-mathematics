import Kinsey.TopologyOfSurfaces.Chapter04.Arcs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
Arcs and loops as sets. Two arcs with the same ends which meet nowhere else make
a loop, and any two points of a loop cut it into two such arcs.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10.Tiling
open Set Function Topology
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- `A` is the image of an injective path from `a` to `b`. -/
def Arc (A : Set X) (a b : X) : Prop :=
  ∃ γ : C(unitInterval,X), Injective γ ∧ γ 0 = a ∧ γ 1 = b ∧ range γ = A

/-- `C` is an embedded circle. -/
abbrev Loop (C : Set X) : Prop := Nonempty (Circle ≃ₜ C)

lemma Arc.left {A : Set X} {a b : X} (h : Arc A a b) : a ∈ A := by
  obtain ⟨γ,-,rfl,-,rfl⟩ := h
  exact ⟨0,rfl⟩

lemma Arc.right {A : Set X} {a b : X} (h : Arc A a b) : b ∈ A := by
  obtain ⟨γ,-,-,rfl,rfl⟩ := h
  exact ⟨1,rfl⟩

lemma Arc.ne {A : Set X} {a b : X} (h : Arc A a b) : a ≠ b := by
  obtain ⟨γ,i,rfl,rfl,-⟩ := h
  exact fun e => zero_ne_one (i e)

lemma Arc.compact {A : Set X} {a b : X} (h : Arc A a b) : IsCompact A := by
  obtain ⟨γ,-,-,-,rfl⟩ := h
  exact isCompact_range γ.continuous

lemma Arc.connected {A : Set X} {a b : X} (h : Arc A a b) : IsPreconnected A := by
  obtain ⟨γ,-,-,-,rfl⟩ := h
  exact isPreconnected_range γ.continuous

lemma Arc.symm {A : Set X} {a b : X} (h : Arc A a b) : Arc A b a := by
  obtain ⟨γ,i,rfl,rfl,rfl⟩ := h
  refine ⟨⟨fun t => γ (unitInterval.symm t),by fun_prop⟩,
    i.comp unitInterval.symm_bijective.injective,by simp,by simp,?_⟩
  exact unitInterval.symm_bijective.surjective.range_comp γ

lemma Arc.image {A : Set X} {a b : X} (h : Arc A a b) {f : X → Y} (hf : Continuous f)
    (i : InjOn f A) : Arc (f '' A) (f a) (f b) := by
  obtain ⟨γ,j,rfl,rfl,rfl⟩ := h
  exact ⟨⟨fun t => f (γ t),by fun_prop⟩,fun s t e => j (i ⟨s,rfl⟩ ⟨t,rfl⟩ e),rfl,rfl,
    range_comp f γ⟩

/-- An arc has points besides its ends. -/
lemma Arc.middle {A : Set X} {a b : X} (h : Arc A a b) : ∃ m ∈ A, m ≠ a ∧ m ≠ b := by
  obtain ⟨γ,i,rfl,rfl,rfl⟩ := h
  refine ⟨_,⟨⟨1/2,by norm_num,by norm_num⟩,rfl⟩,fun e => ?_,fun e => ?_⟩
  · have := congrArg Subtype.val (i e); norm_num at this
  · have := congrArg Subtype.val (i e); norm_num at this

/-- Two arcs joined end to end. -/
lemma Arc.append {A B : Set X} {a b c : X} (h : Arc A a b) (k : Arc B b c)
    (meet : A ∩ B ⊆ {b}) : Arc (A ∪ B) a c := by
  obtain ⟨α,i,rfl,rfl,rfl⟩ := h
  obtain ⟨β,j,e,rfl,rfl⟩ := k
  let p : Path (α 0) (α 1) := ⟨α,rfl,rfl⟩
  let q : Path (α 1) (β 1) := ⟨β,e,rfl⟩
  have r : range (p.trans q) = range α ∪ range β := Path.trans_range p q
  refine ⟨(p.trans q).toContinuousMap,fun s t h => ?_,(p.trans q).source,(p.trans q).target,r⟩
  change p.trans q s = p.trans q t at h
  have cross (x y : unitInterval) (h : α x = β y) : x = 1 ∧ y = 0 := by
    have m : α x = α 1 := meet ⟨⟨x,rfl⟩,⟨y,h.symm⟩⟩
    exact ⟨i m,j (h.symm.trans (m.trans e.symm))⟩
  rw [Path.trans_apply,Path.trans_apply] at h
  split_ifs at h with hs ht ht
  · have := congrArg Subtype.val (i h)
    exact Subtype.ext (by simpa using this)
  · obtain ⟨-,z⟩ := cross _ _ h
    have := congrArg Subtype.val z
    change 2*(t:ℝ)-1 = 0 at this
    exact absurd (by linarith) ht
  · obtain ⟨-,z⟩ := cross _ _ h.symm
    have := congrArg Subtype.val z
    change 2*(s:ℝ)-1 = 0 at this
    exact absurd (by linarith) hs
  · have := congrArg Subtype.val (j h)
    exact Subtype.ext (by change 2*(s:ℝ)-1 = 2*(t:ℝ)-1 at this; linarith)

lemma Loop.compact {C : Set X} (h : Loop C) : IsCompact C := by
  obtain ⟨e⟩ := h
  exact isCompact_iff_compactSpace.mpr e.compactSpace

lemma loop_of_map [T2Space X] {f : Circle → X} (hf : Continuous f) (i : Injective f) :
    Loop (range f) := ⟨(hf.isClosedEmbedding i).isEmbedding.toHomeomorph⟩

lemma Loop.map {C : Set X} (h : Loop C) :
    ∃ f : Circle → X, Continuous f ∧ Injective f ∧ range f = C := by
  obtain ⟨e⟩ := h
  refine ⟨fun u => e u,continuous_subtype_val.comp e.continuous,
    Subtype.val_injective.comp e.injective,?_⟩
  change range (Subtype.val ∘ e) = C
  rw [e.surjective.range_comp,Subtype.range_coe]

lemma Loop.image [T2Space Y] {C : Set X} (h : Loop C) {f : X → Y} (hf : Continuous f)
    (i : InjOn f C) : Loop (f '' C) := by
  obtain ⟨g,hg,j,rfl⟩ := h.map
  rw [← range_comp]
  exact loop_of_map (hf.comp hg) fun s t e => j (i ⟨s,rfl⟩ ⟨t,rfl⟩ e)

/-- Two arcs which share exactly their ends make a loop. -/
theorem loop_of_arcs [T2Space X] {A B : Set X} {a b : X} (h : Arc A a b) (k : Arc B a b)
    (meet : A ∩ B ⊆ {a,b}) : Loop (A ∪ B) := by
  obtain ⟨α,i,rfl,rfl,rfl⟩ := h
  obtain ⟨β,j,e0,e1,rfl⟩ := k
  have cut (x y : unitInterval) (h : α x = β y) : (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) := by
    rcases meet ⟨⟨x,rfl⟩,⟨y,h.symm⟩⟩ with m | m
    · exact Or.inl ⟨i m,j (h.symm.trans (m.trans e0.symm))⟩
    · exact Or.inr ⟨i m,j (h.symm.trans (Eq.trans m e1.symm))⟩
  let P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have cP : Continuous P := continuous_projIcc (h := zero_le_one)
  have vP {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) : (P x : ℝ) = x :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨lo,hi⟩)
  let G (x : ℝ) : X := if x ≤ 1 then α (P x) else β (P (2-x))
  have cG : Continuous G := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    rintro x rfl
    have : P (2-1) = 1 := Subtype.ext (by rw [vP] <;> norm_num)
    have : P 1 = 1 := Subtype.ext (by rw [vP] <;> norm_num)
    norm_num [this,e1]
  have closed : G 0 = G ((2:ℕ):ℝ) := by
    have a0 : P 0 = 0 := Subtype.ext (by rw [vP] <;> norm_num)
    have : G ((2:ℕ):ℝ) = β (P (2-(2:ℕ))) := if_neg (by norm_num)
    rw [this]
    have : G 0 = α (P 0) := if_pos zero_le_one
    rw [this]
    norm_num [a0,e0]
  obtain ⟨γ,hγ⟩ := Chapter04.Words.weave two_pos G cG closed
  have val (s : unitInterval) : γ (Chapter03.p057_l14 s) = G (2*s) := by
    have := hγ (2*s) (by have := s.2.1; positivity) (by have := s.2.2; push_cast; linarith)
    simpa using this
  have inj : Injective γ := by
    intro u v huv
    obtain ⟨s,rfl⟩ := Chapter03.loop_surj u
    obtain ⟨t,rfl⟩ := Chapter03.loop_surj v
    change γ (Chapter03.p057_l14 s) = γ (Chapter03.p057_l14 t) at huv
    change Chapter03.p057_l14 s = Chapter03.p057_l14 t
    rw [val,val] at huv
    have s0 := s.2.1; have s1 := s.2.2; have t0 := t.2.1; have t1 := t.2.2
    have ends : Chapter03.p057_l14 1 = Chapter03.p057_l14 0 := by simp [Chapter03.p057_l14]
    have mixed (s t : unitInterval) (hs : 2*(s:ℝ) ≤ 1) (ht : ¬ 2*(t:ℝ) ≤ 1)
        (h : α (P (2*s)) = β (P (2-2*t))) : Chapter03.p057_l14 s = Chapter03.p057_l14 t := by
      have s0 := s.2.1; have t1 := t.2.2
      rcases cut _ _ h with ⟨p,q⟩ | ⟨p,q⟩
      · have p := congrArg Subtype.val p
        have q := congrArg Subtype.val q
        rw [vP (by linarith) hs] at p
        rw [vP (by linarith) (by linarith)] at q
        have p : (s:ℝ) = 0 := by change 2*(s:ℝ) = 0 at p; linarith
        have q : (t:ℝ) = 1 := by change 2-2*(t:ℝ) = 0 at q; linarith
        rw [p,q,ends]
      · have q := congrArg Subtype.val q
        rw [vP (by linarith) (by linarith)] at q
        change 2-2*(t:ℝ) = 1 at q
        exact absurd (by linarith) ht
    by_cases hs : 2*(s:ℝ) ≤ 1 <;> by_cases ht : 2*(t:ℝ) ≤ 1 <;>
      simp only [G,hs,ht,if_true,if_false] at huv
    · have := congrArg Subtype.val (i huv)
      rw [vP (by linarith) hs,vP (by linarith) ht] at this
      rw [show (s:ℝ) = t by linarith]
    · exact mixed s t hs ht huv
    · exact (mixed t s ht hs huv.symm).symm
    · have := congrArg Subtype.val (j huv)
      rw [vP (by linarith) (by linarith),vP (by linarith) (by linarith)] at this
      rw [show (s:ℝ) = t by linarith]
  have all : range γ = range α ∪ range β := by
    apply Subset.antisymm
    · rintro _ ⟨u,rfl⟩
      obtain ⟨s,rfl⟩ := Chapter03.loop_surj u
      change γ (Chapter03.p057_l14 s) ∈ _
      rw [val]
      by_cases hs : 2*(s:ℝ) ≤ 1
      · exact Or.inl ⟨_,(if_pos hs).symm⟩
      · exact Or.inr ⟨_,(if_neg hs).symm⟩
    · rintro _ (⟨t,rfl⟩ | ⟨t,rfl⟩)
      · have t0 := t.2.1; have t1 := t.2.2
        refine ⟨Chapter03.p057_l14 (⟨t/2,by linarith,by linarith⟩ : unitInterval),?_⟩
        rw [val]
        change G (2*((t:ℝ)/2)) = _
        rw [mul_div_cancel₀ _ two_ne_zero]
        exact (if_pos t1).trans (congrArg α (Subtype.ext (vP t0 t1)))
      · have t0 := t.2.1; have t1 := t.2.2
        refine ⟨Chapter03.p057_l14 (⟨1-t/2,by linarith,by linarith⟩ : unitInterval),?_⟩
        rw [val]
        change G (2*(1-(t:ℝ)/2)) = _
        rw [show 2*(1-(t:ℝ)/2) = 2-t by ring]
        by_cases h : (t:ℝ) = 1
        · have tt : t = 1 := Subtype.ext h
          have : P (2-t) = 1 := Subtype.ext (by rw [h,vP] <;> norm_num)
          refine (if_pos (by linarith)).trans ?_
          rw [this,tt,e1]
        · have : ¬ 2-(t:ℝ) ≤ 1 := fun k => h (le_antisymm t1 (by linarith))
          refine (if_neg this).trans (congrArg β (Subtype.ext ?_))
          rw [vP (by linarith) (by linarith)]
          ring
  exact all ▸ loop_of_map γ.continuous inj

private lemma turn_inj {c : ℝ} (h0 : c ≠ 0) (h1 : |c| < 2*Real.pi) (u : Circle) :
    Injective fun t : unitInterval => u*Circle.exp (c*t) := by
  intro s t e
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (mul_left_cancel e)
  have s0 := s.2.1; have s1 := s.2.2; have t0 := t.2.1; have t1 := t.2.2
  have k : |c*(s-t)| < 2*Real.pi := by
    rw [abs_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) ?_) h1
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have e : c*(s-t) = m*(2*Real.pi) := by rw [mul_sub]; linarith
  rw [e,abs_mul,abs_of_pos Real.two_pi_pos] at k
  have : |(m:ℝ)| < 1 := by
    by_contra n
    exact absurd k (not_lt.mpr (le_mul_of_one_le_left Real.two_pi_pos.le (not_lt.mp n)))
  have : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast this)
  rw [this,Int.cast_zero,zero_mul] at e
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h0))

private lemma angle (w : Circle) : ∃ θ, 0 ≤ θ ∧ θ < 2*Real.pi ∧ Circle.exp θ = w := by
  have a := Circle.exp_arg w
  have lo := Complex.neg_pi_lt_arg (w:ℂ)
  have hi := Complex.arg_le_pi (w:ℂ)
  have pi := Real.pi_pos
  by_cases h : 0 ≤ Complex.arg (w:ℂ)
  · exact ⟨_,h,by linarith,a⟩
  · exact ⟨Complex.arg (w:ℂ)+2*Real.pi,by linarith,by linarith,by
      rw [Circle.exp_add,Circle.exp_two_pi,mul_one,a]⟩

/-- Two points cut the circle into two arcs. -/
theorem circle_arcs {u v : Circle} (ne : u ≠ v) :
    ∃ A B : Set Circle, Arc A u v ∧ Arc B u v ∧ A ∩ B ⊆ {u,v} ∧ A ∪ B = univ := by
  obtain ⟨θ,h0,h1,e⟩ := angle (u⁻¹*v)
  have pi := Real.pi_pos
  have pos : 0 < θ := h0.lt_of_ne fun h => ne (by
    rw [← h,Circle.exp_zero] at e
    exact (inv_mul_eq_one.mp e.symm))
  have uv : u*Circle.exp θ = v := by rw [e,mul_inv_cancel_left]
  have e' : Circle.exp (θ-2*Real.pi) = Circle.exp θ :=
    Circle.exp_eq_exp.mpr ⟨-1,by push_cast; ring⟩
  let α : C(unitInterval,Circle) := ⟨fun t => u*Circle.exp (θ*t),by fun_prop⟩
  let β : C(unitInterval,Circle) := ⟨fun t => u*Circle.exp ((θ-2*Real.pi)*t),by fun_prop⟩
  refine ⟨range α,range β,⟨α,turn_inj pos.ne' (by rwa [abs_of_pos pos]) u,?_,?_,rfl⟩,
    ⟨β,turn_inj (by linarith) (by rw [abs_of_neg] <;> linarith) u,?_,?_,rfl⟩,?_,?_⟩
  · simp [α]
  · simpa [α] using uv
  · simp [β]
  · simpa [β,e'] using uv
  · rintro _ ⟨⟨s,rfl⟩,⟨t,h⟩⟩
    have s0 := s.2.1; have s1 := s.2.2; have t0 := t.2.1; have t1 := t.2.2
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (mul_left_cancel h)
    have a1 : 0 ≤ θ*s := by positivity
    have a2 : θ*s ≤ θ := mul_le_of_le_one_right h0 s1
    have b1 : (θ-2*Real.pi)*t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) t0
    have b2 : θ-2*Real.pi ≤ (θ-2*Real.pi)*t := by nlinarith
    have m1 : (m:ℝ) ≤ 0 := by
      by_contra n
      have : 0 < m := by exact_mod_cast not_le.mp n
      have : (1:ℝ) ≤ m := by exact_mod_cast this
      nlinarith
    have m2 : (-1:ℝ) ≤ m := by
      by_contra n
      have : m < -1 := by exact_mod_cast not_le.mp n
      have : (m:ℝ) ≤ -2 := by exact_mod_cast (show m ≤ -2 by omega)
      nlinarith
    have : m ≤ 0 ∧ -1 ≤ m := by exact_mod_cast And.intro m1 m2
    rcases (show m = 0 ∨ m = -1 by omega) with rfl | rfl
    · left
      have : θ*s = 0 := by push_cast at hm; linarith
      change u*Circle.exp (θ*s) = u
      rw [this,Circle.exp_zero,mul_one]
    · right
      have : θ*s = θ := by push_cast at hm; linarith
      change u*Circle.exp (θ*s) = v
      rw [this,uv]
  · refine eq_univ_of_forall fun w => ?_
    obtain ⟨ω,w0,w1,hw⟩ := angle (u⁻¹*w)
    have uw : u*Circle.exp ω = w := by rw [hw,mul_inv_cancel_left]
    rcases le_total ω θ with h | h
    · refine Or.inl ⟨⟨ω/θ,by positivity,(div_le_one pos).mpr h⟩,?_⟩
      change u*Circle.exp (θ*(ω/θ)) = w
      rw [mul_div_cancel₀ _ pos.ne',uw]
    · have n : 0 < 2*Real.pi-θ := by linarith
      refine Or.inr ⟨⟨(2*Real.pi-ω)/(2*Real.pi-θ),div_nonneg (by linarith) n.le,
        (div_le_one n).mpr (by linarith)⟩,?_⟩
      change u*Circle.exp ((θ-2*Real.pi)*((2*Real.pi-ω)/(2*Real.pi-θ))) = w
      rw [show (θ-2*Real.pi)*((2*Real.pi-ω)/(2*Real.pi-θ)) = ω-2*Real.pi by field_simp; ring,
        show Circle.exp (ω-2*Real.pi) = Circle.exp ω from
          Circle.exp_eq_exp.mpr ⟨-1,by push_cast; ring⟩,uw]

/-- Two points cut a loop into two arcs. -/
theorem Loop.split {C : Set X} (h : Loop C) {p q : X} (hp : p ∈ C) (hq : q ∈ C) (ne : p ≠ q) :
    ∃ A B, Arc A p q ∧ Arc B p q ∧ A ∩ B ⊆ {p,q} ∧ A ∪ B = C := by
  obtain ⟨f,hf,i,rfl⟩ := h.map
  obtain ⟨u,rfl⟩ := hp
  obtain ⟨v,rfl⟩ := hq
  obtain ⟨A,B,a,b,m,c⟩ := circle_arcs (fun h => ne (congrArg f h) : u ≠ v)
  refine ⟨f '' A,f '' B,a.image hf i.injOn,b.image hf i.injOn,?_,?_⟩
  · rw [← image_inter i]
    rintro _ ⟨x,hx,rfl⟩
    exact (m hx).imp (congrArg f) (congrArg f)
  · rw [← image_union,c,image_univ]

end
end Kinsey.TopologyOfSurfaces.Chapter10.Tiling
