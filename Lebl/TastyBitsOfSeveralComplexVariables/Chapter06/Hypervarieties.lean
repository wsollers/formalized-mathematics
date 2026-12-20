import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Dimension

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Function Chapter01
open scoped Topology
variable {n k : ℕ} {U X : Set (Space (n+1))} {p : Space (n+1)}

lemma from_axis_graph (h : p042_l43 X p) : GraphAt X p n := by
  obtain ⟨m,i,g,V,W,o,w,a,b,d,s,e⟩ := h
  let j := i.succAboveEmb
  let L (x : Space n) : Space (n+1) := Fin.insertNth (α := fun _ => ℂ) i (p i) x
  have ld : Differentiable ℂ L := differentiable_pi.mpr fun l => by
    by_cases t : l = i
    · simp [t,L]
    obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq t
    simp [L]; fun_prop
  have rep (z : Space (n+1)) (t : ℂ) :
      update (L (axes j z)) i t = update z i t := by
    funext l
    by_cases u : l = i
    · simp [u]
    obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq u
    simp [update_of_ne (i.succAbove_ne r),L,axes,j,Fin.succAboveEmb]
  have lp : L (axes j p) = p := by
    funext l
    by_cases u : l = i
    · simp [u,L]
    simpa [update_of_ne u] using congrFun (rep p (p i)) l
  have t : ∀ᶠ x in 𝓝 (axes j p), L x ∈ V :=
    ld.continuous.continuousAt.eventually (o.eventually_mem (by rw [lp]; exact a))
  let G (x : Space n) := update (L x) i (g (L x))
  refine ⟨m,j,G,?_,?_⟩
  · filter_upwards [t] with x hx
    refine ⟨differentiableAt_pi.mpr ?_,(e _ hx _ (s hx)).mpr rfl,?_⟩
    · intro l
      by_cases u : l = i
      · simp only [G,u,update_self]
        exact ((joint o d).differentiableAt (o.mem_nhds hx)).comp _ (ld _)
      · simp only [G,update_of_ne u]; exact (differentiable_pi.mp ld l) _
    · funext r
      change update (L x) i _ (i.succAbove r) = x r
      rw [update_of_ne (i.succAbove_ne r)]
      exact Fin.insertNth_apply_succAbove _ _ _ _
  · filter_upwards [(axes j).continuous.continuousAt.eventually t,
      (continuous_apply i).continuousAt.eventually (w.eventually_mem b)] with z hz hzi
    intro zX
    have u := (e _ hz _ hzi).mp (by rw [rep,update_eq_self]; exact zX)
    unfold G
    rw [← u,rep,update_eq_self]

theorem theorem_6_5_9 (u : Chapter00.Domain U) {f : Space (n+1) → ℂ}
    (d : DifferentiableOn ℂ f U) :
    let Z := {x ∈ U | f x = 0}
    Subvariety U Z ∧ IsOpen {z : Z | z.val ∈ Reg Z} ∧ Z ⊆ closure (Reg Z) ∧
      (Z = ∅ ∨ (Z.Nonempty ∧ p186_l44 Z n) ∨ Z = U) := by
  intro Z
  refine ⟨single_eqn u.1 (fun _ h => h.1) f d (fun x m => and_iff_right m),p185_l19 _,?_⟩
  by_cases h : EqOn f 0 U
  · have e : Z = U := Set.ext fun x => ⟨fun m => m.1,fun m => ⟨m,h m⟩⟩
    refine ⟨?_,Or.inr (Or.inr e)⟩
    rw [e]
    intro p m
    exact subset_closure ⟨n+1,m,Embedding.refl _,id,
      (u.1.eventually_mem m).mono fun _ b => ⟨differentiableAt_id,b,rfl⟩,
      Eventually.of_forall fun _ _ => rfl⟩
  have t : Z ⊆ closure {q | GraphAt Z q n} :=
    (theorem_1_6_2 u (of_joint u.1 d) h).2.trans (closure_mono fun _ a => from_axis_graph a)
  refine ⟨t.trans (closure_mono fun _ a => ⟨n,a⟩),?_⟩
  rcases Z.eq_empty_or_nonempty with e|a
  · exact Or.inl e
  refine Or.inr (Or.inl ⟨a,?_⟩)
  rintro p ⟨k,b⟩
  obtain ⟨q,l,r⟩ := mem_closure_iff_nhds.mp (t b.1) _ (p185_l17 b)
  exact (exercise_6_5_6 (l r.1) r) ▸ b
abbrev HypersurfaceTrichotomy := @theorem_6_5_9

theorem lemma_6_5_10_empty (n : ℕ) :
    Subvariety univ (∅ : Set (Space n)) ∧ ¬ (Reg (∅ : Set (Space n))).Nonempty := by
  refine ⟨(example_6_5_2 n).2.2,?_⟩
  rintro ⟨_,_,a⟩
  exact a.1
abbrev EmptyHasNoRegularPoint := lemma_6_5_10_empty

def p188_l04 (U X : Set (Space (n+1))) := Subvariety U X ∧ p186_l44 X n
abbrev Hypervariety := @p188_l04

theorem exercise_6_6_3_smooth {f : Space (n+1) → ℂ}
    (o : IsOpen U) (m : p ∈ U) (d : Chapter04.ReducedEquation U X f) :
    VanishingIdeal p X = Ideal.span {germ p f ((o.eventually_mem m).mono
      fun _ t => d.1.differentiableAt (o.mem_nhds t))} := by
  apply le_antisymm
  · intro a ha
    obtain ⟨g,t,rfl⟩ := represent a
    obtain ⟨V,v,b,c⟩ := _root_.mem_nhds_iff.mp ((o.eventually_mem m).and (t.and (mem_van.mp ha)))
    obtain ⟨r,s,e⟩ := Chapter04.divide_reduced b
      (show DifferentiableOn ℂ g V from fun _ h => (v h).2.1.differentiableWithinAt)
      (fun _ h => (v h).2.2) (Chapter04.restrict_equation d fun _ h => (v h).1)
    exact Ideal.mem_span_singleton.mpr ⟨germ p r ((b.eventually_mem c).mono
      fun _ h => s.differentiableAt (b.mem_nhds h)),
      Subtype.ext (e.eventuallyEq_of_mem (b.mem_nhds c)).germ_eq⟩
  · exact Ideal.span_le.mpr (singleton_subset_iff.mpr
      (mem_van.mpr ((o.eventually_mem m).mono fun _ h => (d.2.1 _ h).mpr)))
abbrev SmoothHypersurfacePrincipal := @exercise_6_6_3_smooth

theorem example_6_6_4 :
    let Z := {z : Space 2 | z 1 ^ 2 = z 0}
    p185_l12 Z 1 ∧ Sing Z = ∅ ∧ (0 : Space 2) ∈ Z ∧
      ∀ t : ℂ, t ^ 2 = 0 ↔ t = 0 := by
  intro Z
  let i : Fin 1 ↪ Fin 2 := ⟨fun _ => 1,fun _ _ _ => Subsingleton.elim _ _⟩
  let g : Space 1 → Space 2 := fun z => ![z 0 ^ 2,z 0]
  have d : Differentiable ℂ g := differentiable_pi.mpr fun j => by
    fin_cases j <;> simp [g] <;> fun_prop
  have h : p185_l12 Z 1 := by
    intro z m
    refine ⟨m,i,g,Eventually.of_forall (fun _ => ⟨d _,rfl,?_⟩),Eventually.of_forall ?_⟩
    · funext j; fin_cases j; rfl
    · intro x hx; funext j; fin_cases j
      · exact hx
      · rfl
  exact ⟨h,eq_empty_of_forall_notMem fun z m => m.2 ⟨1,h _ m.1⟩,by simp [Z],by simp⟩
abbrev SmoothRamification := example_6_6_4

lemma collisions (h : p186_l44 X n)
    (c : ∀ i : Fin (n+1), ∃ A B : ℂ → Space (n+1),
      Tendsto A (𝓝 0) (𝓝 p) ∧ Tendsto B (𝓝 0) (𝓝 p) ∧
      (∀ t, A t ∈ X ∧ B t ∈ X ∧ ∀ j, j ≠ i → A t j = B t j) ∧
      ∀ t, t ≠ 0 → A t ≠ B t) : p ∉ Reg X := by
  intro r
  obtain ⟨_,e,g,_,a⟩ := h p r
  have u : ¬ Surjective e := by
    intro s
    have bad := Fintype.card_le_of_surjective e s
    simp at bad
  obtain ⟨i,m⟩ := not_forall.mp u
  obtain ⟨A,B,l,t,x,d⟩ := c i
  obtain ⟨z,j,b,q⟩ := ((eventually_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ) (a := 0)).and
    (((l.eventually a).and (t.eventually a)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨a₁,a₂,f⟩ := x z
  have w : axes e (A z) = axes e (B z) := funext fun j => f _ (fun he => m ⟨j,he⟩)
  exact d z j ((b a₁).symm.trans ((congrArg g w).trans (q a₂)))

def quad (S : Finset (Fin (n+1))) (z : Space (n+1)) := ∑ j ∈ S, z j ^ 2

lemma quad_slice {S : Finset (Fin (n+1))} {i : Fin (n+1)} (hi : i ∈ S)
    (z : Space (n+1)) (t : ℂ) :
    quad S (update z i t) = t ^ 2 + quad (S.erase i) z := by
  unfold quad
  rw [← Finset.add_sum_erase _ _ hi,update_self]
  exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1])

theorem exercise_6_6_8_quadric (S : Finset (Fin (n+1))) (hs : 1 < S.card) :
    let Z := {z | quad S z = 0}
    p188_l04 univ Z ∧ Sing Z = {z | ∀ i ∈ S, z i = 0} := by
  intro Z
  have d : DifferentiableOn ℂ (quad S) univ := by unfold quad; fun_prop
  have ex (i : Fin (n+1)) (hi : i ∈ S) : ¬ EqOn (quad S) 0 univ := by
    intro t
    have q := t (mem_univ (update (0 : Space (n+1)) i 1))
    rw [quad_slice hi] at q
    simp [quad] at q
  obtain ⟨i,hi,_⟩ := Finset.exists_mem_ne hs 0
  have pure : p186_l44 Z n := by
    have q := (theorem_6_5_9 ⟨isOpen_univ,isConnected_univ⟩ d).2.2.2
    rw [show {x ∈ univ | quad S x = 0} = Z by simp [Z]] at q
    rcases q with e | ⟨_,a⟩ | e
    · have m : (0 : Space (n+1)) ∈ Z := by simp [Z,quad]
      exact False.elim (by simp [e] at m)
    · exact a
    · exact False.elim (ex i hi fun x m => show x ∈ Z from e.symm ▸ m)
  refine ⟨⟨single_eqn isOpen_univ (subset_univ _) _ d (fun _ _ => Iff.rfl),pure⟩,?_⟩
  ext z
  constructor
  · rintro ⟨m,b⟩ j hj
    by_contra h
    have a := of_joint isOpen_univ d
    apply b
    refine ⟨n,from_axis_graph (graph_of_auxiliary isOpen_univ a a (mem_univ z) m
      (fun _ _ => id) (fun _ _ => Iff.rfl) (i := j) ?_)⟩
    rw [(p015_l36 a (mem_univ z) j).1,show slice (quad S) z j =
      fun t => t ^ 2 + quad (S.erase j) z from funext (quad_slice hj z)]
    erw [(((hasDerivAt_id' (z j)).pow 2).add_const (quad (S.erase j) z)).deriv]
    simp [h]
  · intro hz
    have zero (T : Finset (Fin (n+1))) (s : T ⊆ S) : quad T z = 0 :=
      Finset.sum_eq_zero (fun j m => by simp [hz j (s m)])
    refine ⟨zero S (by rfl),collisions pure ?_⟩
    intro j
    obtain ⟨l,hl,ne⟩ := Finset.exists_mem_ne hs j
    let y (t : ℂ) := if j ∈ S then update z l (Complex.I*t) else z
    let A (t : ℂ) := update (y t) j t
    let B (t : ℂ) := update (y t) j (-t)
    have a0 : y 0 = z := by simp [y,show update z l 0 = z by rw [← hz l hl,update_eq_self]]
    have cy : Continuous y := by
      by_cases hj : j ∈ S <;> simp [y,hj] <;> fun_prop
    have line (t u : ℂ) (e : u ^ 2 = t ^ 2) : update (y t) j u ∈ Z := by
      change quad S _ = 0
      by_cases hj : j ∈ S
      · rw [quad_slice hj,show y t = update z l (Complex.I*t) by simp [y,hj],
          quad_slice (Finset.mem_erase.mpr ⟨ne,hl⟩),zero _ ((Finset.erase_subset _ _).trans
            (Finset.erase_subset _ _)),mul_pow,Complex.I_sq,e]
        ring
      · simp only [y,hj,if_false]
        exact Finset.sum_eq_zero fun r hr => by
          rw [update_of_ne (show r ≠ j by rintro rfl; contradiction),hz r hr]; simp
    -- Inactive axes may have a nonzero centre.
    by_cases hj : j ∈ S
    · have ca : Continuous A := by unfold A; fun_prop
      have cb : Continuous B := by unfold B; fun_prop
      have z0 : update z j 0 = z := by rw [← hz j hj,update_eq_self]
      refine ⟨A,B,by simpa [A,a0,z0] using (ca.tendsto 0),
        by simpa [B,a0,z0] using (cb.tendsto 0),fun t => ⟨line t t rfl,
          line t (-t) (by ring),fun r h => by simp [A,B,update_of_ne h]⟩,?_⟩
      intro t ht eq
      have v : t = -t := by simpa [A,B] using congrFun eq j
      exact ht (by linear_combination (norm := ring) v / 2)
    · let L (t : ℂ) := update z j (z j + t)
      have c : Continuous L := by unfold L; fun_prop
      refine ⟨L,fun _ => z,by simpa [L] using c.tendsto 0,tendsto_const_nhds,fun t =>
        ⟨?_,zero S (by rfl),fun r h => by simp [L,update_of_ne h]⟩,?_⟩
      · exact Finset.sum_eq_zero fun r hr => by
          simp [L,update_of_ne (show r ≠ j by rintro rfl; contradiction),hz r hr]
      · intro t ht eq; exact ht (by simpa [L] using congrFun eq j)
abbrev QuadraticSingularPlane := @exercise_6_6_8_quadric

theorem exercise_6_6_8_a (hn : 1 ≤ n) :
    let Z := {z : Space (n+1) | ∑ i, z i ^ 2 = 0}
    p188_l04 univ Z ∧ Sing Z = {0} := by
  have h := exercise_6_6_8_quadric (n := n) Finset.univ (by simp; omega)
  refine ⟨h.1,h.2.trans ?_⟩
  ext z; simp [funext_iff]
abbrev IsolatedOrdinaryDoublePoint := @exercise_6_6_8_a

theorem exercise_6_6_8_b (hk : k + 2 ≤ n + 1) :
    ∃ X : Set (Space (n+1)), p188_l04 univ X ∧ Subvariety univ (Sing X) ∧ p186_l39 (Sing X) k := by
  let S := Finset.univ.filter (fun i : Fin (n+1) => k ≤ i.val)
  have hs : 1 < S.card := by
    refine Finset.one_lt_card.mpr ⟨⟨k,by omega⟩,by simp [S],⟨k+1,by omega⟩,
      by simp [S],fun h => ?_⟩
    have := congrArg Fin.val h; simp at this
  obtain ⟨h,e⟩ := exercise_6_6_8_quadric S hs
  refine ⟨_,h,?_⟩
  rw [e]
  let P := {z : Space (n+1) | ∀ i ∈ S, z i = 0}
  let i : Fin k ↪ Fin (n+1) := ⟨fun j => ⟨j.val,by omega⟩,fun _ _ u => Fin.ext (congrArg (Fin.val (n := n+1)) u)⟩
  let G (z : Space k) : Space (n+1) := fun j => if a : j.val < k then z ⟨j.val,a⟩ else 0
  have d : Differentiable ℂ G := differentiable_pi.mpr fun j => by
    by_cases a : j.val < k <;> simp [G,a] <;> fun_prop
  have graph (p) (m : p ∈ P) : GraphAt P p k := by
    refine ⟨m,i,G,Eventually.of_forall (fun z => ⟨d _,?_,?_⟩),Eventually.of_forall ?_⟩
    · intro j hj; simp [G,not_lt.mpr (Finset.mem_filter.mp hj).2]
    · funext j; simp [axes,i,G,j.isLt]
    · intro z hz; funext j
      by_cases a : j.val < k
      · simp [G,a,axes,i]
      · simp [G,a,hz j (by simp [S,le_of_not_gt a])]
  refine ⟨eqns isOpen_univ (subset_univ _) (fun j : ↥S => fun z : Space (n+1) =>
    z j.val) (fun j => by fun_prop) (by simp),⟨0,graph 0 (by simp [P])⟩,?_⟩
  rintro l ⟨z,t⟩
  exact chart_dimension_le t (graph _ t.1)
abbrev PrescribedSingularDimension := @exercise_6_6_8_b

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
