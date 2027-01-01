import Kinsey.TopologyOfSurfaces.Chapter04.Subdivision
import Kinsey.TopologyOfSurfaces.Chapter04.StarCharts

/-! Barycentric subdivision as an operation on spaces. Triangles are glued along their labelled
sides and corners. Dividing every triangle into its six flags does not change the space, and when
each side has two ends and each triangle three sides the flags form a triangulation. The first
subdivision of any pattern has that property, so the second one is always a triangulation. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Function Set Topology
noncomputable section

namespace Bary

abbrev Tri := ↥(stdSimplex ℝ (Fin 3))

def vert (i : Fin 3) : Tri := ⟨Pi.single i 1,single_mem_stdSimplex ℝ i⟩

/-- The segment from corner `i` to corner `j`. -/
def span (i j : Fin 3) (t : unitInterval) : Tri :=
  ⟨fun k => (if k = i then 1-t.val else 0) + (if k = j then t.val else 0),
    fun k => add_nonneg (by split_ifs; exacts [sub_nonneg.mpr t.property.2,le_rfl])
      (by split_ifs; exacts [t.property.1,le_rfl]),
    by rw [Finset.sum_add_distrib]; simp⟩

/-- The point of the flag with corner `k` on the side opposite `i` whose weights at the corner,
the midpoint of the side and the center are `a 0`, `a 1` and `a 2`. -/
def place (k i : Fin 3) (h : k ≠ i) (a : Tri) : Tri :=
  ⟨fun j => (if j = k then a.val 0 else 0) + (if j = i then 0 else a.val 1/2) + a.val 2/3,
    fun j => by
      have := a.property.1 0; have := a.property.1 1; have := a.property.1 2
      dsimp only
      split_ifs <;> positivity,
    by
      have s := a.property.2
      rw [Fin.sum_univ_three] at s ⊢
      fin_cases k <;> fin_cases i <;> simp at h ⊢ <;> linarith⟩

def peak (j : Fin 3) (P : Tri) : ℝ := max 0 (P.val j - max (P.val (j+1)) (P.val (j+2)))
def ridge (j : Fin 3) (P : Tri) : ℝ := 2*max 0 (min (P.val (j+1)) (P.val (j+2)) - P.val j)
def depth (P : Tri) : ℝ := 3*min (P.val 0) (min (P.val 1) (P.val 2))

lemma place_peak {k i : Fin 3} (h : k ≠ i) (a : Tri) (j : Fin 3) :
    peak j (place k i h a) = if j = k then a.val 0 else 0 := by
  have := a.property.1 0; have := a.property.1 1; have := a.property.1 2
  fin_cases k <;> fin_cases i <;> first | exact absurd rfl h | skip
  all_goals
    fin_cases j <;> simp [peak,place] <;> (try simp only [max_def]) <;> (try split_ifs) <;>
      first | linarith | (left; linarith) | (right; linarith)

lemma place_ridge {k i : Fin 3} (h : k ≠ i) (a : Tri) (j : Fin 3) :
    ridge j (place k i h a) = if j = i then a.val 1 else 0 := by
  have := a.property.1 0; have := a.property.1 1; have := a.property.1 2
  fin_cases k <;> fin_cases i <;> first | exact absurd rfl h | skip
  all_goals
    fin_cases j <;> simp [ridge,place] <;> (try simp only [max_def,min_def]) <;> (try split_ifs) <;>
      first | linarith | (left; linarith) | (right; linarith)

lemma place_depth {k i : Fin 3} (h : k ≠ i) (a : Tri) : depth (place k i h a) = a.val 2 := by
  have := a.property.1 0; have := a.property.1 1; have := a.property.1 2
  fin_cases k <;> fin_cases i <;> first | exact absurd rfl h | skip
  all_goals
    simp [depth,place] <;> (try simp only [min_def]) <;> (try split_ifs) <;>
      linarith

lemma tri_ext {a b : Tri} (h0 : a.val 0 = b.val 0) (h1 : a.val 1 = b.val 1)
    (h2 : a.val 2 = b.val 2) : a = b := by
  refine Subtype.ext (funext fun j => ?_)
  fin_cases j
  exacts [h0,h1,h2]

lemma single_same {ι : Type*} [DecidableEq ι] {k k' : ι} {x y : ℝ}
    (h : ∀ j, (if j = k then x else 0) = if j = k' then y else 0) : x = y ∧ (x = 0 ∨ k = k') := by
  by_cases e : k = k'
  · subst e
    exact ⟨by simpa using h k,.inr rfl⟩
  · have a := h k
    have b := h k'
    rw [if_pos rfl,if_neg e] at a
    rw [if_neg (Ne.symm e),if_pos rfl] at b
    exact ⟨a.trans b,.inl a⟩

/-- A point lies in two flags of one triangle only on their common side or corner. -/
lemma place_same {k i k' i' : Fin 3} {h : k ≠ i} {h' : k' ≠ i'} {a b : Tri}
    (e : place k i h a = place k' i' h' b) :
    a = b ∧ (a.val 0 = 0 ∨ k = k') ∧ (a.val 1 = 0 ∨ i = i') := by
  have p : a.val 0 = b.val 0 ∧ (a.val 0 = 0 ∨ k = k') :=
    single_same fun j => by rw [← place_peak h a j,e,place_peak h' b j]
  have r : a.val 1 = b.val 1 ∧ (a.val 1 = 0 ∨ i = i') :=
    single_same fun j => by rw [← place_ridge h a j,e,place_ridge h' b j]
  have d : a.val 2 = b.val 2 := by rw [← place_depth h a,e,place_depth h' b]
  exact ⟨tri_ext p.1 r.1 d,p.2,r.2⟩

lemma place_onto (P : Tri) : ∃ k i h a, place k i h a = P := by
  have s := P.property.2
  have n := P.property.1
  rw [Fin.sum_univ_three] at s
  have key (k j i : Fin 3) (h : k ≠ i) (e : ∀ m, m = k ∨ m = j ∨ m = i) (kj : k ≠ j) (ji : j ≠ i)
      (s : P.val k + P.val j + P.val i = 1) (x : P.val j ≤ P.val k) (y : P.val i ≤ P.val j) :
      ∃ k i h a, place k i h a = P := by
    refine ⟨k,i,h,⟨![P.val k - P.val j,2*(P.val j - P.val i),3*P.val i],?_,?_⟩,?_⟩
    · intro m
      have := n i
      fin_cases m <;> simp <;> linarith
    · rw [Fin.sum_univ_three]
      simp
      linarith
    · refine Subtype.ext (funext fun m => ?_)
      rcases e m with rfl | rfl | rfl
      · simp [place,h]; try ring
      · simp [place,ji,kj.symm]; try ring
      · simp [place,h.symm]
  rcases le_total (P.val 0) (P.val 1) with a | a <;> rcases le_total (P.val 1) (P.val 2) with b | b <;>
    rcases le_total (P.val 0) (P.val 2) with c | c
  · exact key 2 1 0 (by decide) (by decide) (by decide) (by decide) (by linarith) b a
  · exact key 2 1 0 (by decide) (by decide) (by decide) (by decide) (by linarith) b a
  · exact key 1 2 0 (by decide) (by decide) (by decide) (by decide) (by linarith) b c
  · exact key 1 0 2 (by decide) (by decide) (by decide) (by decide) (by linarith) a c
  · exact key 2 0 1 (by decide) (by decide) (by decide) (by decide) (by linarith) c a
  · exact key 0 2 1 (by decide) (by decide) (by decide) (by decide) (by linarith) c b
  · exact key 0 1 2 (by decide) (by decide) (by decide) (by decide) (by linarith) a b
  · exact key 0 1 2 (by decide) (by decide) (by decide) (by decide) (by linarith) a b

lemma place_cont (k i : Fin 3) (h : k ≠ i) : Continuous (place k i h) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  have c (m : Fin 3) : Continuous fun a : Tri => a.val m := (continuous_apply m).comp continuous_subtype_val
  refine ((?_ : Continuous _).add ?_).add ((c 2).div_const _)
  · split_ifs
    exacts [c 0,continuous_const]
  · split_ifs
    exacts [continuous_const,(c 1).div_const _]

lemma span_peak {i c d : Fin 3} (hc : c ≠ i) (hd : d ≠ i) (cd : c ≠ d) (t : unitInterval) (j : Fin 3) :
    peak j (span c d t) =
      (if j = c then max 0 (1-2*t.val) else 0) + if j = d then max 0 (2*t.val-1) else 0 := by
  have := t.property.1; have := t.property.2
  fin_cases c <;> fin_cases d <;> first | exact absurd rfl cd | skip
  all_goals
    fin_cases j <;> simp [peak,span] <;> (try simp only [max_def]) <;> (try split_ifs) <;>
      first | linarith | (left; linarith)

lemma span_ridge {i c d : Fin 3} (hc : c ≠ i) (hd : d ≠ i) (cd : c ≠ d) (t : unitInterval) (j : Fin 3) :
    ridge j (span c d t) = if j = i then 2*min t.val (1-t.val) else 0 := by
  have := t.property.1; have := t.property.2
  fin_cases c <;> fin_cases d <;> fin_cases i <;>
    first | exact absurd rfl cd | exact absurd rfl hc | exact absurd rfl hd | skip
  all_goals
    fin_cases j <;> simp [ridge,span] <;> (try simp only [max_def,min_def]) <;> (try split_ifs) <;>
      first | linarith | (left; linarith) | (right; linarith) | grind

lemma span_depth {c d : Fin 3} (cd : c ≠ d) (t : unitInterval) : depth (span c d t) = 0 := by
  have := t.property.1; have := t.property.2
  fin_cases c <;> fin_cases d <;> first | exact absurd rfl cd | skip
  all_goals
    simp [depth,span] <;> (try simp only [min_def]) <;> (try split_ifs) <;>
      first | linarith | grind

/-- Comparing two glued spaces through a quotient map of their pieces. -/
theorem compare {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {r : A → A → Prop}
    {s : B → B → Prop} (q : A → B) (hq : IsQuotientMap q)
    (h1 : ∀ a a', r a a' → Quot.mk s (q a) = Quot.mk s (q a'))
    (h2 : ∀ a a', q a = q a' → Quot.mk r a = Quot.mk r a')
    (h3 : ∀ b b', s b b' → ∃ a a', q a = b ∧ q a' = b' ∧ Quot.mk r a = Quot.mk r a') :
    ∃ e : Quot r ≃ₜ Quot s, ∀ a, e (Quot.mk r a) = Quot.mk s (q a) := by
  have both : IsQuotientMap fun a => Quot.mk s (q a) := isQuotientMap_quot_mk.comp hq
  have back (b b') (h : Relation.EqvGen s b b') :
      ∀ a a', q a = b → q a' = b' → Quot.mk r a = Quot.mk r a' := by
    induction h with
    | rel b b' h =>
      intro a a' e e'
      obtain ⟨x,x',hx,hx',g⟩ := h3 _ _ h
      exact (h2 _ _ (e.trans hx.symm)).trans (g.trans (h2 _ _ (hx'.trans e'.symm)))
    | refl b => exact fun a a' e e' => h2 _ _ (e.trans e'.symm)
    | symm b b' _ ih => exact fun a a' e e' => (ih a' a e' e).symm
    | trans b c d _ _ ih ih' =>
      intro a a' e e'
      obtain ⟨m,hm⟩ := hq.surjective c
      exact (ih a m e hm).trans (ih' m a' hm e')
  let f : Quot r → Quot s := Quot.lift (fun a => Quot.mk s (q a)) h1
  have fc : Continuous f := continuous_quot_lift h1 both.continuous
  have same (a a') (h : Quot.mk s (q a) = Quot.mk s (q a')) : Quot.mk r a = Quot.mk r a' :=
    back (q a) (q a') (Quot.eqvGen_exact h) a a' rfl rfl
  let π : C(A,Quot s) := ⟨fun a => Quot.mk s (q a),both.continuous⟩
  have hπ : IsQuotientMap π := both
  let g : C(Quot s,Quot r) := hπ.lift ⟨Quot.mk r,continuous_quot_mk⟩ fun a a' h => same a a' h
  have gf (a) : g (Quot.mk s (q a)) = Quot.mk r a := by
    have h := hπ.lift_comp ⟨Quot.mk r,continuous_quot_mk⟩ fun a a' h => same a a' h
    exact DFunLike.congr_fun h a
  refine ⟨⟨⟨f,g,?_,?_⟩,fc,g.continuous⟩,fun a => rfl⟩
  · rintro ⟨a⟩
    exact gf a
  · intro y
    obtain ⟨a,rfl⟩ := both.surjective y
    rw [gf]

end Bary
end
end Kinsey.TopologyOfSurfaces.Chapter04
