import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.GermWitness
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Segre

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01 Chapter03 LocalElimination
open scoped Topology

namespace SegreExtension
variable {n : ℕ} {X M U : Set (Space n)} {p q : Space n}

lemma polarization {ρ : Space n → ℝ} (h : p198_l20 U (U ∩ M) ρ) (m : p ∈ U) :
    ∃ W ∈ 𝓝 p, ∃ r, Chapter00.Domain W ∧ DifferentiableOn ℂ r (W ×ˢ p198_l25 W) ∧
      (∀ z ∈ W, (r (z,bar z) : ℂ).im = 0) ∧ (∀ z ∈ W, z ∈ M ↔ r (z,bar z) = 0) := by
  obtain ⟨u,a,eq,_⟩ := h
  obtain ⟨V,r,v,c,d,e,_⟩ := proposition_3_1_5 (f := Complex.ofRealCLM ∘ ρ) u
    fun x t => (Complex.ofRealCLM.analyticAt _).comp (a x t)
  have C : Continuous (fun z : Space n × Space n => (z.1,bar z.2)) :=
    continuous_fst.prodMk ((conjugation _).continuous.comp continuous_snd)
  obtain ⟨s,pos,t⟩ := Metric.mem_nhds_iff.mp
    (((u.1.prod u.1).eventually_mem ⟨m,m⟩).and
      ((C.tendsto (p,p)).eventually (v.1.eventually_mem (c m))))
  let W := ball p s
  have b {x y} (i : x ∈ W) (j : y ∈ W) := t (show (x,y) ∈ ball (p,p) s by
    rw [mem_ball,Prod.dist_eq]; exact max_lt i j)
  have sub : W ⊆ U := fun _ i => (b i i).1.1
  have diff : DifferentiableOn ℂ r (W ×ˢ p198_l25 W) := by
    apply d.differentiableOn.mono
    rintro ⟨x,y⟩ ⟨i,j⟩
    have k : (x,bar (bar y)) ∈ V := (b i j).2
    rwa [show bar (bar y) = y by funext l; simp [bar]] at k
  have val (x) (i : x ∈ W) : r (x,bar x) = ρ x := e (sub i)
  refine ⟨W,ball_mem_nhds _ pos,r,⟨isOpen_ball,isConnected_ball pos⟩,diff,
    fun x j => by simp [val x j],?_⟩
  intro x j
  rw [val x j,Complex.ofReal_eq_zero]
  have k := Set.ext_iff.mp eq x
  simpa [sub j] using k


lemma double_bar {k : ℕ} (x : Space k) : bar (bar x) = x := by funext i; simp [bar]

lemma irreducible {r : Space n × Space n → ℂ} (u : Chapter00.Domain U)
    (d : DifferentiableOn ℂ r (U ×ˢ p198_l25 U))
    (real : ∀ z ∈ U, (r (z,bar z)).im = 0)
    (level : ∀ z ∈ U, z ∈ M ↔ r (z,bar z) = 0)
    (m : q ∈ U) (a : EquationsAt q X) (member : q ∈ X)
    (irr : ¬ definition_6_7_1 X q) (inside : Below q X M) :
    ∃ Y, Subvariety U Y ∧ Y ⊆ M ∧ Below q X Y := by
  obtain ⟨V,s,o,i⟩ := _root_.mem_nhds_iff.mp ((u.1.eventually_mem m).and inside)
  obtain ⟨k,B,g,v,f,into,test⟩ := existence a member irr o i
  have c : MapsTo g B U := fun _ j => (s (into j).1).1
  have zero (x) (j : x ∈ B) := (level _ (c j)).mp ((s (into j).1).2 (into j).2)
  let G (w : Space k) := bar (g (bar w))
  have dg : DifferentiableOn ℂ G (p198_l25 B) := by
    refine differentiableOn_pi.mpr fun j w hw => ?_
    exact (reflect_diff (conjugation k) (by intro x; funext j; simp [conjugation]) (x := w)
      ((differentiableOn_pi.mp f j).differentiableAt (v.1.mem_nhds hw))).differentiableWithinAt
  obtain ⟨p,pB⟩ := v.2.nonempty
  have eq : EqOn (fun x : Space k × Space k => r (g x.1,G x.2)) (fun _ => 0)
      (B ×ˢ p198_l25 B) := by
    refine (diagonalForm k).unique
      ⟨v.1.prod (reflected_domain v).1,v.2.prod (reflected_domain v).2⟩
      (d.comp ((f.comp differentiableOn_fst (fun _ hx => hx.1)).prodMk
        (dg.comp differentiableOn_snd (fun _ hx => hx.2))) (fun _ hx =>
          ⟨c hx.1,reflect_mem (c hx.2)⟩)) (differentiableOn_const _) (a := p)
      ⟨pB,reflect_mem pB⟩ ?_
    filter_upwards [v.1.mem_nhds pB] with x hx
    change r (g x,G (bar x)) = 0
    simpa [G,double_bar] using zero x hx
  have cross : ∀ z ∈ g '' B, ∀ w ∈ g '' B, r (z,bar w) = 0 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    simpa [G,double_bar] using eq (show (x,bar y) ∈ B ×ˢ p198_l25 B from ⟨hx,reflect_mem hy⟩)
  obtain ⟨A,b,_,j⟩ := theorem_6_8_5_polar u d real c.image_subset cross
  let Y := polar U r (polar U r (g '' B))
  have small : Subvariety V (V ∩ Y) := by
    refine ⟨o,inter_subset_left,fun x h => changeSet (A.2.2 _ (s h).1) ?_⟩
    exact (o.eventually_mem h).mono fun _ l => (and_iff_right l).symm
  have t := test _ small (fun _ l => ⟨(into l).1,b ⟨_,l,rfl⟩⟩)
  exact ⟨Y,A,fun z h => (level z (j h).1).mpr (j h).2,t.mono fun _ l y => (l y).2⟩

lemma assemble (o : IsOpen U) (a : EquationsAt q X) (inside : Below q X M)
    (extend : ∀ Z, EquationsAt q Z → q ∈ Z → ¬ definition_6_7_1 Z q → Below q Z M →
      ∃ Y, Subvariety U Y ∧ Y ⊆ M ∧ Below q Z Y) :
    ∃ Y, Subvariety U Y ∧ Y ⊆ M ∧ Below q X Y := by
  obtain ⟨s,h,_⟩ := proposition_6_7_3 a
  have combine (t : Finset (Set (Space n))) (sub : t ⊆ s) :
      ∃ Y, Subvariety U Y ∧ Y ⊆ M ∧ ∀ Z ∈ t, Below q Z Y := by
    classical
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨∅,⟨o,empty_subset _,fun _ _ => LocalElimination.empty⟩,empty_subset _,by simp⟩
    | @insert Z t _ ih =>
      obtain ⟨T,b,v,k⟩ := ih ((Finset.subset_insert _ _).trans sub)
      have m := sub (Finset.mem_insert_self Z t)
      obtain ⟨e,i,n⟩ := h.1 Z m
      obtain ⟨S,c,w,l⟩ := extend Z e i n ((h.below m).trans inside)
      refine ⟨S ∪ T,⟨o,union_subset c.2.1 b.2.1,fun x j =>
        LocalElimination.union (c.2.2 x j) (b.2.2 x j)⟩,union_subset w v,?_⟩
      intro R j
      rcases Finset.mem_insert.mp j with rfl|r
      · exact l.mono fun _ y z => Or.inl (y z)
      exact (k _ r).mono fun _ y z => Or.inr (y z)
  obtain ⟨Y,b,v,k⟩ := combine s (Finset.Subset.refl s)
  refine ⟨Y,b,v,?_⟩
  filter_upwards [h.2,(eventually_all_finset s).mpr k] with z j l
  intro m
  obtain ⟨Z,i,t⟩ := j.mp m
  exact l Z i t

end SegreExtension

/-- Diederich–Fornæss. One neighborhood works for every center and
every contained germ, including reducible germs at singular points. -/
theorem theorem_6_8_5 {n : ℕ} {M : Set (Space n)}
    (analytic : ∀ z ∈ M, ∃ U ρ, z ∈ U ∧ p198_l20 U (U ∩ M) ρ)
    {p} (m : p ∈ M) :
    ∃ U ∈ 𝓝 p, IsOpen U ∧ ∀ q ∈ M ∩ U, ∀ X, EquationsAt q X → Below q X M →
      ∃ Y, Subvariety U Y ∧ U ∩ closure Y ⊆ Y ∧ Y ⊆ M ∧ Below q X Y := by
  obtain ⟨V,ρ,i,h⟩ := analytic p m
  obtain ⟨U,b,r,u,d,real,e⟩ := SegreExtension.polarization h i
  refine ⟨U,b,u.1,?_⟩
  intro q j X a sub
  obtain ⟨Y,c,s,t⟩ := SegreExtension.assemble u.1 a sub
    (fun _ => SegreExtension.irreducible u d real e j.2)
  exact ⟨Y,c,p183_l15 c,s,t⟩
abbrev UniformSegreExtension := @theorem_6_8_5


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
