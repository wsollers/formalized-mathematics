import Kinsey.TopologyOfSurfaces.Chapter09.Invariance
import Kinsey.TopologyOfSurfaces.Chapter09.Loops
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-! Paths as singular one-chains, modulo boundaries of singular triangles. -/

namespace Kinsey.TopologyOfSurfaces.Chapter09.SingularPaths
open AlgebraicTopology CategoryTheory CategoryTheory.Limits Simplicial unitInterval Set
noncomputable section
variable {X : Type} [TopologicalSpace X] {x y z : X} {n : ℕ}

/-- The standard simplex with `n+1` corners. -/
abbrev Simp (n : ℕ) := stdSimplex ℝ (Fin (n+1))
abbrev corner {n : ℕ} (i : Fin (n+1)) : Simp n := stdSimplex.vertex i
abbrev cells (X : Type) [TopologicalSpace X] : SSet.{0} := TopCat.toSSet.obj (TopCat.of X)
abbrev chains (X : Type) [TopologicalSpace X] : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (cells X).chainComplex integers
/-- One-chains modulo boundaries of two-chains. -/
abbrev Reduced (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ := (chains X).opcycles 1

def cell (f : C(Simp n,X)) : cells X _⦋n⦌ := (TopCat.toSSetObjEquiv (TopCat.of X) _).symm f
def read (s : cells X _⦋n⦌) : C(Simp n,X) := TopCat.toSSetObjEquiv (TopCat.of X) _ s
lemma cell_read (s : cells X _⦋n⦌) : cell (read s) = s := Equiv.symm_apply_apply _ _

def pick (i : Fin (n+2)) : C(Simp n,Simp (n+1)) :=
  ⟨stdSimplex.map i.succAbove,stdSimplex.continuous_map _⟩
lemma cell_face (f : C(Simp (n+1),X)) (i : Fin (n+2)) :
    (cells X).δ i (cell f) = cell (f.comp (pick i)) := rfl
lemma pick_corner (i : Fin (n+2)) (j : Fin (n+1)) : pick i (corner j) = corner (i.succAbove j) :=
  stdSimplex.map_vertex _ _

/-- The chain consisting of one singular simplex. -/
def one (f : C(Simp n,X)) : (chains X).X n := ((cells X).ιChainComplex (R := integers) (cell f)).hom (1 : ℤ)
def mark (f : C(Simp 1,X)) : Reduced X := ((chains X).pOpcycles 1).hom (one f)

lemma from_one {M : ModuleCat.{0} ℤ} {g h : integers ⟶ M} (e : g.hom (1 : ℤ) = h.hom (1 : ℤ)) :
    g = h := ModuleCat.hom_ext (LinearMap.ext_ring e)

lemma chains_ext {M : ModuleCat.{0} ℤ} {g h : (chains X).X n ⟶ M}
    (e : ∀ f : C(Simp n,X), g.hom (one f) = h.hom (one f)) : g = h := by
  refine SSet.chainComplex_hom_ext fun s => from_one ?_
  have := e (read s)
  rw [one,cell_read] at this
  exact this

lemma reduced_ext {M : ModuleCat.{0} ℤ} {g h : Reduced X ⟶ M}
    (e : ∀ f : C(Simp 1,X), g.hom (mark f) = h.hom (mark f)) : g = h := by
  rw [← cancel_epi ((chains X).pOpcycles 1)]
  exact chains_ext e

lemma edge_sum (f : C(Simp (n+1),X)) : ((chains X).d (n+1) n).hom (one f) =
    ∑ i : Fin (n+2), ((-1 : ℤ)^(i : ℕ)) • one (f.comp (pick i)) := by
  have a := congrArg (fun g => g.hom (1 : ℤ)) ((cells X).ιChainComplex_d (R := integers) (cell f))
  refine Eq.trans a ?_
  simp only [ModuleCat.hom_sum,ModuleCat.hom_zsmul,LinearMap.sum_apply]
  rfl

lemma edge_one (f : C(Simp 1,X)) : ((chains X).d 1 0).hom (one f) =
    one (f.comp (pick 0)) - one (f.comp (pick 1)) := by
  rw [edge_sum,Fin.sum_univ_two]
  simp [sub_eq_add_neg]

lemma edge_two (f : C(Simp 2,X)) : ((chains X).d 2 1).hom (one f) =
    one (f.comp (pick 0)) - one (f.comp (pick 1)) + one (f.comp (pick 2)) := by
  rw [edge_sum,Fin.sum_univ_three]
  simp [sub_eq_add_neg]

/-- The three edges of a singular triangle. -/
lemma triangle (f : C(Simp 2,X)) :
    mark (f.comp (pick 2)) + mark (f.comp (pick 0)) = mark (f.comp (pick 1)) := by
  have a := congrArg (fun g => g.hom (one f)) ((chains X).d_pOpcycles 2 1)
  have b : ((chains X).pOpcycles 1).hom (((chains X).d 2 1).hom (one f)) = 0 := a
  rw [edge_two,map_add,map_sub] at b
  change mark _ - mark _ + mark _ = 0 at b
  rw [← sub_eq_zero,← b]
  abel

/-- A map out of chains is given by its values on singular simplices. -/
def send {M : ModuleCat.{0} ℤ} (g : C(Simp n,X) → M) : (chains X).X n ⟶ M :=
  Cofan.IsColimit.desc ((cells X).isColimitChainComplexXCofan integers n)
    fun s => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M (g (read s)))
lemma send_one {M : ModuleCat.{0} ℤ} (g : C(Simp n,X) → M) (f : C(Simp n,X)) :
    (send g).hom (one f) = g f := by
  have := congrArg (fun k => k.hom (1 : ℤ)) (Cofan.IsColimit.fac
    ((cells X).isColimitChainComplexXCofan integers n)
    (fun s => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M (g (read s)))) (cell f))
  refine Eq.trans (b := (LinearMap.toSpanSingleton ℤ M (g f)) (1 : ℤ)) this ?_
  exact @one_smul ℤ M _ M.isModule.toMulAction (g f)

/-- The position on a path as a barycentric coordinate. -/
def along : C(Simp 1,I) := ⟨stdSimplexHomeomorphUnitInterval,stdSimplexHomeomorphUnitInterval.continuous⟩
def arc (p : Path x y) : C(Simp 1,X) := p.toContinuousMap.comp along
lemma along_val (w : Simp 1) : (along w : ℝ) = w 1 := rfl
def trace (f : C(Simp 1,X)) : Path (f (corner 0)) (f (corner 1)) where
  toFun t := f (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun := f.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := congrArg f ((Homeomorph.symm_apply_eq _).2 stdSimplexHomeomorphUnitInterval_zero.symm)
  target' := congrArg f ((Homeomorph.symm_apply_eq _).2 stdSimplexHomeomorphUnitInterval_one.symm)
lemma arc_trace (f : C(Simp 1,X)) : arc (trace f) = f :=
  ContinuousMap.ext fun w => congrArg f (stdSimplexHomeomorphUnitInterval.symm_apply_apply w)
lemma trace_arc (p : Path x y) (t : I) : trace (arc p) t = p t :=
  congrArg p (stdSimplexHomeomorphUnitInterval.apply_symm_apply t)

/-- The affine function with given corner values. -/
def weigh (v : Fin (n+1) → I) : C(Simp n,I) where
  toFun w := ⟨∑ i, w i * v i,Finset.sum_nonneg fun i _ => mul_nonneg (w.2.1 i) (v i).2.1,by
    calc ∑ i, w i * (v i : ℝ) ≤ ∑ i, w i :=
          Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (w.2.1 i) (v i).2.2
      _ = 1 := w.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_finsetSum _ fun i _ => ?_) _
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

lemma weigh_pick (v : Fin (n+2) → I) (i : Fin (n+2)) :
    (weigh v).comp (pick i) = weigh (v ∘ i.succAbove) := by
  ext w
  change ∑ j, FunOnFinite.linearMap ℝ ℝ i.succAbove w j * (v j : ℝ) = ∑ j, w j * (v (i.succAbove j) : ℝ)
  simp only [FunOnFinite.linearMap_apply_apply,Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ i.succAbove]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.mp hk).2]

/-- The image of a straight segment in the square. -/
def line (F : C(I×I,X)) (a b c d : I) : C(Simp 1,X) := F.comp ((weigh ![a,b]).prodMk (weigh ![c,d]))

lemma line_triangle (F : C(I×I,X)) (a b c d e f : I) :
    mark (line F a b d e) + mark (line F b c e f) = mark (line F a c d f) := by
  have h := triangle (F.comp ((weigh ![a,b,c]).prodMk (weigh ![d,e,f])))
  have k (i : Fin 3) : (F.comp ((weigh ![a,b,c]).prodMk (weigh ![d,e,f]))).comp (pick i) =
      F.comp ((weigh (![a,b,c] ∘ i.succAbove)).prodMk (weigh (![d,e,f] ∘ i.succAbove))) := by
    rw [← weigh_pick,← weigh_pick]; rfl
  rw [k,k,k] at h
  have q (a b c : I) : ![a,b,c] ∘ (0 : Fin 3).succAbove = ![b,c] ∧
      ![a,b,c] ∘ (1 : Fin 3).succAbove = ![a,c] ∧ ![a,b,c] ∘ (2 : Fin 3).succAbove = ![a,b] := by
    refine ⟨?_,?_,?_⟩ <;> (funext i; fin_cases i <;> rfl)
  rw [(q a b c).1,(q a b c).2.1,(q a b c).2.2,(q d e f).1,(q d e f).2.1,(q d e f).2.2] at h
  exact h

lemma weigh_two (a b : I) (w : Simp 1) : (weigh ![a,b] w : ℝ) = w 0 * a + w 1 * b := by
  change ∑ i, w i * ((![a,b] i : I) : ℝ) = _
  rw [Fin.sum_univ_two]; rfl
lemma weigh_same (a : I) (w : Simp 1) : weigh ![a,a] w = a := by
  apply Subtype.ext
  rw [weigh_two,← add_mul,stdSimplex.add_eq_one,one_mul]
lemma weigh_full (w : Simp 1) : weigh ![0,1] w = along w := by
  apply Subtype.ext
  rw [weigh_two,along_val]; simp

lemma mark_const (x : X) : mark (ContinuousMap.const _ x) = 0 := by
  have h := line_triangle (ContinuousMap.const _ x) 0 0 0 0 0 0
  exact add_eq_left.mp h

theorem mark_homotopic {p q : Path x y} (h : p.Homotopic q) : mark (arc p) = mark (arc q) := by
  obtain ⟨H⟩ := h
  have a := line_triangle (H : C(I×I,X)) 0 0 1 0 1 1
  have b := line_triangle (H : C(I×I,X)) 0 1 1 0 0 1
  have e1 : line (H : C(I×I,X)) 0 0 0 1 = arc p := by
    ext w
    change H (weigh ![0,0] w,weigh ![0,1] w) = p (along w)
    rw [weigh_same,weigh_full]; exact H.apply_zero _
  have e2 : line (H : C(I×I,X)) 1 1 0 1 = arc q := by
    ext w
    change H (weigh ![1,1] w,weigh ![0,1] w) = q (along w)
    rw [weigh_same,weigh_full]; exact H.apply_one _
  have e3 : line (H : C(I×I,X)) 0 1 1 1 = ContinuousMap.const _ y := by
    ext w
    change H (_,weigh ![1,1] w) = y
    rw [weigh_same]; exact H.target _
  have e4 : line (H : C(I×I,X)) 0 1 0 0 = ContinuousMap.const _ x := by
    ext w
    change H (_,weigh ![0,0] w) = x
    rw [weigh_same]; exact H.source _
  rw [e1,e3,mark_const,add_zero] at a
  rw [e4,e2,mark_const,zero_add] at b
  exact a.trans b.symm

def middle : I := ⟨1/2,by constructor <;> norm_num⟩

theorem mark_trans (p : Path x y) (q : Path y z) :
    mark (arc (p.trans q)) = mark (arc p) + mark (arc q) := by
  let F : C(I×I,X) := (p.trans q).toContinuousMap.comp ⟨Prod.fst,continuous_fst⟩
  have h := line_triangle F 0 middle 1 0 0 0
  have e1 : line F 0 middle 0 0 = arc p := by
    ext w
    change (p.trans q) (weigh ![0,middle] w) = p (along w)
    have a : (weigh ![0,middle] w : ℝ) = w 1/2 := by
      rw [weigh_two]; simp [middle]; ring
    have le := stdSimplex.le_one w 1
    rw [Path.trans_apply,dif_pos (by rw [a]; linarith)]
    exact congrArg p (Subtype.ext (by change 2*(weigh ![0,middle] w : ℝ) = w 1; rw [a]; ring))
  have e2 : line F middle 1 0 0 = arc q := by
    ext w
    change (p.trans q) (weigh ![middle,1] w) = q (along w)
    have s := stdSimplex.add_eq_one w
    have a : (weigh ![middle,1] w : ℝ) = (1+w 1)/2 := by
      rw [weigh_two]; simp [middle]; linarith
    have ge := stdSimplex.zero_le w 1
    rcases ge.eq_or_lt with g | g
    · have t : weigh ![middle,1] w = middle := Subtype.ext (by rw [a,← g]; simp [middle])
      have u : along w = 0 := Subtype.ext (by rw [along_val,← g]; rfl)
      rw [t,u,q.source,Path.trans_apply,dif_pos (by simp [middle])]
      exact (congrArg p (Subtype.ext (by simp [middle]))).trans p.target
    · rw [Path.trans_apply,dif_neg (by rw [a]; linarith)]
      exact congrArg q (Subtype.ext (by change 2*(weigh ![middle,1] w : ℝ)-1 = w 1; rw [a]; ring))
  have e3 : line F 0 1 0 0 = arc (p.trans q) := by
    ext w
    change (p.trans q) (weigh ![0,1] w) = _
    rw [weigh_full]; rfl
  rw [e1,e2,e3] at h
  exact h.symm

lemma mark_back (p : Path x y) : mark (arc p.symm) = -mark (arc p) := by
  have h := mark_trans p p.symm
  rw [← mark_homotopic ⟨Path.Homotopy.reflTransSymm p⟩] at h
  have c : arc (Path.refl x) = ContinuousMap.const _ x := rfl
  rw [c,mark_const] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- The endpoints of a chain. -/
def ends : Reduced X ⟶ (chains X).X 0 := (chains X).fromOpcycles 1 0
def point (x : X) : (chains X).X 0 := one (ContinuousMap.const _ x)
lemma zero_cell (f : C(Simp 0,X)) : f = ContinuousMap.const _ (f (corner 0)) :=
  ContinuousMap.ext fun w => congrArg f (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) w _)
lemma ends_mark (f : C(Simp 1,X)) : ends.hom (mark f) = point (f (corner 1)) - point (f (corner 0)) := by
  have a := congrArg (fun g => g.hom (one f)) ((chains X).p_fromOpcycles 1 0)
  refine Eq.trans a ?_
  rw [edge_one,zero_cell (f.comp (pick 0)),zero_cell (f.comp (pick 1))]
  simp only [ContinuousMap.comp_apply,pick_corner]
  rfl

end
end Kinsey.TopologyOfSurfaces.Chapter09.SingularPaths
