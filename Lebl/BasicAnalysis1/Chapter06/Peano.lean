import Lebl.BasicAnalysis1.Chapter06.Picard
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Chapter02 Chapter04
open scoped Topology NNReal BoundedContinuousFunction

variable {a b c d e h y r M δ : ℝ} {F : Law} {I J : Set ℝ}

theorem compactSlopeSubsequence {u : ℕ → ℝ → ℝ} (i : IsCompact I) (j : IsCompact J)
    (p : 0 ≤ M) (m : ∀ n, MapsTo (u n) I J) (s : ∀ n, Chapter03.SlopeBound (u n) I M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, UC (u ∘ φ) f I ∧ MapsTo f I J := by
  classical
  letI : CompactSpace I := isCompact_iff_compactSpace.mp i
  let K : ℝ≥0 := ⟨M,p⟩
  have l (n) : LipschitzWith K (fun x : I => u n x) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x z
    change dist (u n x) (u n z) ≤ M*dist (x:ℝ) z
    rw [Real.dist_eq,Real.dist_eq]; exact s n _ x.property _ z.property
  let v (n) : I →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_,(l n).continuous⟩
  have k : IsCompact (closure (range v)) := by
    apply BoundedContinuousFunction.arzela_ascoli J j
    · rintro _ x ⟨n,rfl⟩
      exact m n x.property
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ K
    rintro ⟨_,n,rfl⟩
    exact l n
  obtain ⟨g,_,φ,t,w⟩ := k.tendsto_subseq (x := v) (fun n => subset_closure ⟨n,rfl⟩)
  let f := fun x => if hx : x ∈ I then g ⟨x,hx⟩ else 0
  have z : UC (u ∘ φ) f I := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    have q := Metric.tendstoUniformly_iff.mp
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp w) ε hε
    filter_upwards [q] with n hn x hx
    rw [show f x = g ⟨x,hx⟩ from dif_pos hx]
    exact hn ⟨x,hx⟩
  exact ⟨φ,t,f,z,fun x hx => j.isClosed.mem_of_tendsto (z.tendsto_at hx)
    (Eventually.of_forall fun n => m (φ n) hx)⟩

-- Move toward the initial time by δ, stopping at the initial time.
def retreat (c δ x : ℝ) := max (x-δ) (min c (x+δ))
theorem retreatBounds (p : 0 < δ) (x c : ℝ) :
    |retreat c δ x-c| ≤ max 0 (|x-c|-δ) ∧ |retreat c δ x-x| ≤ δ := by
  unfold retreat
  rw [abs_le,abs_le]
  have i := le_max_left 0 (|x-c|-δ)
  have j := le_max_right 0 (|x-c|-δ)
  have k := le_abs_self (x-c)
  have t := neg_le_abs (x-c)
  rcases le_total c (x+δ) with u|u
  · rw [min_eq_left u]
    rcases le_total (x-δ) c with w|w
    · rw [max_eq_right w]; constructor <;> constructor <;> linarith
    rw [max_eq_left w]; constructor <;> constructor <;> linarith
  rw [min_eq_right u,max_eq_right (by linarith : x-δ ≤ x+δ)]
  constructor <;> constructor <;> linarith

theorem delayApproximation (p : 0 < δ) (l : 0 < h) (bnd : M*h ≤ r) (v : 0 < M)
    (k : ContinuousOn F (win c h ×ˢ win y r))
    (w : ∀ z ∈ win c h ×ˢ win y r, |F z| ≤ M) :
    ∃ f, MapsTo f (win c h) (win y r) ∧ f c = y ∧ Chapter03.SlopeBound f (win c h) M ∧
      DerivativesOn f (along F (f ∘ retreat c δ)) (win c h) := by
  let A := win c h
  let D := win y r
  have o := winCenter c l.le
  have j : 0 ≤ r := (mul_nonneg v.le l.le).trans bnd
  have m : MapsTo (retreat c δ) A A := fun x hx => winIff.mpr
    ((retreatBounds p x c).1.trans (max_le l.le (by linarith [winIff.mp hx])))
  have t : Continuous (retreat c δ) := by unfold retreat; fun_prop
  let u : ℕ → ℝ → ℝ := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => y)
    (fun _ f => advance F c y (f ∘ retreat c δ))
  have z (n : ℕ) : u n c = y := by
    cases n with
    | zero => rfl
    | succ n => exact stepAnchor F c y (u n ∘ retreat c δ)
  have s (n : ℕ) : ContinuousOn (u n) A ∧ MapsTo (u n) A D ∧ Chapter03.SlopeBound (u n) A M := by
    induction n with
    | zero => exact ⟨continuousOn_const,fun _ _ => winCenter y j,
        fun x _ t _ => by simpa [u] using mul_nonneg v.le (abs_nonneg (x-t))⟩
    | succ n ih =>
      have a := stepD o k (ih.1.comp t.continuousOn m) (ih.2.1.comp m) (y := y)
      have b : Chapter03.SlopeBound (u (n+1)) A M := derivativeControl ordConnected_Icc a v.le
        (fun x hx => w _ ⟨hx,ih.2.1 (m hx)⟩)
      refine ⟨HasDerivWithinAt.continuousOn a,fun x hx => winIff.mpr ?_,b⟩
      have g := b x hx c o
      rw [z (n+1)] at g
      exact g.trans ((mul_le_mul_of_nonneg_left (winIff.mp hx) v.le).trans bnd)
  have d (n : ℕ) : DerivativesOn (u (n+1)) (along F (u n ∘ retreat c δ)) A :=
    stepD o k ((s n).1.comp t.continuousOn m) ((s n).2.1.comp m)
  have stable (n : ℕ) : EqOn (u (n+1)) (u n) (win c (min h (n*δ))) := by
    induction n with
    | zero =>
      intro x hx
      have e : x = c := by
        have q := (le_min_iff.mp (winIff.mp hx)).2
        simpa [sub_eq_zero] using q
      simp only [e,z]
    | succ n ih =>
      let B := win c (min h (((n+1:ℕ):ℝ)*δ))
      have sub : B ⊆ A := winSub _ (min_le_left ..)
      have q : MapsTo (retreat c δ) B (win c (min h (n*δ))) := by
        intro x hx
        have e := (le_min_iff.mp (winIff.mp hx)).2
        push_cast at e
        exact winIff.mpr (le_min (winIff.mp (m (sub hx)))
          ((retreatBounds p x c).1.trans (max_le (by positivity) (by linarith))))
      have e : DerivativesOn (fun x => u (n+2) x-u (n+1) x) (fun _ => 0) B := by
        intro x hx
        have b := ((d (n+1) x (sub hx)).sub (d n x (sub hx))).mono sub
        simpa only [along,Function.comp_apply,ih (q hx),sub_self] using! b
      intro x hx
      have i : c ∈ B := winCenter c (le_min l.le (by positivity))
      have a := proposition_4_2_6 ordConnected_Icc e hx i
      rw [z (n+2),z (n+1),sub_self] at a
      exact sub_eq_zero.mp a
  obtain ⟨n,hn⟩ := exists_nat_gt (h/δ)
  have e := stable n
  rw [min_eq_left ((div_lt_iff₀ p).mp hn).le] at e
  exact ⟨u n,(s n).2.1,z n,(s n).2.2,fun x hx =>
    (d n x hx).congr (fun _ i => (e i).symm) (e hx).symm⟩

theorem p251_l49 (i : c ∈ Ioo a b) (j : y ∈ Ioo d e)
    (k : ContinuousOn F (Icc a b ×ˢ Icc d e)) :
    ∃ h : ℝ, 0 < h ∧ win c h ⊆ Icc a b ∧ ∃ f, Solves F (win c h) (Icc d e) c y f := by
  obtain ⟨r,p,u,v⟩ := p247_l58 i j
  obtain ⟨M,l,m⟩ := exercise_6_3_2 k
  let h := GuaranteedRadius r M 0
  obtain ⟨q,g,z,_⟩ := p247_l66 p l (le_refl 0)
  have s := (winSub c g).trans u
  have sub : win c h ×ˢ win y r ⊆ Icc a b ×ˢ Icc d e := fun _ hx => ⟨s hx.1,v hx.2⟩
  choose f insideF atC slope deriv using fun n =>
    delayApproximation (recPos n) q z l (k.mono sub) (fun _ hz => m _ (sub hz))
  obtain ⟨φ,t,G,w,bG⟩ := compactSlopeSubsequence isCompact_Icc isCompact_Icc l.le insideF slope
  have alongLimit : UC (fun n => along F (f (φ n) ∘ retreat c (reciprocal (φ n))))
      (along F G) (win c h) := by
    have rlim : Lim (fun n => M*reciprocal (φ n)) 0 := by
      simpa [Function.comp_def] using (example_2_1_4.comp t.tendsto_atTop).const_mul M
    have uniform := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous k
    refine p229_l35.mpr fun ε he => ?_
    obtain ⟨δ,hδ,lδ⟩ := Metric.uniformContinuousOn_iff.mp uniform ε he
    obtain ⟨N,H⟩ := p229_l35.mp w _ (half_pos hδ)
    obtain ⟨K,T⟩ := eventually_atTop.mp (rlim.eventually (gt_mem_nhds (half_pos hδ)))
    refine ⟨max N K,fun n hn x hx => ?_⟩
    let a := retreat c (reciprocal (φ n)) x
    have b := retreatBounds (recPos (φ n)) x c
    have m : a ∈ win c h := winIff.mpr (b.1.trans (max_le q.le
      (by linarith [recPos (φ n),winIff.mp hx])))
    rw [← Real.dist_eq]
    apply lδ (x,f (φ n) a) (sub ⟨hx,insideF _ m⟩) (x,G x) (sub ⟨hx,bG hx⟩)
    rw [Prod.dist_eq,dist_self,Real.dist_eq]
    refine max_lt hδ ((abs_sub_le _ (f (φ n) x) _).trans_lt ?_)
    have y := (slope (φ n) a m x hx).trans (mul_le_mul_of_nonneg_left b.2 l.le)
    have o := H n ((le_max_left ..).trans hn) x hx
    simp only [Function.comp_apply] at o
    linarith [T n ((le_max_right ..).trans hn)]
  refine ⟨h,q,s,G,fun _ hx => v (bG hx),?_,
    passDeriv ordConnected_Icc (F := f ∘ φ) (fun n => deriv (φ n)) alongLimit (proposition_6_1_7 w)⟩
  exact tendsto_nhds_unique (w.tendsto_at (winCenter c q.le))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (atC (φ n)).symm))
abbrev PeanoLocalExistence := @p251_l49

end Lebl.BasicAnalysis1.Chapter06
