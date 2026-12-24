import R5WLimitsRow

/-! Fusion by the immediate successor on the final fibre. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5WLimits
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest Fusion R5WDescent R5WChoose R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OneY.PairPTO.ACA.Second.Formula
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : ℕ} {M : Thin.Model true (n+1) V}
  {P : Setup C M.toHeadData n K S} {g : U} {A : Raw (Tests V)}

/-- The test has no old path premise. It is enough that a bounded formula
reads the individual entries. -/
def Falling (T : Fibre H K S) (a : Label H) :=
  letI := numOrder H
  ∃ d : Num V → Old V, Eval V {nat} old d ∧ (∀ i, T.member (d i) ∧ T.name (d i) = a) ∧
    StrictAnti (T.key ∘ d)

theorem falling {T : Fibre H K S} {a : Label H} {d : Num V → Old V}
    (adm : Admissible H d) (inside : ∀ i, T.member (d i) ∧ T.name (d i) = a)
    (drop : letI := numOrder H; StrictAnti (T.key ∘ d)) : Falling T a := by
  obtain ⟨_,r⟩ := adm
  exact ⟨d,r.eval (n := id) (.inl rfl),inside,drop⟩

def Sparse (M : Thin.Model true (n+1) V) {C : Events V E}
    (P : Setup C M.toHeadData n K S) (g : U) :=
  ∀ t, Nonempty (Set.Iio t) → (∀ i, i < t → ∃ j, i < j ∧ j < t) →
    ¬ Wide M.toHeadData C t → ∀ a, Falling (P.actual (view V g) t) a →
      OnSquares M (Edge (P.actual (view V g) t) a)

theorem fusion (run : P.run g) (m : Stamped C)
    (cuts : Cursors M.toHeadData (P.actual (view V g))) (edge : Sparse M P g)
    (b : E → Label M.toHeadData) (d : E → Num V → Old V) (w : R5WDescent.Readable C d) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    let W := view V g
    let T := P.actual W
    (∀ e, (∃ y, (T e).candidate P.D (b e) y) → (T e).leastBad P.D (b e) ∨
      ∃ a, P.kept W a e ∧ b e = ↑a) →
    Output P.D P.p P.A T b d → Limits M d := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) P.h
  let W := view V g
  let T := P.actual W
  intro _ _ ok out
  have law := rows run b d ok out
  apply (limits_iff P.names d).mpr
  intro t ne many oldRows v read
  by_cases wide : Wide H C t
  · obtain ⟨B,eq,⟨f⟩⟩ := wide
    have r : R5WDescent.Readable B (fun j => d j.val) := by
      unfold R5WDescent.Readable
      rw [eq]
      apply Eval.comp w (fun z : Set.Iio t × Num V => (z.1.val,z.2))
      rintro _ (rfl|⟨⟨l,hl⟩,rfl⟩)
      · exact Term.snd _ _
      obtain rfl : l = C.code := hl
      exact (show Term {fun j : Set.Iio t => C.code j.val} (fun j => C.code j.val) from .inl rfl).fst _
    obtain ⟨i,u⟩ := f.uniform M P.names r (fun n => ⟨_,read n⟩)
    have eq' : d i.val = v := funext fun n => graph_unique
      (d := fun g : Set.Iio t => d g.val) ⟨i,fun j l => congrFun (u j l) n⟩ (read n)
    exact eq' ▸ oldRows _ i.property
  obtain ⟨_,r⟩ := w.before H m t
  have ev : Eval V {nat} old v := r.graph.congr fun z =>
    ⟨fun q => graph_unique (read z.1) q,fun e => e ▸ read z.1⟩
  by_cases blank : ∀ i, v i = NatPlus.wObj H
  · obtain ⟨j,s⟩ := read ⊥
    obtain ⟨l,u⟩ := read (P.A.S ⊥)
    let k := max j l
    have eq : d k.val = v := by
      rcases law k.val with a|⟨a,_⟩
      · exact funext fun i => (a i).trans (blank i).symm
      have lt : (T k.val).key (d k.val (P.A.S ⊥)) < (T k.val).key (d k.val ⊥) := a (P.h.step _)
      dsimp only at s u
      rw [s k (le_max_left ..),u k (le_max_right ..),blank,blank] at lt
      exact (lt_irrefl _ lt).elim
    exact eq ▸ oldRows _ k.property
  push Not at blank
  obtain ⟨o,no⟩ := blank
  obtain ⟨start,s⟩ := read o
  have success (j : Set.Iio t) (l : start ≤ j) :=
    (law j.val).resolve_left (fun a => no ((s j l).symm.trans (a o)))
  have mem (i) : (T t).member (v i) := by
    obtain ⟨u,q⟩ := read i
    apply (P.inter run t ne _).mpr
    intro e l
    let k := max start (max u (⟨e,l⟩ : Set.Iio t))
    have hit := ((success k (le_max_left ..)).2.1 i).1
    dsimp only at q
    rw [q k (le_max_of_le_right (le_max_left ..))] at hit
    exact prior_pick M P run (show (⟨e,l⟩ : Set.Iio t) ≤ k from le_max_of_le_right (le_max_right ..)) _ hit
  have stable (i) : ∃ j : Set.Iio t, ∀ k : Set.Iio t, j ≤ k → start ≤ k ∧
      d k.val i = v i ∧ b k.val = (T t).name (v i) ∧
      (T k.val).key (d k.val i) = (T t).key (v i) := by
    obtain ⟨u,p⟩ := settles run cuts t ne many _ (mem i)
    obtain ⟨j,q⟩ := read i
    refine ⟨max start (max j u),fun k l => ?_⟩
    obtain ⟨a,r⟩ := max_le_iff.mp l
    obtain ⟨c,f⟩ := max_le_iff.mp r
    have label := ((success k a).2.1 i).2
    dsimp only at q
    rw [q k c] at label ⊢
    exact ⟨a,rfl,label.symm.trans (p k f).1,(p k f).2⟩
  have nm (i) : (T t).name (v i) = (T t).name (v ⊥) := by
    obtain ⟨j,r⟩ := stable i
    obtain ⟨k,p⟩ := stable ⊥
    exact (r (max j k) (le_max_left ..)).2.2.1.symm.trans (p _ (le_max_right ..)).2.2.1
  have drop : StrictAnti ((T t).key ∘ v) := by
    intro i j lt
    obtain ⟨k,p⟩ := stable i
    obtain ⟨l,q⟩ := stable j
    simp only [comp_apply]
    rw [← (p (max k l) (le_max_left ..)).2.2.2,← (q (max k l) (le_max_right ..)).2.2.2]
    exact (success _ (p _ (le_max_left ..)).1).1 lt
  apply recover P.names P.h (T t) ((T t).name (v ⊥)) v ev
    (edge t ne many wide _ ⟨v,ev,fun i => ⟨mem i,nm i⟩,drop⟩)
  intro i
  obtain ⟨j,p⟩ := stable i
  obtain ⟨k,q⟩ := stable (P.A.S i)
  refine ⟨⟨⟨mem _,nm _⟩,drop (P.h.step i)⟩,?_⟩
  rintro z ⟨⟨mz,nz⟩,lt⟩ diff
  obtain ⟨u,f⟩ := settles run cuts t ne many z mz
  let l := max (max j k) u
  have a : j ≤ l := le_max_of_le_left (le_max_left ..)
  have c : k ≤ l := le_max_of_le_left (le_max_right ..)
  obtain ⟨nz',kz⟩ := f l (le_max_right ..)
  obtain ⟨fall,_,all⟩ := success l (p l a).1
  obtain ⟨m',eq⟩ := all z ((P.inter run t ne _).mp mz _ l.property)
    (nz'.trans (nz.trans ((nm i).symm.trans (p l a).2.2.1.symm)))
  have im : i < m' := by
    rw [← (p l a).2.2.2,← kz,← eq] at lt
    exact fall.lt_iff_gt.mp lt
  have sm : P.A.S i ≤ m' := le_of_not_gt fun h => im.not_ge ((P.h.lt_succ _ _).mp h)
  have sm' : P.A.S i < m' := sm.lt_of_ne fun e => diff
    (eq.symm.trans (e ▸ (q l c).2.1))
  rw [← kz,← eq,← (q l c).2.2.2]
  exact fall sm'
end R5WLimits
