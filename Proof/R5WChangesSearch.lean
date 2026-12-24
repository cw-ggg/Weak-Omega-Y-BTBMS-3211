import R5WChangesRoute

/-! Least physical position in the intersection of a checked response path,
a frozen record graph and the selected part of the actual new table. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WChanges
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open OneY.PairPTO.ACA Second Function R5WInternal R5WDescent R5WRegister R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U E K S : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : Nat}
  (P : Setup C H n K S) {g : U} {u e : E}

theorem route_def (names : BareRun.Named H) (a t m y : Num V) :
    Def V {nat} (OnRoute R a t m y) := by
  have v : Term {nat} (nat (V := V)) := .inl rfl
  have less (p q : Num V) : Mem V p.val q.val ↔ p < q := by
    rw [← congrFun (congrFun R.less p) q]; exact (num_lt names _ _).symm
  have left := Raw.PR.id.left
  have right := Raw.PR.id.right
  obtain ⟨p,_,b⟩ := R5WHistory.reaches_pr left.left left.right right
  have h : Def V {nat} (fun i => i < t ∧ R5WHistory.Reaches R a m i) := by
    refine ((Def.mem v (Term.const t.val)).congr (fun i => less i t)).and ?_
    refine (test_def names (indexOf p) (a := fun _ => R.pair a m) (b := id) (Term.const _) v).congr ?_
    intro i
    rw [R.test,← show R.one = R.S R.zero from rfl,b]
    simp only [R.left_pair,R.right_pair,id_eq]
  rcases R.cases_num y with rfl|⟨q,rfl⟩
  · apply h.congr
    intro i
    refine ⟨fun f => ⟨f.1,f.2,fun q eq => ?_⟩,fun f => ⟨f.1,f.2.1⟩⟩
    have pos : R.zero < R.S q := by rw [R.z,R.s,R.M.lt_next_iff]; exact R.M.zero _
    exact (pos.ne eq).elim
  obtain ⟨d,_,l⟩ := R5WHistory.reaches_pr left.left right left.right
  have k : Def V {nat} (fun i => R5WHistory.Reaches R a i q) := by
    refine (test_def names (indexOf d) (a := fun _ => R.pair a q) (b := id) (Term.const _) v).congr ?_
    intro i
    rw [R.test,← show R.one = R.S R.zero from rfl,l]
    simp only [R.left_pair,R.right_pair,id_eq]
  apply (h.and (((Def.mem (Term.const q.val) v).congr (fun i => less q i)).and k)).congr
  intro i
  refine ⟨fun f => ⟨f.1.1,f.1.2,fun j eq => ?_⟩,fun f => ⟨⟨f.1,f.2.1⟩,f.2.2 q rfl⟩⟩
  obtain rfl := R.succ_injective eq
  exact f.2

/-- No restriction to standard histories or externally finite row domains. -/
theorem search (a t m y : Num V) (g : U) (e : E) (rel : Num V → Old V → Prop)
    (small : Def V (up {nat} old) (fun z => rel z.1 z.2))
    (start : OnRoute R a t m y m) (init : ∃ z, rel m z ∧ P.picked (view V g) e z) :
    ∃ i z, OnRoute R a t m y i ∧ rel i z ∧ P.picked (view V g) e z ∧
      ∀ j, j < i → OnRoute R a t m y j → ∀ w, rel j w → ¬P.picked (view V g) e w := by
  have pick : Def V (up {nat} old) (fun z : Num V × Old V => P.picked (view V g) e z.2) :=
    P.picked_def (known_view (Term.const g)) (e := fun _ => e) (x := Prod.snd)
      (Term.const _) (Term.snd _ _)
  obtain ⟨i,⟨path,z,h,mz⟩,minimal⟩ := leastNum H
    ((route_def R P.names a t m y).and ((small.and pick).ex (olds H))) ⟨m,start,init⟩
  exact ⟨i,z,path,h,mz,fun j l route w r s => minimal j
    (by rw [← congrFun (congrFun R.less j) i] at l;exact (num_lt P.names j i).mp l) ⟨route,w,r,s⟩⟩
end
end R5WChanges
