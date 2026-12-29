import R5HighRootNumeric

/-! 只在同名成员上要求比较正确。检查轨迹的所有记录后再比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighRoot
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighBody R5HighCuts R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K r : ℕ} {J : Oracle K r B} {v : Env B}
  {L S : Type} [LinearOrder L]
local infixr:67 " ::: " => Hist.cons

namespace Search
variable (c : Search K r) {P : Inputs B.H} {F : Fibre B.H L S} {a : Label B.H}

structure Restricted (J : Oracle K r B) (v : Env B) (P : Inputs B.H) (F : Fibre B.H L S)
    (a : Label B.H) : Prop where
  member : ∀ x, c.member.eval J (x ::: v) ↔ F.member x ∧ F.name x = a
  less : ∀ x y, F.member x → F.member y → (c.less.eval J (x ::: y ::: v) ↔ F.key x < F.key y)
  priority : ∀ x y, F.member x → F.member y →
    (c.priority.eval J (x ::: y ::: v) ↔ P.p.rank x ≤ P.p.rank y)

namespace Restricted
variable {c} (h : c.Restricted J v P F a)
include h
theorem bad_eval (x : Obj B) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    c.bad.eval J (x ::: v) ↔ F.bad P.D a x := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) P.h
  have q : c.bad.eval J (x ::: v) ↔ ∃ g, Graph.OnDomain (part B.V) g (NatPlus.wObj B.H) ∧
      At B.H g ⊥ x ∧ (∀ j y, At B.H g j y → F.member y ∧ F.name y = a) ∧
      ∀ j k : Num B.V, j < k → ∀ y z, At B.H g j y → At B.H g k z → F.key z < F.key y := by
    simp only [bad,ex_eval,R5HighBody.both_eval,on_eval,someNum_eval,atCell_eval,allNum_eval,
      allObj_eval,implies_eval,belongs_eval]
    refine exists_congr fun g => and_congr Iff.rfl (and_congr ?_ (Iff.trans (and_congr ?_ Iff.rfl) (and_congr_right ?_)))
    · have f (i) := first_eval (J:=J) (v:=num B i ::: g ::: x ::: v) P 0 (j:=i) rfl
      simp only [f,exists_eq_left]
      exact Iff.rfl
    · refine forall_congr' fun i => forall_congr' fun y => imp_congr Iff.rfl (Iff.trans ?_ (h.member y))
      exact use_eval _ _ (by funext t; cases t <;> rfl)
    intro me
    refine forall_congr' fun i => forall_congr' fun j => imp_congr Iff.rfl
      (forall_congr' fun y => forall_congr' fun z => imp_congr_right fun u =>
        (imp_congr_right fun w => (Iff.trans ?_ (h.less z y (me _ _ w).1 (me _ _ u).1))))
    exact use_eval _ _ (by funext t; rcases t with _|_|t <;> rfl)
  rw [q]
  constructor
  · rintro ⟨g,onD,root,mem,strict⟩
    choose d atD uniq using fun i => onD.2 _ (NatPlus.mem B.H i)
    have rep : Represents B.H g d := ⟨onD,fun i y =>
      ⟨fun u => (uniq i y u).symm,fun e => e ▸ atD i⟩⟩
    exact ⟨d,⟨by rw [P.adm]; exact ⟨g,rep⟩,fun i => mem i _ (atD i),
      fun {i j} l => strict i j l _ _ (atD i) (atD j)⟩,(rep.2 _ _).mp root⟩
  rintro ⟨d,⟨ad,mem,strict⟩,rfl⟩
  rw [P.adm] at ad
  obtain ⟨g,onD,read⟩ := ad
  refine ⟨g,onD,(read _ _).mpr rfl,fun i y e => ?_,fun i j l y z u w => ?_⟩
  · rw [← (read _ _).mp e]; exact mem _
  rw [← (read _ _).mp u,← (read _ _).mp w];exact strict l

omit h in
theorem bad_mem {x : Obj B} :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    F.bad P.D a x → F.member x ∧ F.name x = a := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) P.h
  rintro ⟨d,t,rfl⟩
  exact t.2.1 _

theorem best_eval (y : Obj B) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    c.best.eval J (y ::: v) ↔ (greedy P.D P.p F a).root y := by
  simp only [best,R5HighBody.both_eval,allObj_eval,implies_eval,Atoms.skip_eval,h.bad_eval]
  refine and_congr_right fun my => forall_congr' fun z => imp_congr_right fun mz =>
    Iff.trans ?_ (h.priority y z (bad_mem my).1 (bad_mem mz).1)
  exact use_eval _ _ (by funext t;rcases t with _|_|t <;> rfl)

theorem under_eval (x y : Obj B) (m : F.member x) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    c.under.eval J (x ::: y ::: v) ↔ BelowBad P.D F a x y := by
  rw [under,R5HighBody.both_eval]
  refine Iff.trans (and_congr (Iff.trans ?_ (h.bad_eval y)) Iff.rfl)
    (and_congr_right fun b => Iff.trans ?_ (h.less y x (bad_mem b).1 m))
  · exact use_eval _ _ (by funext t;cases t <;> rfl)
  exact use_eval _ _ (by funext t;rcases t with _|_|t <;> rfl)

theorem step_eval (x y : Obj B) (m : F.member x) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    c.step.eval J (x ::: y ::: v) ↔ (greedy P.D P.p F a).step x y := by
  simp only [step,R5HighBody.both_eval,allObj_eval,implies_eval,h.under_eval x y m]
  refine and_congr_right fun my => forall_congr' fun z => imp_congr_ctx
    (Iff.trans ?_ (h.under_eval x z m)) fun mz =>
      Iff.trans ?_ (h.priority y z (bad_mem my.1).1 (bad_mem mz.1).1)
  all_goals exact use_eval _ _ (by funext t;rcases t with _|_|t <;> rfl)

theorem trail_eval (g : Obj B) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    c.trail.eval J (g ::: v) ↔ (greedy P.D P.p F a).Trail B.H P.A g := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) P.h
  have eq : c.trail.eval J (g ::: v) ↔ ∀ i y, At B.H g i y →
      (i = P.A.zero → (greedy P.D P.p F a).root y) ∧
      ∀ j, P.A.S j = i → ∃ x, At B.H g j x ∧ c.step.eval J (x ::: y ::: v) := by
    simp only [trail,allNum_eval,allObj_eval,implies_eval,entry_eval,R5HighBody.both_eval,
      ex_eval,atCell_eval]
    refine forall_congr' fun i => forall_congr' fun y => imp_congr Iff.rfl
      (and_congr (imp_congr (first_eval P 1 rfl) (Iff.trans ?_ (h.best_eval y))) ?_)
    · exact use_eval _ _ (by funext t; cases t <;> rfl)
    refine forall_congr' fun j => imp_congr (after_eval P 0 2 rfl rfl)
      (exists_congr fun x => and_congr Iff.rfl ?_)
    exact use_eval _ _ (by funext t;rcases t with _|_|t <;> rfl)
  rw [eq]
  constructor
  · intro t i y e
    refine ⟨(t i y e).1,fun j s => ?_⟩
    obtain ⟨x,p,q⟩ := (t i y e).2 j s
    refine ⟨x,p,(h.step_eval _ _ ?_).mp q⟩
    rcases P.h.pred j with rfl|⟨k,rfl⟩
    · exact (bad_mem ((t _ _ p).1 rfl).1).1
    obtain ⟨z,_,st⟩ := (t _ _ p).2 k rfl
    rw [step,R5HighBody.both_eval,under,R5HighBody.both_eval] at st
    exact (bad_mem ((h.bad_eval x).mp ((use_eval (v:=z ::: x ::: v) c.bad (1 ::: (fun i => i+2))
      (by funext t;cases t <;> rfl)).mp st.1.1))).1
  intro t i y e
  refine ⟨(t i y e).1,fun j s => ?_⟩
  obtain ⟨x,p,q⟩ := (t i y e).2 j s
  refine ⟨x,p,(h.step_eval _ _ ?_).mpr q⟩
  rcases P.h.pred j with rfl|⟨k,rfl⟩
  · exact (bad_mem ((t _ _ p).1 rfl).1).1
  obtain ⟨z,_,st⟩ := (t _ _ p).2 k rfl
  exact (bad_mem st.1.1).1

theorem reach_eval (n : Num B.V) (y : Obj B) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    c.reach.eval J (num B n ::: y ::: v) ↔ (greedy P.D P.p F a).Reach B.H P.A n y := by
  simp only [reach,ex_eval,R5HighBody.both_eval,atCell_eval]
  refine exists_congr fun g => and_congr (Iff.trans ?_ (h.trail_eval g)) Iff.rfl
  exact use_eval _ _ (by funext t;cases t <;> rfl)

theorem hit_eval (y : Obj B) : c.hit.eval J (y ::: v) ↔ P.hit F a y := by
  rw [hit,someNum_eval]
  exact exists_congr fun n => h.reach_eval n y

end Restricted
end Search
end
end R5HighRoot
