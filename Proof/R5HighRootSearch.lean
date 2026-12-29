import R5HighRootRow

/-! 只从单名成员式、两种比较式编译坏首项。所有量词均在旧部。 -/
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

structure Search (K r : ℕ) where
  member : Code K r
  less : Code K r
  priority : Code K r

namespace Search
variable (c : Search K r) {P : Inputs B.H} {F : Fibre B.H L S} {a : Label B.H}

structure Valid (J : Oracle K r B) (v : Env B) (P : Inputs B.H) (F : Fibre B.H L S)
    (a : Label B.H) : Prop where
  member : ∀ x, c.member.eval J (x ::: v) ↔ F.member x ∧ F.name x = a
  less : ∀ x y, c.less.eval J (x ::: y ::: v) ↔ F.key x < F.key y
  priority : ∀ x y, c.priority.eval J (x ::: y ::: v) ↔ P.p.rank x ≤ P.p.rank y

def atCell (g i y : ℕ) : Code K r :=
  (pureCode K r (Def.entry (slot_term g) (slot_term i) (slot_term y))).choose

theorem atCell_eval (g i y : ℕ) : (atCell g i y).eval J v ↔ Graph.Entry (part B.V) (v g) (v i) (v y) :=
  (pureCode K r (Def.entry (slot_term g) (slot_term i) (slot_term y))).choose_spec _ _

def first (i : ℕ) : Code K r := allNum (belongs 0 (i+1)).neg

theorem first_eval (P : Inputs B.H) (i : ℕ) {j : Num B.V} (e : v i = num B j) :
    (first i).eval J v ↔ j = P.A.zero := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) P.h
  rw [first,allNum_eval]
  have l (m) := not_congr (belongs_eval (J:=J) (v:=num B m ::: v) 0 (i+1))
  refine (forall_congr' l).trans ?_
  simp only [Hist.cons,e]
  change (∀ m, ¬m < j) ↔ j = ⊥
  exact ⟨fun h => le_antisymm (le_of_not_gt (h _)) bot_le,by rintro rfl; exact fun _ => not_lt_bot⟩

def after (i j : ℕ) : Code K r := .both (belongs i j)
  (allNum (implies (belongs 0 (j+1)) (belongs (i+1) 0).neg))

theorem after_eval (P : Inputs B.H) (i j : ℕ) {l m : Num B.V} (e : v i = num B l)
    (f : v j = num B m) : (after i j).eval J v ↔ P.A.S l = m := by
  letI := numOrder B.H
  simp only [after,R5HighBody.both_eval,belongs_eval,allNum_eval,implies_eval,Hist.cons,e,f]
  change (l < m ∧ ∀ x : Num B.V, x < m → ¬(belongs (i+1) 0).eval J (num B x ::: v)) ↔ _
  have t (x : Num B.V) : (belongs (i+1) 0).eval J (num B x ::: v) ↔ l < x := by
    rw [belongs_eval]; simp only [Hist.cons,e]; exact Iff.rfl
  simp only [t,not_lt]
  constructor
  · rintro ⟨h,p⟩
    exact le_antisymm (le_of_not_gt fun u => h.not_ge ((P.h.lt_succ l m).mp u))
      (le_of_not_gt fun u => (P.h.step l).not_ge (p _ u))
  rintro rfl
  exact ⟨P.h.step l,fun x => (P.h.lt_succ l x).mp⟩

/-- 取旧图 g，列首 x，内层依次为 s,r,k,j,g,x。 -/
def bad : Code K r := .ex (.both onDomain (.both
  (someNum (.both (first 0) (atCell 1 0 2))) (.both
  (allNum (allObj (implies (atCell 2 1 0) (reindex c.member (0 ::: (fun i => i+4))))))
  (allNum (allNum (implies (belongs 1 0) (allObj (allObj (implies (atCell 4 3 1)
    (implies (atCell 4 2 0) (reindex c.less (0 ::: 1 ::: (fun i => i+6)))))))))))))

variable {c} (h : c.Valid J v P F a)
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
    refine exists_congr fun g => and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
    · have f (i) := first_eval (J:=J) (v:=num B i ::: g ::: x ::: v) P 0 (j:=i) rfl
      simp only [f,exists_eq_left]
      exact Iff.rfl
    · refine forall_congr' fun i => forall_congr' fun y => imp_congr Iff.rfl (Iff.trans ?_ (h.member y))
      exact use_eval _ _ (by funext t; cases t <;> rfl)
    refine forall_congr' fun i => forall_congr' fun j => imp_congr Iff.rfl
      (forall_congr' fun y => forall_congr' fun z => imp_congr Iff.rfl
        (imp_congr Iff.rfl (Iff.trans ?_ (h.less z y))))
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
end Search
end
end R5HighRoot
