import R5ZCantorLiftFrontierNative
import R5ZTipOrder
/-! Local observations before checking the pending outer bound. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipStruct (Tree Pass resolveTrees)
open R5ZTipDepth (Machine limit)
open R5ZTipOrder (Same)
variable {α β : Type} {A : LiftRun α} {D : LiftRun β} {P : Machine α β}
  {x : α} {y : β} {l : List (Tree α)} {r : List (Tree β)}

abbrev Trees (α : Type) := List (Tree α)

noncomputable def callback (A : LiftRun α) (D : LiftRun β) (P : Machine α β) : R5ZTipStruct.Pass α β :=
  ⟨A.site.c.changeSmall D.site.c,limit A D P⟩

structure Trace (A : LiftRun α) (D : LiftRun β) (P : Machine α β)
    (x : α) (y : β) (l : Trees α) (r : Trees β) : Prop where
  read : P.read x = some l
  move : ∃ log, resolveTrees P.src P.dst (callback A D P) x (P.fuel x l) l = some (log,r)
  write : P.write r = some y
  stable : D.stable y = true

theorem traces (h : A.stable x = true) :
    limit A D P x = some y ↔ ∃ l r, Trace A D P x y l r := by
  rw [R5ZTipDepth.equation]
  constructor
  · intro e
    obtain ⟨u,g,v,a,b,c,d,_⟩ := R5ZTipDepth.stable_log h e
    exact ⟨u,v,a,⟨g,b⟩,c,d⟩
  rintro ⟨u,v,a,⟨g,b⟩,c,d⟩
  rw [R5ZTipDepth.step,step,if_pos h,Option.filter_eq_some_iff]
  exact ⟨Option.bind_eq_some_iff.mpr ⟨u,a,Option.bind_eq_some_iff.mpr ⟨(g,v),b,c⟩⟩,d⟩

theorem Trace.unique {k : Trees α} {t : Trees β} {z : β}
    (a : Trace A D P x y l r) (b : Trace A D P x z k t) : l = k ∧ r = t ∧ y = z := by
  obtain rfl := Option.some.inj (a.read.symm.trans b.read)
  obtain ⟨_,u⟩ := a.move
  obtain ⟨_,v⟩ := b.move
  obtain rfl := (Prod.mk.inj (Option.some.inj (u.symm.trans v))).2
  exact ⟨rfl,rfl,Option.some.inj (a.write.symm.trans b.write)⟩

variable [LinearOrder α] [LinearOrder β] {F : Face α} {G : Face β}
  {U : α → Prop} {V : β → Prop} {Q : Machine β α}

omit [LinearOrder β] in
theorem Trace.trial (j : R5ZTipDepth.Lift A D F.Fin) (k : R5ZTipDescent.Keeps A F)
    (o : R5ZTipDepth.Crown A F.Fin) (h : First (A.Level F 0) U x)
    (e : R5ZTipDescent.Entry F P x) (a : Trace A D P x y l r) : Trial A D P U x y :=
  (trial_iff j k o h e).mpr ((traces (level_zero.mp h.live).2).mpr ⟨l,r,a⟩)

theorem Paired.old (a : Paired A D F G P Q U V) (p : U x) (b : limit A D P x = some y) :
    ∃ l r, Trace A D P x y l r := (traces (level_zero.mp (a.left.mem p)).2).mp b

theorem Candidate.trace (h : First (A.Level F 0) U x) (a : Candidate A D F G P U x y) :
    ∃ l r, Trace A D P x y l r := (traces (level_zero.mp h.live).2).mp a.trial.sound

theorem swapOrder {u : α} {v : β} (h : Same (· < ·) (· < ·) x u y v) : u < x ↔ v < y := by
  have t : x < u ↔ y < v := h.1
  rw [←not_le,←not_le,le_iff_lt_or_eq,le_iff_lt_or_eq,t,h.2]
end R5Z.Cantor.Queries.LiftRun.Frontier
