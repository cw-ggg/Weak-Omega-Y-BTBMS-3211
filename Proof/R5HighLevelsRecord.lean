import R5HighLevelsNum
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
namespace R5HighLevels
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighBody R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
local infixr:67 " ::: " => Hist.cons
variable {X S : Ty} {v : Layout X} {i j : Fn X N} {a b : Fn X A} {x y : Fn X U}
open R5WFreeze R5WKeys R5WPool R5WInternal

theorem load (h : At v x) (l : IsN v i) (g : At v y) :
    Read v (fun m t => Load m.R m.B.H (x m t) (i m t) (y m t)) := by
  obtain ⟨d,p⟩ := h
  obtain ⟨f,q⟩ := l
  obtain ⟨s,r⟩ := g
  intro K n
  refine ⟨R5HighActive.load d f s,fun m J t => ?_⟩
  rw [R5HighActive.load_eval m.R m.e.X.names _ _ _ (u:=i m t) (q m t),p,r]

theorem slotRead (h : At v x) (l : IsN v i) (b : IsA v a) :
    Read v (fun m t => Slot m.R m.B.H (x m t) (i m t) (a m t)) := by
  unfold R5WFreeze.Slot
  refine Read.exN (Read.exU ?_)
  exact (load ((h.fst nat).fst old) ((snd v nat).fst old) (snd _ old)).and
    ((snd _ old).entry ((At.fst l nat).fst old) ((At.fst b nat).fst old))

theorem addr (h : At v x) : Calc v (fun m t => address m.R m.B.H (x m t)) := by
  have p : Read (extend v nat) (fun m t => ∃ g, Load m.R m.B.H (x m t.1) t.2 g) :=
    Read.exU (load ((h.fst nat).fst old) ((snd v nat).fst old) (snd _ old))
  have u := Read.exN (p:=fun m t i => ∃ g, Load m.R m.B.H (x m t) i g) p
  have z : Read (extend v nat) (fun m t => m.R.zero = t.2) := Calc.zero v
  refine (p.or ((u.neg.fst nat).and z)).congr ?_
  rintro m ⟨t,j⟩
  change _ ↔ R5WFreeze.address m.R m.B.H (x m t) = j
  by_cases e : ∃ i g, Load m.R m.B.H (x m t) i g
  · constructor
    · intro f; obtain ⟨_,w⟩ := f.resolve_right (fun r => r.1 e)
      exact address_eq m.R w
    intro w; rw [R5WFreeze.address,dif_pos e] at w
    exact .inl (w ▸ e.choose_spec)
  rw [R5WFreeze.address,dif_neg e]
  exact ⟨fun w => (w.resolve_left fun l => e ⟨_,l⟩).2,fun w => .inr ⟨e,w⟩⟩

theorem nil (v : Layout X) : Mark v (fun m _ => zero m.B.H) := by
  intro K r
  refine ⟨R5HighActive.nilAt 0,fun m J t => ?_⟩
  rw [R5HighActive.nilAt_eval]
  exact (obj_inj m.B.H).eq_iff.trans eq_comm

theorem recall (h : At v x) (l : Calc v i) (p : IsA v a) :
    Read v (fun m t => remembered m.R m.B.H (x m t) (i m t) (a m t)) := by
  have e : Read (extend v nat) (fun m t => m.R.S t.2 = i m t.1) := by
    refine (l.fst nat).bind (p:=fun m t z => m.R.S t.2 = z) ?_
    exact Calc.apply Raw.PR.id.succ (Calc.var (snd v nat))
  unfold remembered
  exact Read.exN (e.and (slotRead (h.fst nat) (snd _ _) (At.fst p nat)))

theorem inkRead (h : At v x) (l : Calc v i) :
    Mark v (fun m t => ink m.R m.B.H (x m t) (i m t)) := by
  have p := recall (h.fst ord) (l.fst ord) (snd _ ord)
  have c := Read.exA (p:=fun m t a => remembered m.R m.B.H (x m t) (i m t) a) p
  have z : Read (extend v ord) (fun m t => zero m.B.H = t.2) := nil v
  refine (p.or ((c.neg.fst ord).and z)).congr ?_
  rintro m ⟨t,b⟩
  change _ ↔ ink m.R m.B.H (x m t) (i m t) = b
  by_cases e : ∃ a, remembered m.R m.B.H (x m t) (i m t) a
  · constructor
    · intro f; exact ink_eq m.R (f.resolve_right (fun r => r.1 e))
    intro w; rw [ink,dif_pos e] at w
    exact .inl (w ▸ e.choose_spec)
  rw [ink,dif_neg e]
  exact ⟨fun w => (w.resolve_left fun u => e ⟨_,u⟩).2,fun w => .inr ⟨e,w⟩⟩

end
end R5HighLevels
