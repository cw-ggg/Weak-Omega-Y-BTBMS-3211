import R5HighLevelsRecord
import R5HighActiveName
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
open R5WFreeze R5WKeys R5WChanges Classical

theorem consultRead (h : At v x) (l : IsN v i) (p : IsA v a) :
    Read v (fun m t => consult m.R m.B.H (x m t) (i m t) (a m t)) := by
  obtain ⟨d,u⟩ := h
  obtain ⟨f,w⟩ := l
  obtain ⟨s,g⟩ := p
  intro K n
  refine ⟨reindex R5HighActive.ask (s ::: f ::: d ::: id),fun m J t => ?_⟩
  refine Iff.trans ?_ (R5HighActive.ask_eval (J:=J) (v:=v m t) m.R m.e.X.names _ _ _)
  exact use_eval _ _ (by funext j; rcases j with _|_|_|j; exact g m t; exact w m t; exact u m t; rfl)

theorem parentRead (h : At v x) (l : Calc v i) :
    Mark v (fun m t => parent m.R m.B.H (x m t) (i m t)) := by
  refine (l.fst ord).bind (p:=fun m t z => parent m.R m.B.H (x m t.1) z = t.2) ?_
  have s := (h.fst ord).fst nat
  have q := consultRead s (snd _ nat) ((snd _ ord).fst nat)
  have r := consultRead (s.fst ord) ((snd _ nat).fst ord) (snd _ ord)
  have c := Read.exA (v:=extend (extend v ord) nat)
    (p:=fun m t a => consult m.R m.B.H (x m t.1.1) t.2 a) r
  have z : Read (extend v ord) (fun m t => zero m.B.H = t.2) := nil v
  refine (q.or (c.neg.and (z.fst nat))).congr fun m t => ?_
  simp only [← label_iff m.R,parent]
  cases R5WFreeze.label m.R m.B.H (x m t.1.1) t.2 using WithBot.recBotCoe <;> simp [WithBot.unbotD]

structure Cmp {L : Ty} [∀ m, LinearOrder (L m)] (v : Layout X) (s t : Fn X L) : Prop where
  lt : Read v (fun m y => s m y < t m y)
  gt : Read v (fun m y => t m y < s m y)

namespace Cmp
variable {L T : Ty} [∀ m, LinearOrder (L m)] [∀ m, LinearOrder (T m)]
  {s t : Fn X L} {u w : Fn X T}

theorem numbers (l : Calc v i) (r : Calc v j) : Cmp v i j := ⟨l.lt r,r.lt l⟩
theorem marks (l : Mark v a) (r : Mark v b) : Cmp v a b := ⟨l.lt r,r.lt l⟩

theorem eq (p : Cmp v s t) : Read v (fun m y => s m y = t m y) :=
  (p.lt.or p.gt).neg.congr fun _ _ => (not_congr ne_iff_lt_or_gt.symm).trans not_not

theorem lex (p : Cmp v s t) (q : Cmp v u w) :
    Cmp (L:=fun m => L m ×ₗ T m) v (fun m y => toLex (s m y,u m y))
      (fun m y => toLex (t m y,w m y)) := by
  exact ⟨(p.lt.or (p.eq.and q.lt)).congr fun _ _ => by rw [Prod.Lex.lt_iff]; rfl,
    (p.gt.or (p.eq.and q.gt)).congr fun _ _ => by rw [Prod.Lex.lt_iff]; simp only [ofLex_toLex,eq_comm]⟩

theorem pad {P Q : Test X} (p : Cmp v s t) (l : Read v P) (r : Read v Q) :
    Cmp (L:=fun m => WithBot (L m)) v (fun m y => if P m y then ↑(s m y) else ⊥)
      (fun m y => if Q m y then ↑(t m y) else ⊥) := by
  constructor
  · refine (r.and (l.imp p.lt)).congr fun m y => ?_
    by_cases h : P m y <;> by_cases k : Q m y <;> simp [h,k]
  refine (l.and (r.imp p.gt)).congr fun m y => ?_
  by_cases h : P m y <;> by_cases k : Q m y <;> simp [h,k]

variable {f g : ∀ m, X m → N m → L m}

theorem same (p : Cmp (L:=L) (extend v nat) (fun m y => f m y.1 y.2) (fun m y => g m y.1 y.2)) :
    Read v (fun m y => f m y = g m y) :=
  (Read.allN (p:=fun m y i => f m y i = g m y i) p.eq).congr fun _ _ => ⟨funext,congrFun⟩

theorem first (p : Cmp (L:=L) (extend v nat) (fun m y => f m y.1 y.2) (fun m y => g m y.1 y.2)) :
    Read v (fun m y => Diff (f m y) (g m y)) := by
  have e := p.eq.comp (w:=extend (extend v nat) nat) (fun _ y => (y.1.1,y.2))
    (0 ::: (fun j => j+2)) (by intros; funext j; cases j <;> rfl)
  unfold Diff
  exact Read.exN ((Read.allN ((natLt (snd _ nat) ((snd v nat).fst nat)).imp e)).and p.lt)

end Cmp
end
end R5HighLevels
