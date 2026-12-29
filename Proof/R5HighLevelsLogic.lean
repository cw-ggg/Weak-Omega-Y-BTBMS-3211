import R5HighChoiceSpec

/-! 对所有旧部同时量化。每个公式先取一份语法，随后才代入实际记录、数值及表。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace R5HighLevels
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighBody R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
local infixr:67 " ::: " => Hist.cons

structure World where
  B : Base
  [o : Zero (Num B.V)]
  k : ℕ
  n : ℕ
  z : Obj B
  e : letI := numOrder B.H; R5HighUp.Entry B.H k n z

attribute [instance] World.o
abbrev N (m : World) := Num m.B.V
abbrev U (m : World) := Obj m.B
abbrev A (m : World) : Type := O m.B.H
instance order (m : World) : LinearOrder (N m) := numOrder m.B.H
abbrev World.R (m : World) := m.e.R
abbrev Ty := World → Type
abbrev Fn (X Y : Ty) := ∀ m, X m → Y m
abbrev Pair (X Y : Ty) : Ty := fun m => X m × Y m
abbrev Layout (X : Ty) := ∀ m, X m → Env m.B
abbrev Test (X : Ty) := ∀ m, X m → Prop
abbrev nat : Fn N U := fun m => num m.B
abbrev ord : Fn A U := fun m => ordObj m.B
abbrev old : Fn U U := fun _ => id
variable {X S Y : Ty} {v : Layout X} {w : Layout Y}
  {q : Fn S U} {P Q : Test X} {u : Fn X U}

def extend (v : Layout X) (q : Fn S U) : Layout (Pair X S) :=
  fun m z => q m z.2 ::: v m z.1

def Read (v : Layout X) (P : Test X) : Prop := ∀ K r, ∃ c : Code K r,
  ∀ (m : World) (J : Oracle K r m.B) x, c.eval J (v m x) ↔ P m x

def At (v : Layout X) (u : Fn X U) : Prop := ∃ i, ∀ m x, v m x i = u m x

theorem At.fst (h : At v u) (q : Fn S U) : At (extend v q) (fun m x => u m x.1) := by
  obtain ⟨i,t⟩ := h
  exact ⟨i+1,fun m x => t m x.1⟩

theorem snd (v : Layout X) (q : Fn S U) : At (extend v q) (fun m x => q m x.2) :=
  ⟨0,fun _ _ => rfl⟩

namespace Read

theorem congr (p : Read v P) (e : ∀ m x, P m x ↔ Q m x) : Read v Q := by
  intro K r
  obtain ⟨c,h⟩ := p K r
  exact ⟨c,fun m J x => (h m J x).trans (e m x)⟩

theorem comp (p : Read v P) (π : Fn Y X) (d : ℕ → ℕ)
    (h : ∀ m y, w m y ∘ d = v m (π m y)) : Read w (fun m y => P m (π m y)) := by
  intro K r
  obtain ⟨c,g⟩ := p K r
  exact ⟨reindex c d,fun m J y => (use_eval c d (h m y)).trans (g m J _)⟩

theorem fst (p : Read v P) (q : Fn S U) : Read (extend v q) (fun m y => P m y.1) :=
  p.comp (fun _ => Prod.fst) Nat.succ (fun _ _ => rfl)

theorem neg (p : Read v P) : Read v (fun m x => ¬P m x) := by
  intro K r
  obtain ⟨c,h⟩ := p K r
  exact ⟨c.neg,fun m J x => not_congr (h m J x)⟩

theorem and (p : Read v P) (q : Read v Q) : Read v (fun m x => P m x ∧ Q m x) := by
  intro K r
  obtain ⟨c,h⟩ := p K r
  obtain ⟨d,g⟩ := q K r
  exact ⟨c.both d,fun m J x => and_congr (h m J x) (g m J x)⟩

theorem or (p : Read v P) (q : Read v Q) : Read v (fun m x => P m x ∨ Q m x) :=
  (p.neg.and q.neg).neg.congr fun _ _ => by tauto

theorem imp (p : Read v P) (q : Read v Q) : Read v (fun m x => P m x → Q m x) :=
  (p.and q.neg).neg.congr fun _ _ => by tauto

theorem exN {p : ∀ m, X m → N m → Prop}
    (h : Read (extend v nat) (fun m y => p m y.1 y.2)) : Read v (fun m x => ∃ i, p m x i) := by
  intro K r
  obtain ⟨c,g⟩ := h K r
  exact ⟨someNum c,fun m J x => (someNum_eval c).trans (exists_congr fun i => g m J (x,i))⟩

theorem allN {p : ∀ m, X m → N m → Prop}
    (h : Read (extend v nat) (fun m y => p m y.1 y.2)) : Read v (fun m x => ∀ i, p m x i) :=
  (exN (p:=fun m x i => ¬p m x i) h.neg).neg.congr fun _ _ => by simp

theorem exU {p : ∀ m, X m → U m → Prop}
    (h : Read (extend v old) (fun m y => p m y.1 y.2)) : Read v (fun m x => ∃ i, p m x i) := by
  intro K r
  obtain ⟨c,g⟩ := h K r
  exact ⟨.ex c,fun m J x => (ex_eval c).trans (exists_congr fun i => g m J (x,i))⟩

theorem exA {p : ∀ m, X m → A m → Prop}
    (h : Read (extend v ord) (fun m y => p m y.1 y.2)) : Read v (fun m x => ∃ i, p m x i) := by
  intro K r
  obtain ⟨c,g⟩ := h K r
  exact ⟨someOrd c,fun m J x => (someOrd_eval c).trans (exists_congr fun i => g m J (x,i))⟩

end Read

variable {s t : Fn X U}

theorem At.eq (h : At v s) (g : At v t) :
    Read v (fun m x => s m x = t m x) := by
  obtain ⟨i,a⟩ := h
  obtain ⟨j,b⟩ := g
  intro K r
  obtain ⟨c,h⟩ := pureCode K r (Def.eq (slot_term i) (slot_term j))
  exact ⟨c,fun m J x => (h J _).trans (by simp only [slot,a,b])⟩

theorem At.mem (h : At v s) (g : At v t) :
    Read v (fun m x => Mem (part m.B.V) (s m x) (t m x)) := by
  obtain ⟨i,a⟩ := h
  obtain ⟨j,b⟩ := g
  intro K r
  obtain ⟨c,h⟩ := pureCode K r (Def.mem (slot_term i) (slot_term j))
  exact ⟨c,fun m J x => (h J _).trans (by simp only [slot,a,b])⟩

theorem At.entry (h : At v s) (g : At v t) (l : At v u) :
    Read v (fun m x => Graph.Entry (part m.B.V) (s m x) (t m x) (u m x)) := by
  obtain ⟨i,a⟩ := h
  obtain ⟨j,b⟩ := g
  obtain ⟨k,d⟩ := l
  intro K r
  obtain ⟨c,h⟩ := pureCode K r (Def.entry (slot_term i) (slot_term j) (slot_term k))
  exact ⟨c,fun m J x => (h J _).trans (by simp only [slot,a,b,d])⟩

end
end R5HighLevels
