import R5HighPayRows
import R5HighUpTables

/-! 事件取实际表格中的位置。首行代表整张一空请求表，随后只取登记的切口。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5HighEvents
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open HeadClock HeadClock.OldDef R5WDescent R5HighPay
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5HighAux.Old (Time)
open R5HighUp (priceIndex price_order)
noncomputable section
variable {B : Base} {K n : ℕ}

abbrev Stage (K n : ℕ) (B : Base) := Lex (Fin (n+6) × Time K B)
abbrev Fee (K n : ℕ) (B : Base) := Quote B.H (n+1) K

structure Grid (K n : ℕ) (B : Base) where
  enc : Lex (Time K B × Bool) → Time K B
  inc : StrictMono enc
  live : Price B.H (n+1) K → Prop

namespace Grid
variable (G : Grid K n B)

def bare (K : ℕ) (B : Base) (i : Num B.V) : Time K B :=
  toLex fun j => if j = Fin.last K then HeadClock.cast B.H i else zero B.H

theorem bare_strict (K : ℕ) (B : Base) : letI := numOrder B.H; StrictMono (bare K B) := by
  letI := numOrder B.H
  intro i j h
  refine ⟨Fin.last K,fun l e => ?_,?_⟩
  · change (if l = Fin.last K then HeadClock.cast B.H i else zero B.H) =
      (if l = Fin.last K then HeadClock.cast B.H j else zero B.H)
    rw [if_neg e.ne,if_neg e.ne]
  change (if Fin.last K = Fin.last K then HeadClock.cast B.H i else zero B.H) <
      (if Fin.last K = Fin.last K then HeadClock.cast B.H j else zero B.H)
  rw [if_pos rfl,if_pos rfl]
  exact h

def ground (i : Fin (n+6)) : Stage K n B := toLex (i,toLex fun _ => zero B.H)
def free (K n : ℕ) (B : Base) : Fee K n B := toLex (.inl (BareNumbers.numbers B.H).zero)

def slot (q : Fee K n B) (b : Bool) : Stage K n B :=
  match ofLex q with
  | .inl i => toLex (1,G.enc (toLex (bare K B i,b)))
  | .inr p => toLex (priceIndex (ofLex p).1,G.enc (toLex ((ofLex p).2,b)))

def active (q : Fee K n B) : Prop :=
  match ofLex q with
  | .inl i => i ≠ (BareNumbers.numbers B.H).zero
  | .inr p => G.live p

theorem slot_strict : letI := numOrder B.H
    StrictMono (fun a : Lex (Fee K n B × Bool) => G.slot (ofLex a).1 (ofLex a).2) := by
  letI := numOrder B.H
  intro a b l
  obtain ⟨⟨u,c⟩,rfl⟩ := toLex.surjective a
  obtain ⟨⟨v,d⟩,rfl⟩ := toLex.surjective b
  obtain ⟨i|p,rfl⟩ := toLex.surjective u <;> obtain ⟨j|q,rfl⟩ := toLex.surjective v
  · apply Prod.Lex.lt_iff.mpr
    refine .inr ⟨rfl,G.inc (Prod.Lex.lt_iff.mpr ?_)⟩
    simpa only [Prod.Lex.lt_iff,ofLex_toLex,Sum.Lex.inl_lt_inl_iff,toLex.injective.eq_iff,
      Sum.inl.injEq,(bare_strict K B).lt_iff_lt,(bare_strict K B).injective.eq_iff] using l
  · apply Prod.Lex.lt_iff.mpr
    left
    change 1 < priceIndex (ofLex q).1
    simp only [Fin.lt_def,Fin.val_one,priceIndex]; omega
  · rcases Prod.Lex.lt_iff.mp l with h|⟨h,_⟩
    · exact ((Sum.Lex.inl_lt_inr j p).not_gt h).elim
    exact (Sum.inr_ne_inl (toLex.injective h)).elim
  apply Prod.Lex.lt_iff.mpr
  rcases Prod.Lex.lt_iff.mp l with h|⟨e,h⟩
  · rcases Prod.Lex.lt_iff.mp (Sum.Lex.inr_lt_inr_iff.mp h) with l|⟨e,l⟩
    · exact .inl (price_order l)
    exact .inr ⟨congrArg priceIndex e,G.inc (Prod.Lex.lt_iff.mpr (.inl l))⟩
  obtain rfl : p = q := Sum.inr.inj (toLex.injective e)
  exact .inr ⟨rfl,G.inc (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,h⟩))⟩

theorem slot_lt {q r : Fee K n B} {b c : Bool} : letI := numOrder B.H
    G.slot q b < G.slot r c ↔ q < r ∨ q = r ∧ b < c := by
  letI := numOrder B.H
  have s := G.slot_strict
  exact (s.lt_iff_lt (a:=toLex (q,b)) (b:=toLex (r,c))).trans Prod.Lex.lt_iff

theorem two_val : (2 : Fin (n+6)).val = 2 := by
  change 2 % (n+6) = 2
  exact Nat.mod_eq_of_lt (by omega)

theorem slot_bounds (q : Fee K n B) (b : Bool) :
    ground 0 < G.slot q b ∧ G.slot q b < ground (Fin.last (n+5)) ∧
    (G.slot q b < ground 2 ∨ ground 2 < G.slot q b) := by
  obtain ⟨i|p,rfl⟩ := toLex.surjective q
  · refine ⟨Prod.Lex.lt_iff.mpr (.inl ?_),Prod.Lex.lt_iff.mpr (.inl ?_),
      .inl (Prod.Lex.lt_iff.mpr (.inl ?_))⟩
    all_goals simp only [ground,slot,ofLex_toLex,Fin.lt_def,Fin.val_zero,Fin.val_one,two_val,Fin.val_last]; omega
  refine ⟨Prod.Lex.lt_iff.mpr (.inl ?_),Prod.Lex.lt_iff.mpr (.inl ?_),
    .inr (Prod.Lex.lt_iff.mpr (.inl ?_))⟩
  all_goals simp only [ground,slot,priceIndex,ofLex_toLex,Fin.lt_def,Fin.val_zero,two_val,Fin.val_last]; omega

def Valid (s : Stage K n B) : Prop := s = ground 0 ∨ s = ground 2 ∨
  s = ground (Fin.last (n+5)) ∨ ∃ q b, G.active q ∧ s = G.slot q b

abbrev E := {s // G.Valid s}
def first : G.E := ⟨ground 0,.inl rfl⟩
def mid : G.E := ⟨ground 2,.inr (.inl rfl)⟩
def last : G.E := ⟨ground (Fin.last (n+5)),.inr (.inr (.inl rfl))⟩
def cut {q : Fee K n B} (a : G.active q) (b : Bool) : G.E :=
  ⟨G.slot q b,.inr (.inr (.inr ⟨q,b,a,rfl⟩))⟩

theorem before : G.first < G.mid := by
  apply Subtype.mk_lt_mk.mpr
  apply Prod.Lex.lt_iff.mpr
  left; change (0 : Fin (n+6)).val < (2 : Fin (n+6)).val; rw [two_val,Fin.val_zero]; decide

theorem after : G.mid < G.last := by
  apply Subtype.mk_lt_mk.mpr
  apply Prod.Lex.lt_iff.mpr
  left; change (2 : Fin (n+6)).val < n+5; rw [two_val]; omega

theorem casesE (e : G.E) : e = G.first ∨ e = G.mid ∨ e = G.last ∨
    ∃ q b, ∃ a : G.active q, e = G.cut a b := by
  rcases e.property with h|h|h|⟨q,b,a,h⟩
  · exact .inl (Subtype.ext h)
  · exact .inr (.inl (Subtype.ext h))
  · exact .inr (.inr (.inl (Subtype.ext h)))
  exact .inr (.inr (.inr ⟨q,b,a,Subtype.ext h⟩))

theorem bounds (e : G.E) : G.first ≤ e ∧ e ≤ G.last := by
  rcases G.casesE e with rfl|rfl|rfl|⟨q,b,a,rfl⟩
  · exact ⟨le_rfl,(G.before.trans G.after).le⟩
  · exact ⟨G.before.le,G.after.le⟩
  · exact ⟨(G.before.trans G.after).le,le_rfl⟩
  exact ⟨(G.slot_bounds q b).1.le,(G.slot_bounds q b).2.1.le⟩

end Grid
end
end R5HighEvents
