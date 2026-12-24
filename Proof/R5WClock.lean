import R4ReverseRecursion
import OneYTruth.Gap.RowWord

/-! Cut addresses in the actual head of a thin Gap model. -/
set_option autoImplicit false
namespace R5WClock
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OmegaY.PTO.Gap.Thin.Canonical HeadClock
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}

/-- Preparation, all original names, then the merge. -/
abbrev Slot (H : HeadData V) := WithTop (WithBot (O H))
def prepare (H : HeadData V) : Slot H := ↑(⊥ : WithBot (O H))
def issue (x : O H) : Slot H := ↑(↑x : WithBot (O H))
def merge (H : HeadData V) : Slot H := ⊤

theorem prepare_lt (x : O H) : prepare H < issue x :=
  WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe _)
theorem issue_lt (x : O H) : issue x < merge H := WithTop.coe_lt_top _
theorem issue_strict : StrictMono (issue (H := H)) :=
  fun _ _ h => WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mpr h)

def slotDigit (H : HeadData V) : Slot H → Axis H :=
  WithTop.recTopCoe (a H) (WithBot.recBotCoe (zero H).val (fun x => (next H x).val))

theorem next_strict (H : HeadData V) : StrictMono (next H) :=
  fun _ _ h => (next_le H h).trans_lt (lt_next H _)

theorem slot_strict (H : HeadData V) : StrictMono (slotDigit H) := by
  intro x y h
  cases x using WithTop.recTopCoe with
  | top => exact (not_top_lt h).elim
  | coe x =>
    cases y using WithTop.recTopCoe with
    | top =>
      cases x using WithBot.recBotCoe with
      | bot => exact (zero H).property
      | coe x => exact (next H x).property
    | coe y =>
      have e := WithTop.coe_lt_coe.mp h
      cases y using WithBot.recBotCoe with
      | bot => exact (not_lt_bot e).elim
      | coe y =>
        cases x using WithBot.recBotCoe with
        | bot => exact (zero_le H y).trans_lt (lt_next H y)
        | coe x => exact next_strict H (WithBot.coe_lt_coe.mp e)

def bit (H : HeadData V) (b : Bool) := if b then next H (zero H) else zero H

theorem bit_strict (H : HeadData V) : StrictMono (bit H) := by
  intro b c l
  cases b <;> cases c <;> first | exact lt_next H _ | contradiction

theorem bit_bound (H : HeadData V) (b : Bool) : bit H b < next H (next H (zero H)) := by
  cases b
  · exact (lt_next H _).trans (lt_next H _)
  · exact lt_next H _

def side (x : O H) (b : Bool) := HeadClock.pack H _ x _ (bit_bound H b)

theorem side_lt {x y : O H} {b c : Bool} (l : x < y ∨ x = y ∧ b < c) :
    side x b < side y c :=
  pack_lt H _ _ (l.imp id fun t => ⟨t.1,bit_strict H t.2⟩)

abbrev Key (H : HeadData V) (n : ℕ) := Lex (Fin (n+1) → O H)
abbrev Cut (H : HeadData V) (n : ℕ) := Lex (Key H n × Bool)
abbrev Event (H : HeadData V) (n : ℕ) := Lex (Cut H n × Slot H)

def cutDigits (c : Cut H n) : Lex (Fin (n+1) → Axis H) :=
  toLex fun i =>
    let x := (ofLex c).1 i
    if i = Fin.last n then (side x (ofLex c).2).val else x.val

theorem cut_strict : StrictMono (cutDigits (H := H) (n := n)) := by
  intro x y h
  rcases Prod.Lex.lt_iff.mp h with ⟨i,e,l⟩ | ⟨e,l⟩
  · refine ⟨i,fun j hj => ?_,?_⟩
    · have ne := (hj.trans_le (Fin.le_last i)).ne
      simp only [cutDigits,Pi.toLex_apply,if_neg ne,e j hj]
    · by_cases a : i = Fin.last n
      · simp only [cutDigits,Pi.toLex_apply,if_pos a]
        exact side_lt (b := (ofLex x).2) (c := (ofLex y).2) (.inl l)
      simp only [cutDigits,Pi.toLex_apply,if_neg a]
      exact l
  · refine ⟨Fin.last n,fun j hj => ?_,?_⟩
    · simp only [cutDigits,Pi.toLex_apply,if_neg hj.ne,e]
    simp only [cutDigits,Pi.toLex_apply,if_true,e]
    exact side_lt (x := (ofLex y).1 (Fin.last n)) (.inr ⟨rfl,l⟩)

def digits (e : Event H n) : Lex (Fin (n+2) → Axis H) :=
  toLex (Fin.snoc (α := fun _ => Axis H) (fun i => cutDigits (ofLex e).1 i)
    (slotDigit H (ofLex e).2))

theorem digits_strict : StrictMono (digits (H := H) (n := n)) := by
  intro x y h
  rcases Prod.Lex.lt_iff.mp h with h|⟨e,h⟩
  · obtain ⟨i,p,l⟩ := cut_strict h
    refine ⟨i.castSucc,fun j hj => ?_,?_⟩
    · cases j using Fin.lastCases with
      | last => exact ((Fin.le_last _).not_gt hj).elim
      | cast j => simpa only [digits,Pi.toLex_apply,Fin.snoc_castSucc] using p j (Fin.castSucc_lt_castSucc_iff.mp hj)
    simpa only [digits,Pi.toLex_apply,Fin.snoc_castSucc] using l
  · refine ⟨Fin.last _,fun j hj => ?_,?_⟩
    · cases j using Fin.lastCases with
      | last => exact (lt_irrefl _ hj).elim
      | cast j => simp only [digits,Pi.toLex_apply,Fin.snoc_castSucc,e]
    simpa only [digits,Pi.toLex_apply,Fin.snoc_last] using slot_strict H h

end
end R5WClock
