import R5ZFeeStarOrdinary
import R5ZFeePieces
/-! 私片的本侧插号。头内容及更内低片取已对齐的序表，普通尾逐指数保留。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY Fee Fee.Pieces OmegaY.Normalization.Scale
open OneY.Normalization (push)
variable {α β γ ν : Type} {q d i : ℕ}

def pair (f : α → α) (g : β → β) (x : Lex (α × β)) : Lex (α × β) :=
  toLex (f (ofLex x).1,g (ofLex x).2)

theorem pair_strict [LinearOrder α] [LinearOrder β] {f : α → α} {g : β → β}
    (s : StrictMono f) (t : StrictMono g) : StrictMono (pair f g) := by
  intro a b h
  exact Prod.Lex.lt_iff.mpr ((Prod.Lex.lt_iff.mp h).imp (fun h => s h)
    (fun z => ⟨congrArg f z.1,t z.2⟩))

theorem map_self {s : List α} {f : α → α} (h : ∀ a ∈ s, f a = a) : s.map f = s := by
  exact (List.map_congr_left (g:=id) h).trans (List.map_id _)

namespace PacketMap
variable (q d)

def label : Tip γ → Tip γ := pair (push (2*q) (2*d)) id

def tree : Tree γ β → Tree γ β := pair (label q d) id

def heavy : Heavy γ β ν → Heavy γ β ν := pair (tree q d) (pair (List.map (tree q d)) id)

def material : Material γ β ν → Material γ β ν := pair (List.map (heavy q d)) id

def billed : Billed γ β ν → Billed γ β ν := pair (pair (label q d) (List.map (tree q d))) id

def packet : Packet γ β ν → Packet γ β ν := pair (List.map (billed q d)) id

variable [LinearOrder γ] [LinearOrder β] [OrderBot β] [LinearOrder ν] [OrderBot ν]

omit [OrderBot β] [OrderBot ν] in
theorem relabel : Relabel (packet (γ:=γ) (β:=β) (ν:=ν) q d) := by
  have a : StrictMono (label (γ:=γ) q d) := pair_strict (pushMono _ _) strictMono_id
  have b : StrictMono (tree (γ:=γ) (β:=β) q d) := pair_strict a strictMono_id
  exact ⟨pair_strict (list_strict (pair_strict (pair_strict a (list_strict b)) strictMono_id))
    strictMono_id,rfl⟩

omit [LinearOrder γ] [OrderBot ν] [LinearOrder ν] in
theorem wrap_eq (a : Heavy γ β ν) : wrap (heavy q d a) = billed q d (wrap a) := by
  simp only [heavy,tree,billed,pair,wrap,head,rest,ordinary,Private.bill,ofLex_toLex,id_eq]
  by_cases t : (ofLex (ofLex a).1).2 = ⊥ <;> simp only [t,if_true,if_false];rfl

omit [LinearOrder γ] in
theorem bill_eq (s : Material γ β ν) : bill (material q d s) = packet q d (bill s) := by
  simp only [bill,material,packet,pair,ofLex_toLex,id_eq,List.map_map,List.map_eq_nil_iff]
  have e : wrap ∘ (heavy q d : Heavy γ β ν → _) = billed q d ∘ wrap := funext (wrap_eq q d)
  rw [e]

omit [LinearOrder β] [OrderBot β] in
theorem name [OrderBot γ] (i : ℕ) :
    high (push q d i) = packet (γ:=γ) (β:=β) (ν:=ν) q d (high i) := by
  have e : 2 * push q d i = push (2*q) (2*d) (2*i) := by
    rcases lt_or_ge i q with y|y
    · rw [push_left y,push_left (by omega : 2*i < 2*q)]
    rw [push_right y,push_right (by omega : 2*q ≤ 2*i)];omega
  unfold Pieces.high
  rw [e];rfl

omit [OrderBot β] [LinearOrder β] [OrderBot ν] [LinearOrder ν] [LinearOrder γ] in
theorem early (s : Material γ β ν) (u : ∀ a ∈ (ofLex s).1, ∀ b ∈ head a::rest a,
    (ofLex (ofLex b).1).1 < 2*q) : material q d s = s := by
  have m : (ofLex s).1.map (heavy q d) = (ofLex s).1 := by
    apply map_self
    intro a v
    have t : ∀ b ∈ head a::rest a, tree q d b = b := by
      intro b y
      simp [tree,label,pair,push_left (u a v b y)]
    have e := t _ List.mem_cons_self
    have z := map_self (fun b y => t b (List.mem_cons_of_mem _ y) :
      ∀ b ∈ rest a, tree q d b = b)
    change toLex (tree q d (head a),toLex ((rest a).map (tree q d),ordinary a)) = _
    rw [z,e];rfl
  unfold material pair;rw [m];rfl
end PacketMap

variable [LinearOrder γ] [LinearOrder β] [OrderBot β] [LinearOrder ν] [OrderBot ν]

def extra (s : Material γ β ν) : Material γ β ν := toLex ((ofLex s).1,(ofLex s).2 ++ [⊥])

omit [LinearOrder β] [OrderBot β] [LinearOrder γ] in
theorem unit_tail (L : List ν) : credit [⊥] (L ++ [⊥]) = credit [⊥] L ++ [⊥] := by
  cases L with
  | nil => simp [credit]
  | cons a L => simp only [List.cons_append,credit];split <;> rfl

omit [LinearOrder γ] in
theorem bill_extra (s : Material γ β ν) :
    bill (extra s) = toLex ((ofLex (bill s)).1,(ofLex (bill s)).2 ++ [⊥]) := by
  simp only [bill,extra,ofLex_toLex,unit_tail];split <;> rfl

theorem bill_grows (s : Material γ β ν) : bill s < bill (extra s) := by
  rw [bill_extra]
  apply Prod.Lex.lt_iff.mpr
  refine .inr ⟨rfl,?_⟩
  change (ofLex (bill s)).2 < (ofLex (bill s)).2 ++ [⊥]
  induction (ofLex (bill s)).2 with
  | nil => exact List.Lex.nil
  | cons _ _ ih => exact List.Lex.cons ih

theorem extra_early [OrderBot γ] (s : Material γ β ν) : bill (extra s) < high i ↔ bill s < high i := by
  rw [← not_le,← not_le,touches,touches];rfl
end R5Z.Failure.FeeStar
