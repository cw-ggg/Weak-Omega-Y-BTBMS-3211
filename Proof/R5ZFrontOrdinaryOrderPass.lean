import R5ZFrontOrdinaryOrderRead
import R5ZSelfPassBT
/-! 按实际列记录的前段冠、整段插号、低接及它们的复合。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontOrdinaryOrder
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5Z.PhysBT
open R5Z.BT (lowColumn)
open R5ZStableBT (encodeHead decodeHead)
open R5ZStableInflate (BTree)
open R5ZTipOrder (Same ordinary forestLT)
open R5ZSelfPacketBT (ReadBT readBT writeBT)
variable {A B C D : Stack} {b c : Column} {X Y J K : Forest} {r s : List BTree}

theorem cons_lt : forest (b::A) < forest (c::B) ↔
    tokens b < tokens c ∨ b = c ∧ forest A < forest B := by
  simp only [forest,board_lt,board,List.map_cons,List.cons_lt_cons_iff,tokens_inj.eq_iff]

theorem root_lt (c : Column) : forest (c::A) < forest (c::B) ↔ forest A < forest B := by
  simp only [cons_lt,lt_self_iff_false,false_or,true_and]

theorem enc_lt : encodeHead (forest ([]::A)) < encodeHead (forest ([]::B)) ↔ forest A < forest B := by
  have eq : shiftVal 0 1 = Nat.succ := by funext p;simp [shiftVal]
  rw [←shift_lt_shift 0 1 (X:=forest A) (Y:=forest B),forest,forest,ker_shift_node,ker_shift_node,eq]
  exact root_lt _

theorem take_mono (n : ℕ) (l : tokens b ≤ tokens c) : tokens (b.take n) ≤ tokens (c.take n) := by
  rw [tokens,List.map_take,tokens,List.map_take]
  change (tokens b).take n ≤ (tokens c).take n
  generalize tokens b = x, tokens c = y at *
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    cases x with
    | nil => exact le_of_not_gt (List.not_lt_nil _)
    | cons x xs =>
      cases y with
      | nil => exact (l.not_gt List.Lex.nil).elim
      | cons y ys =>
        rw [List.take_succ_cons,List.take_succ_cons]
        rcases lt_trichotomy x y with h|rfl|h
        · exact le_of_lt (List.Lex.rel h)
        · exact List.cons_le_cons _ (ih _ _ (le_of_not_gt (fun e => l.not_gt (.cons e))))
        exact (l.not_gt (.rel h)).elim

inductive Plan where
  | keep
  | inside (next : Plan)
  | lift (x d : ℕ)
  | cap (n : ℕ)
  | turn (x : ℕ)
  | thenDo (p q : Plan)

/-- 这里只记录实表改动，开门和逆查另由办理图给出。 -/
inductive Rows : Plan → Stack → Stack → Prop where
  | keep {A : Stack} : Rows .keep A A
  | inside {p : Plan} {b : Column} {A B : Stack} : Rows p A B → Rows (.inside p) (b::A) (b::B)
  | lift {x d : ℕ} {A : Stack} : Rows (.lift x d) A (A.map (move x d))
  | cap {n : ℕ} {b : Column} {A : Stack} : Rows (.cap n) (b::A) (b.take n :: b::A)
  | turn {x : ℕ} {b : Column} {A : Stack} : Rows (.turn x) (b::A) (b :: lowColumn x b :: A.map (move x 1))
  | thenDo {p q : Plan} {A B C : Stack} : Rows p A B → Rows q B C → Rows (.thenDo p q) A C

variable {p : Plan}

theorem lift_lt {x d : ℕ} : forest (A.map (move x d)) < forest (B.map (move x d)) ↔
    forest A < forest B := by
  rw [←shift_lt_shift x d (X:=forest A) (Y:=forest B),forest,forest,ker_shift_node,ker_shift_node]

theorem Rows.lt (a : Rows p A C) (b : Rows p B D) : forest C < forest D ↔ forest A < forest B := by
  induction a generalizing B D with
  | keep => cases b;rfl
  | lift => cases b;exact lift_lt
  | inside _ ih => cases b with | inside g => rw [cons_lt,cons_lt,ih g]
  | @turn x c A =>
    cases b with
    | @turn _ d B =>
      rw [cons_lt,cons_lt (A:=A)]
      by_cases e : c = d
      · subst d;rw [root_lt,lift_lt]
      simp [e]
  | @cap n c A =>
    cases b with
    | @cap _ d B =>
      rw [cons_lt];constructor
      · rintro (g|⟨_,g⟩)
        · exact cons_lt.mpr (.inl (lt_of_not_ge (fun k => g.not_ge (take_mono n k))))
        exact g
      intro g
      have v : tokens c ≤ tokens d := (cons_lt.mp g).elim le_of_lt fun h => h.1 ▸ le_rfl
      exact (take_mono n v).lt_or_eq.imp_right fun t => ⟨tokens_inj t,g⟩
  | thenDo _ _ ih jh => cases b with | thenDo i j => exact (jh j).trans (ih i)

def Source (p : Plan) (X : Forest) (r : List BTree) := ∃ A C,
  X = encodeHead (forest ([]::A)) ∧ Rows p A C ∧ ReadBT (forest ([]::C)) r

theorem dst (a : Source p X r) (b : Source p Y s) :
    Same (· < ·) (forestLT ordinary) X Y r s := by
  obtain ⟨A,C,rfl,x,g⟩ := a
  obtain ⟨B,D,rfl,y,h⟩ := b
  have v := read g h
  have k := Same.linear ((enc_lt.trans (x.lt y).symm).trans (root_lt []).symm)
    ((enc_lt.trans (y.lt x).symm).trans (root_lt []).symm)
  exact ⟨k.1.trans v.1,k.2.trans v.2⟩

/-- 写出的是候选。只用逐行写出、像条件与逆向的物理列分解。 -/
theorem candidate {n : ℕ} (img : ∃ L, ReadBT L r) (a : writeBT n r = some (forest ([]::C)))
    (x : X = encodeHead (forest ([]::A))) (rows : Rows p A C) : Source p X r :=
  ⟨A,C,x,rows,R5ZSelfPacketBT.readBT_spec.mp ((R5ZSelfPacketBT.inverse img).mp a).1⟩
end R5ZFrontOrdinaryOrder
