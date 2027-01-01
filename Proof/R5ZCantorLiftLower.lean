import R5ZCantorClimbBT
import R5ZCantorLiftDepth
/-! Pack a decoded ordinary table with depth computed from the target
    labels. Nothing here refers to the unknown length of the answer. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Queries.LiftRun
open BTBMS (Forest)
open R5ZTreeBT (back back_eq book packets)
open R5ZZoneBTRun (RealHead)
open R5ZSupportBT (joinLetters)
open R5ZRaisedBT (vals word)
open Named (Books unassign unassignStep demote demoteOne height)
open R5Z.ChargeLabel (Layer)
variable {α : Type} {C : Codec α} {b : Books α α} {xs : List α} {t : Named α α}

def fuel (C : Codec α) (xs : List α) := xs.foldr (fun x n =>
  max ((C.labels x).map (fun a => a.budget+1) |>.getD 0) n) 0

theorem bounded {n : ℕ} {a : Layer} (e : unassign C b n a = some t) : height t ≤ n := by
  induction n generalizing t a with
  | zero => contradiction
  | succ n ih =>
    change unassignStep C b (n+1) (unassign C b n) a = some t at e
    cases a with
    | low =>
      rw [unassignStep] at e
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp e
      exact Nat.succ_le_succ (Nat.zero_le _)
    | tree =>
      simp only [unassignStep,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff] at e
      obtain ⟨_,_,_,j,_,k,g⟩ := e
      cases g
      exact Nat.succ_le_succ (max_le (ih j) (ih k))

theorem fits {ts : List (Named α α)} (e : demote C b xs = some ts) (m : t ∈ ts) : height t ≤ fuel C xs := by
  obtain ⟨y,l,f⟩ := Table.memberRight (Table.map_iff.mp e) m
  rw [demoteOne,Option.bind_eq_bind,Option.bind_eq_some_iff] at f
  obtain ⟨a,p,k⟩ := f
  refine (bounded k).trans ?_
  clear e
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [fuel,List.foldr_cons]
    rcases List.mem_cons.mp l with rfl|l
    · rw [p];exact le_max_left _ _
    exact le_trans (ih l) (le_max_right _ _)

abbrev BBook := Books Forest Forest

def upB (d : Forest) := (word d).map fun w => (book d,w)

def downB (b : BBook) (w : List Forest) :=
  R5ZRaisedBT.demoteWord (fuel Codec.forests (vals (joinLetters w))) b w

variable {d y : Forest} {w : List Forest}

theorem enough {b : BBook} {ys : List Forest} {ts : List (Named Forest Forest)} {n : ℕ}
    (e : demote Codec.forests b ys = some ts) (k : ∀ t ∈ ts, height t ≤ n) :
    R5ZTreeBT.demote (fuel Codec.forests ys) b ys = R5ZTreeBT.demote n b ys := by
  rw [R5ZTreeBT.demote,R5ZTreeBT.demote,e,Option.map_some,Option.map_some]
  apply congrArg some
  apply List.map_congr_left
  intro t m
  rw [back_eq (fits e m),back_eq (k t m)]

theorem lowerB (u : RealHead d) (e : word d = some w) : downB (book d) w = some d := by
  obtain ⟨z,g,_,_,r,_,v,j,_⟩ := R5ZRaiseNativeBT.run u
  obtain rfl := Option.some.inj (e.symm.trans r)
  have q := (R5ZRaisedBT.recut_iff u.1).mpr g
  obtain ⟨ys,p,t,_,_,_,_⟩ := Named.roundtrip Codec.forest_ready Named.forests_order
    (R5ZTreeBT.admissible_packets u.1)
  have i : vals z = ys := Option.some.inj (q.2.1.symm.trans p)
  have k := v.2.1
  rw [downB,j,i,R5ZRaisedBT.demoteWord,j,R5ZTreeBT.lowerHead]
  rw [R5ZRaisedBT.demoteWord,j,R5ZTreeBT.lowerHead] at k
  change (R5ZTreeBT.demote _ _ (vals z)).bind _ = _ at k ⊢
  rw [i,enough t (R5ZTreeBT.admissible_packets u.1).depth]
  rwa [i] at k
end R5Z.Cantor.Queries.LiftRun
