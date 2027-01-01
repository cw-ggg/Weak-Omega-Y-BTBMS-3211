import R5ZFeeBookMove
/-! 星号片上的累计游标，含恰好扣完一笔及任意初始累计。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OY.Projection OY.Physical OmegaY.Normalization.Scale Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {x q d j v m r n : ℕ}
    {α β : Type} [LinearOrder α] [LinearOrder β]
    {f : α → β} {P : List (Slot α)} {X : List (Slot β)}
local notation "μ" => push q d

theorem amount_move (s : StrictMono f) (q d : ℕ) (P : List (Slot α)) :
    amount (P.map (shift q d f)) = (amount P).map (letter f) := by
  rw [amount,amount,walk_credit (by simp [Desc]),walk_credit (by simp [Desc]),nil_credit,nil_credit,
    ← map_reduce (letter_strict s),List.map_map,List.map_map];rfl

theorem scan_move (s : StrictMono f) (q d : ℕ) (P : List (Slot α)) (W V : List (Letter α)) :
    scan (W.map (letter f)) (V.map (letter f)) (P.map (shift q d f)) =
      (scan W V P).map (shift q d f) := by
  induction P generalizing V with
  | nil => rfl
  | cons a P ih =>
    have eq : credit (V.map (letter f)) [cost (shift q d f a)] =
        (credit V [cost a]).map (letter f) := map_credit (letter_strict s) V [cost a]
    rw [List.map_cons,scan,scan,eq]
    simp only [(list_strict (letter_strict s)).le_iff_le]
    split
    · exact ih _
    rfl

structure MovesAt (q d : ℕ) (f : α → β) (P : List (Slot α)) (X : List (Slot β)) : Prop where
  word : X = P.map (shift q d f)
  late : ∀ i, amount (later (push q d i) X) = (amount (later i P)).map (letter f)
  tail : ∀ i, earlier (push q d i) X = (earlier i P).map (shift q d f)
  reply : ∀ W V, scan (W.map (letter f)) (V.map (letter f)) X = (scan W V P).map (shift q d f)

theorem point_move (s : StrictMono f) (e : X = P.map (shift q d f)) : MovesAt q d f P X := by
  subst X
  refine ⟨rfl,?_,?_,scan_move s q d P⟩
  · intro i
    have z : (fun a : Slot β => decide (μ i ≤ (ofLex a).1)) ∘ shift q d f =
        fun a => decide (i ≤ (ofLex a).1) := by
      funext a;simp [shift,mark,(pushMono q d).le_iff_le]
    rw [later,List.filter_map,z,amount_move s];rfl
  intro i
  have z : (fun a : Slot β => decide ((ofLex a).1 < μ i)) ∘ shift q d f =
      fun a => decide ((ofLex a).1 < i) := by
    funext a;simp [shift,mark,(pushMono q d).lt_iff_lt]
  rw [earlier,List.filter_map,z];rfl

variable [OrderBot α] [OrderBot β] {R : Receipts α} {T : Receipts β}

theorem MovesAt.exit (e : MovesAt q d f (total R A x) (total T B (x+d)))
    (r : MovesAt q d f (total R A v) (total T B (v+d)))
    (u : tailAt R A j x = scan (face R A j x) [] (total R A v)) :
    tailAt T B (μ j) (x+d) = scan (face T B (μ j) (x+d)) [] (total T B (v+d)) := by
  have eq : tailAt T B (μ j) (x+d) = (tailAt R A j x).map (shift q d f) := e.tail j
  have amount : face T B (μ j) (x+d) = (face R A j x).map (letter f) := e.late j
  rw [eq,amount,u];exact (r.reply _ []).symm
end
end R5Z.Fee
