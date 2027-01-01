import R5ZHistoryBank
/-! 一次保护上取在全部真实目标上的历史上界。
    较早根用旧时点，恰办本根且 Q ≥ s 时改查原第一低孩子。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x w i : ℕ} {X A B U : Stack} {a b c : Column} {s Q : List Key} {L : Log}
    {D H F V G J : Forest}

structure Action (A : Stack) (b : Column) (s : List Key) (V G : Forest) : Prop where
  base : Sound (A ++ [b])
  early : Early A.length s
  noninc : Noninc s
  high : two < s
  form : Formed V
  close : Closes (A ++ [b]) (project A.length V) G

/-- 仅对受影响且有实际后体的两份宿主，查会否在高询问中转到宿主。 -/
def Masks (A : Stack) (b : Column) (s : List Key) (V G : Forest) :=
  ∀ B U c F J i, Place (A ++ [b]).length G B c F → F ≠ Tree.empty → Aligned A.length B U →
    Tied A.length (A ++ [b]).length B U c F →
    Place (receive A b s).length V U (move A.length 1 c) J →
    Shield (crowned A b s B) (receive A b s ++ U) (move A.length 1 c) i

theorem keep_window (h : Account X a D L H) (hx : X.length ≤ A.length)
    (g : Action A b s V G) (book : Booked X.length A.length s G L)
    (old : Archive X.length D L A b s V) (shield : Masks A b s V G)
    (new : Place (A ++ [b]).length G B c F) (ne : F ≠ Tree.empty) (r : Aligned A.length B U)
    (y : Tied A.length (A ++ [b]).length B U c F)
    (v : Place (A ++ [b]).length.succ V U (move A.length 1 c) J)
    (e : Exit (A ++ [b] ++ B) c i X.length) :
    J ≤ shift A.length 1 (Window X.length D L (A ++ [b] ++ B) c i) := by
  rw [show (A ++ [b]).length.succ = (receive A b s).length by simp [receive]] at v
  have u := pull_exit (root_stack _ g.base g.early g.noninc g.high) hx e r (shield _ _ _ _ _ _ new ne r y v)
  rw [dest] at u
  split at u
  · rename_i k
    have storedNow := stored h.steps book k.1 k.2
    rw [k.1]
    exact own_window r b s g.close storedNow v (old.own k.1 _ _ _ _ v u)
  exact early_window hx h.steps.early r b s (old.prior _ _ _ _ v u)

theorem recover (h : Account X a D L H) (pre : X ++ [a] <+: A ++ [b]) (g : Action A b s V G)
    (book : Booked X.length A.length s G L) (old : Archive X.length D L A b s V)
    (checks : Checks X.length H (A ++ [b]) G) (shield : Masks A b s V G)
    (v : Place (A ++ [b]).length G B c F) (e : Exit (A ++ [b] ++ B) c i X.length)
    (t : Needed (A ++ [b] ++ B) c i X.length) (k : Eligible X.length (A ++ [b] ++ B) c i) :
    PhysBT.Bound X.length D L (A ++ [b] ++ B) c i F := by
  have l : X.length ≤ A.length := by simpa using pre.length_le
  have y := survey (by simp : A.length < (A ++ [b]).length) g.form (.inr g.close) _ _ _ v
  exact h.reduce pre checks v y e t k (fun _ _ _ _ _ m n r y w q _ _ => keep_window h l g book old shield m n r y w q)

end R5Z.History
