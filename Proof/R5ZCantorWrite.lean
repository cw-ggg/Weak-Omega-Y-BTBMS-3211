import R5ZCantorRead
/-! `expand(CB)` with the exact split between a leaf and an ordinary power. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Z.Cantor.BT
open BTBMS (Forest)
open R5WReselectReview (Cut)
open R5Global (plus)
open R5TriProbe (R)
open Ordinal hiding zero
open scoped Ordinal
open Form

def termPower (recall : Form Forest → Forest) : Form Forest → Forest
  | atom b => b
  | e => R5ZFan.power (recall e)

def writeStep (recall : Form Forest → Forest) : Form Forest → Forest
  | zero => .empty
  | atom b => b
  | more e t => plus (termPower recall e) (recall t)

def writeAt : ℕ → Form Forest → Forest :=
  Nat.rec (motive:=fun _ => Form Forest → Forest) (fun _ => .empty) (fun _ => writeStep)

def expand (code : Sized Forest) := writeAt code.budget code.term

variable {e t : Form Forest} {n : ℕ}

theorem power (he : Normal B.score e) (w : depth e ≤ n)
    (ih : ∀ k, depth e ≤ k → ∃ x : Cut, writeAt k e = x.val.val ∧ R x = val B.score e) :
    ∃ y : Cut, termPower (writeAt n) e = y.val.val ∧ R5Global.Ordinary.Clean y ∧
      R y = ω ^ val B.score e := by
  unfold termPower
  split
  · next x =>
    cases he with
    | leaf h =>
      obtain ⟨a,rfl,p⟩ := B.fixed h
      change ∃ y : Cut, a.val.val = y.val.val ∧ R5Global.Ordinary.Clean y ∧ R y = ω ^ B.score a.val.val
      have eq : ω ^ R a = R a := p
      exact ⟨a,rfl,(R5Global.Ordinary.clean_iff _).mpr
        ⟨(opow_pos _ omega0_pos).trans_eq eq,eq ▸ isPrincipal_add_omega0_opow _⟩,
        ((congrArg (fun z : Ordinal.{0} => ω ^ z) (B.read a)).trans eq).symm⟩
  · obtain ⟨a,k,u⟩ := ih n w
    rw [k,← u]
    exact R5ZFan.power_spec a

theorem write (h : Normal B.score t) (n : ℕ) (w : depth t ≤ n) :
    ∃ x : Cut, writeAt n t = x.val.val ∧ R x = val B.score t := by
  induction h generalizing n with
  | empty =>
    obtain ⟨x,r⟩ := R5ZFan.zero_exists
    exact ⟨x,by cases n <;> exact r.symm,R5ZFan.empty.mp r⟩
  | @leaf a h =>
    obtain ⟨x,rfl,_⟩ := B.fixed h
    cases n with
    | zero => exact (Nat.not_succ_le_zero 0 w).elim
    | succ => exact ⟨x,rfl,(B.read x).symm⟩
  | @add e t h g b _ ie it =>
    change max (depth e) (depth t) + 1 ≤ n at w
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,ka,c,ra⟩ := power h (show depth e ≤ n by omega) ie
      obtain ⟨v,kv,rv⟩ := it n (by omega)
      have l : R v < R a * ω := by
        rw [ra,rv,← opow_succ]
        exact g.under _ fun u m => (b u m).trans_lt (Order.lt_succ _)
      obtain ⟨x,k,r⟩ := R5ZFan.add c l
      refine ⟨x,?_,by rw [r,ra,rv,val_more]⟩
      change plus (termPower (writeAt n) e) (writeAt n t) = _
      rw [ka,kv,k]

theorem output (s : Sized Forest) (h : Normal B.score s.term) :
    ∃ x : Cut, expand s = x.val.val ∧ R x = val B.score s.term := write h _ s.bound

theorem expand_cnf (x : Cut) : expand (cnf x.val.val) = x.val.val := by
  obtain ⟨y,k,e⟩ := output _ (read x).1
  have eq : y = x := B.unique (e.trans (read x).2)
  exact k.trans (congrArg (fun t : Cut => t.val.val) eq)

theorem cnf_expand (s : Sized Forest) (h : Normal B.score s.term) :
    (cnf (expand s)).term = s.term := by
  obtain ⟨x,k,e⟩ := output _ h
  rw [k]
  exact Normal.unique B.identify (read x).1 h ((read x).2.trans e)

end R5Z.Cantor.BT
