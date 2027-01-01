import R5ZLetterRunRows

/-! 先降末数，搬表后解码，删掉两位前缀，再升末数。 -/
set_option autoImplicit false
namespace R5Z.LetterRun
open OmegaY.Normalization Scale Machine
open OmegaY.Expansion Dynamics
open R5Z.Letter R5Z.StrongRun

variable {s : Expr} {d : Word}

def capY (w : Word) : Word :=
  changeLast Nat.succ ((decode (capTable (rows (source w)))).drop 2)

theorem capY_eq (h : AllHigh s) (p : DirectCap s d) : capY s.val = d := by
  obtain ⟨t,x,z,rfl⟩ := p
  obtain ⟨m,n,r,v,f,y,g,w,e⟩ := cap_predecessors h z
  have down : changeLast Nat.pred s.val = r.val := by
    rw [f,changeLast_append];exact y.symm
  have l : 2 ≤ (t.val.take (x+1)).length := by
    have a := z.width
    rw [code_n,len] at a
    have := z.cut
    rw [List.length_take];omega
  unfold capY source
  rw [down]
  change changeLast Nat.succ ((decode (capTable (rows (quickInput r)))).drop 2) = _
  rw [g,decode_rows (quickInput_ok v),w,List.drop_append_of_le_length l,changeLast_append]
  have u := congrArg (List.drop 2) e
  rw [List.drop_append_of_le_length l] at u
  exact u.symm

theorem capY_direct (h : AllHigh s) : DirectCap s (capY s.val) := by
  obtain ⟨d,p,_⟩ := cap_total h
  have u := (direct_cap h).mpr p
  rw [capY_eq h u];exact u

theorem capY_graph (h : AllHigh s) : capY s.val = d ↔ DirectCap s d :=
  ⟨fun e => e ▸ capY_direct h,capY_eq h⟩

theorem capY_cap (h : AllHigh s) : capY s.val = d ↔ Cap s d :=
  (capY_graph h).trans (direct_cap h)

theorem capY_double (h : AllHigh s) : Double (capY s.val) := by
  obtain ⟨t,x,z,e⟩ := (capY_cap h).mp rfl
  rw [e];exact (z.anchor h).double

theorem capY_length (h : AllHigh s) : (capY s.val).length + 1 = s.val.length := by
  obtain ⟨t,x,z,e⟩ := capY_direct h
  have a := z.left
  have b := z.width
  rw [code_n,len] at a b
  rw [e,List.length_drop];omega

end R5Z.LetterRun
