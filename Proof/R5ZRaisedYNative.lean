import R5ZRaisedYHat
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5ZRaisedY
open R5Z R5ZZoneYRun R5ZYZone
open R5Z.Letter (Word Double last_valid)
open R5Z.Outer.Y (State initial delta hat_cons hat_one)
open OmegaY.Normalization Scale Table
open OmegaY.Expansion Dynamics
variable {u v w t : Word} {c : State} {x : ℕ}

theorem internal_prefix (a : Internal (w ++ t)) (b : Double w) : Internal w := by
  obtain ⟨_,s,e,r⟩ := a
  refine ⟨b,Dynamics.take s (fullHead w).length,?_,?_⟩
  · change s.val.take _ = fullHead w
    change s.val = fullHead w ++ t at e
    rw [e,List.take_left]
  rw [code_take];exact trim_local r _

theorem lower_last (a : Internal (w ++ [x])) (b : Double (w ++ [x-1])) (l : 1 < x) :
    Internal (w ++ [x-1]) := by
  obtain ⟨_,s,e,r⟩ := a
  change s.val = fullHead w ++ [x] at e
  have z : len s = (fullHead w).length + 1 := by rw [len,e,List.length_append];rfl
  have d : s.val.take (fullHead w).length = fullHead w := by rw [e,List.take_left]
  obtain ⟨_,_,p⟩ := (split_last (code s) (fullHead w).length).resolve_left (by
    intro f
    have y := R5Global.last_blank z f
    rw [d,e] at y
    have := List.cons.inj (List.append_cancel_left y);omega)
  obtain ⟨t,n,k,y,g⟩ := R5Global.last_peak z p
  rw [d,e] at g
  have q := (List.cons.inj (List.append_cancel_left g)).1
  refine ⟨b,t,?_,?_⟩
  · change t.val = fullHead w ++ [x-1]
    rw [y,d,q];rfl
  rw [←k];exact last_valid r p.down_same p.down_n p.lt_down.1

theorem changed (c : State) (v : Word) :
    Outer.Y.hat c v = v ∨ ∃ u x, v = u ++ [x] ∧ Outer.Y.hat c v = u ++ [x-1] := by
  induction v generalizing c with
  | nil => exact .inl rfl
  | cons x t ih =>
    cases t with
    | nil => rw [hat_one];split
             · exact .inr ⟨[],x,rfl,rfl⟩
             exact .inl rfl
    | cons y t =>
      rw [hat_cons]
      rcases ih (Outer.Y.advance c x) with e|⟨u,z,b,d⟩
      · exact .inl (congrArg _ e)
      exact .inr ⟨x::u,z,congrArg _ b,congrArg _ d⟩

def cap (v : Word) := 4 :: Outer.Y.hat initial v

theorem high_double (b : Above 7 v) : Double (4 :: v) :=
  ⟨_,rfl,fun _ m => lt_trans (by decide : 4 < 7) (b _ m)⟩

theorem native_cap (a : Internal (4 :: (v ++ t))) (h : High initial v) :
    RealHead (cap v) ∧ R5ZYFirst.Native (cap v) := by
  have k := internal_prefix (w:=4::v) (t:=t) a (high_double h.1)
  have b := (hat_data h (by decide)).1
  have f := high_double b
  have j : Internal (cap v) := by
    unfold cap
    rcases changed initial v with e|⟨u,x,e,g⟩
    · rwa [e]
    rw [g] at f ⊢
    rw [e] at k
    have y := h.1 x (by rw [e];simp)
    exact lower_last (w:=4::u) (x:=x) k f (by omega)
  exact ⟨⟨j,_,rfl,fun _ m => lt_trans (by decide : 6 < 7) (b _ m)⟩,R5ZYFirst.native_iff.mpr j⟩
end R5ZRaisedY
