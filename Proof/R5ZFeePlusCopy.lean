import R5ZFeeDualCopy
/-! §7.2 单枚空双裸例外和两列饱和判别随实际高位试写保持。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {q d f x m i : ℕ} {H h g : Addr} {stop stop' : ℕ → ℕ}
local notation "μ" => push q d
variable (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1) (s : Anchors A)
    (o : A.Ordered) (p : 2 ≤ q) (e : publicRow ≤ g)
include w a b s o p e

theorem isolated_copy (k : q < f) (u : q ≤ m) (h : Addr) :
    Isolated B (f+d) (μ m) (h.map (μ)) ↔ Isolated A f m h := by
  have p0 : 0 < q := by omega
  have m0 := record_mirror w a b p0 k.le m h (show 0 < 1 by omega)
  have m1 := record_mirror w a b p0 k.le m h (show 0 < 3 by omega)
  have u0 := window_slot (x:=f+2) (H:=ground) w a b (show q ≤ f+1 by omega)
  have u1 := window_slot (x:=f+2) (H:=secondRow) w a b u
  have u2 := below_all (i:=f+1) (x:=f+3) w a b (by omega) (by omega)
  rw [ground_map p0,Nat.add_right_comm f 2 d,Nat.add_right_comm f 1 d] at u0
  rw [second_fixed p,Nat.add_right_comm f 2 d,← push_right u] at u1
  rw [Nat.add_right_comm f 3 d,Nat.add_right_comm f 1 d] at u2
  have u3 (t : SlotMax A (f+2) (f+1) ground) :
      SlotMax B (f+d+2) 2 secondRow ↔ SlotMax A (f+2) 2 secondRow := by
    have l := Table.bound t.bit
    rw [Nat.add_right_comm f d 2];exact dual_copy w s o p e (by omega) (by omega)
  constructor
  · intro r
    have t := u0.mp r.body
    exact ⟨m0.mp r.copy,t,u1.mp r.old,(u3 t).mp r.dual,mt u2.mpr r.exit,mt m1.mpr r.last⟩
  intro r
  exact ⟨m0.mpr r.copy,u0.mpr r.body,u1.mpr r.old,(u3 r.body).mpr r.dual,mt u2.mp r.exit,mt m1.mp r.last⟩

theorem pricePlus_copy (k : q < f) (l : f ≤ q+d) : pricePlus B (f+d) ↔ pricePlus A f := by
  have y := principal_copy w a b k l
  cases t : principal A f with
  | none =>
    rw [t,Option.map_none] at y
    exact iff_of_false (fun ⟨_,_,u,_⟩ => by rw [principal_iff.mpr u] at y;contradiction)
      (fun ⟨_,_,u,_⟩ => by rw [principal_iff.mpr u] at t;contradiction)
  | some v =>
    obtain ⟨m,h⟩ := v
    have z := principal_iff.mp t
    have u := z.direct.2 ((below_shift w.slide k (Nat.lt_succ_of_le l)).mp (w.site k l))
    rw [t,Option.map_some] at y
    have z' : Issuer B (f+d) (μ m) (h.map (μ)) := principal_iff.mp y
    rw [price_plus z,price_plus z',test_copy w a b (by omega) k.le,isolated_copy w a b s o p e k u]

theorem price_cuts (u : ∀ i, q < i → i ≤ q+d → i < stop i)
    (l : ∀ i, q ≤ i → i ≤ q+d → stop' (i+d) = stop i+d) :
    Cuts q d (pricePlus A) (pricePlus B) stop stop' :=
  ⟨u,fun _ => pricePlus_copy w a b s o p e,l⟩
end
end R5Z.Fee.Pieces
