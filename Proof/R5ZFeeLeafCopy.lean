import R5ZFeeCutAt
/-! §7.2 空双裸及第二枚空副列、第一同组多次叶的判定随星号移动。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {q d f x m i : ℕ} {H h g : Addr}
local notation "μ" => push q d
variable (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
include w a b

theorem emptyDual_copy (s : Anchors A) (o : A.Ordered) (p : 2 ≤ q) (e : publicRow ≤ g)
    (k : q < f) (u : q ≤ m) (h : Addr) :
    EmptyDual B (f+d) (μ m) (h.map (μ)) ↔ EmptyDual A f m h := by
  have p0 : 0 < q := by omega
  have z := record_mirror w a b p0 k.le m h (show 0 < 1 by omega)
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
    exact ⟨z.mp r.copy,t,u1.mp r.old,(u3 t).mp r.dual,mt u2.mpr r.exit⟩
  intro r
  exact ⟨z.mpr r.copy,u0.mpr r.body,u1.mpr r.old,(u3 r.body).mpr r.dual,mt u2.mp r.exit⟩

theorem extraLeaf_copy (p : 0 < q) (k : q ≤ f) (m : ℕ) (h : Addr) :
    extraLeaf B (f+d) (μ m) (h.map (μ)) ↔ extraLeaf A f m h := by
  have y := below_all (i:=f+3) (x:=f+4) w a b (by omega) (by omega)
  rw [Nat.add_right_comm f 4 d,Nat.add_right_comm f 3 d] at y
  rw [extraLeaf,extraLeaf,record_mirror w a b p k m h (by decide : 0 < 3),y]

theorem largeLeaf_copy (p : 0 < q) (k : q < f) (u : q ≤ m) (n : h ≠ .sky) :
    largeLeaf B (f+d) (μ m) (h.map (μ)) ↔ largeLeaf A f m h := by
  have r := window_slot (x:=f+1) (H:=ground) w a b k.le
  have y := below_all (i:=f+1) (x:=f+2) w a b (by omega) (by omega)
  rw [ground_map p] at r
  rw [largeLeaf,largeLeaf,Nat.add_right_comm f d 1,Nat.add_right_comm f d 2,r,y,push_right u]
  refine and_congr_right fun e => and_congr_right fun _ => ?_
  have t := (Table.bound e.bit).trans_eq a
  have j : q < f+1 := by omega
  have mv := low_move (q:=q) (d:=d) n m
  rw [push_right u] at mv
  constructor
  · rintro ⟨g,l,b,c,z⟩
    obtain ⟨i,v,rfl⟩ := slot_uncopy w.slide t u l
    have p := low_move (q:=q) (d:=d) (Table.pos v.bit) m
    rw [push_right u,b,mv] at p
    rw [Addr.deg_map] at c
    exact ⟨i,v,(shiftMono q d).injective p.symm,c,mt (continues w.slide t j i).mpr z⟩
  rintro ⟨i,v,b,c,z⟩
  have p := low_move (q:=q) (d:=d) (Table.pos v.bit) m
  rw [push_right u,b,← mv] at p
  exact ⟨_,slot_copy w.slide t u v,p,by rw [Addr.deg_map];exact c,mt (continues w.slide t j i).mp z⟩
end
end R5Z.Fee.Pieces
