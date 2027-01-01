import R5ZFeeSpecial
/-! 主点、沿用首低孩子的降低分支、私段后低接都由原生列双向判定。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
variable {A B : Table} {x q d j m r : ℕ} {H h g b : Addr}
local notation "μ" => push q d

theorem principal_copy (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (k : q < x) (l : x ≤ q+d) :
    principal B (x+d) = (principal A x).map (fun p => (μ p.1,p.2.map (μ))) := by
  have c := w.point a b k l
  have u := direct w.slide (Nat.lt_succ_of_le l) k
  cases y : principal A x with
  | some p =>
    obtain ⟨m,H⟩ := p
    have s := principal_iff.mp y
    exact principal_iff.mpr ⟨(u m).mpr s.direct,(peak_iff c).mpr s.last,by rw [Addr.deg_map];exact s.positive⟩
  | none =>
    cases z : principal B (x+d) with
    | none => rfl
    | some p =>
      obtain ⟨i,h⟩ := p
      have r := principal_iff.mp z
      obtain ⟨m,H,p,_⟩ := lastPaid c.root.choose_spec
      obtain ⟨e,t⟩ := r.last.unique ((peak_iff c).mpr p)
      subst i h
      have b := r.positive
      rw [Addr.deg_map] at b
      have f := principal_iff.mpr (show Pieces.Issuer A x m H from ⟨(u m).mp r.direct,p,b⟩)
      rw [y] at f;contradiction

theorem window_slot (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (k : q ≤ r) : SlotMax B (x+d) (r+d) (H.map (μ)) ↔ SlotMax A x r H := by
  constructor
  · intro s
    have y := Table.bound s.bit
    obtain ⟨t,u,e⟩ := slot_uncopy w.slide (by omega) k s
    obtain rfl := (shiftMono q d).injective e
    exact u
  intro s
  exact slot_copy w.slide ((Table.bound s.bit).trans_eq a) k s

theorem ground_map (p : 0 < q) : ground.map (μ) = ground := by
  rw [ground,Addr.map_tip,push_left p];rfl

theorem lower_copy (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (k : q ≤ m) (l : q < x) (p : 0 < q) (h0 : h ≠ .sky) :
    Lowered B (x+d) (m+d) (h.map (μ)) ↔ Lowered A x m h := by
  have u := window_slot (H:=ground) (x:=x+1) w a b l.le
  rw [ground_map p,Nat.add_right_comm x 1 d] at u
  have t := low_move (q:=q) (d:=d) h0 m
  rw [push_right k] at t
  rw [Lowered,Lowered,u,t,Addr.deg_map,Nat.add_right_comm x d 1]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨y,s,h',e,f⟩
    have h2 := Table.bound s.bit
    obtain ⟨i,z,rfl⟩ := slot_uncopy w.slide (by omega) k s
    rw [Addr.deg_map] at e f
    have y := low_move (q:=q) (d:=d) (Table.pos z.bit) m
    rw [push_right k] at y
    exact ⟨i,z,(shiftMono q d).injective (y.symm.trans h'),e,f⟩
  rintro ⟨i,z,o,e,f⟩
  have y := low_move (q:=q) (d:=d) (Table.pos z.bit) m
  rw [push_right k,o] at y
  exact ⟨_,(window_slot w a b k).mpr z,y,by rw [Addr.deg_map];exact e,by rw [Addr.deg_map];exact f⟩

theorem collect_copy (w : Window A B q d g) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (k : q ≤ m) (l : q < x) (p : 0 < q) :
    CollectLow B (x+d) (m+d) (j+d) (h.map (μ)) ↔ CollectLow A x m j h := by
  have u := window_slot (H:=ground) (x:=j) w a b l.le
  rw [ground_map p] at u
  rw [CollectLow,CollectLow,u,window_slot w a b k]
  apply and_congr_left
  intro s
  have t := direct w.slide ((Table.bound s.1.bit).trans_eq a) (l.trans (Table.lt s.1.bit)) x
  rw [push_right l.le] at t;exact t
end R5Z.Fee
