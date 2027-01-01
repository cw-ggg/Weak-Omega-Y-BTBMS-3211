import R5ZRaiseImageBTRow
set_option maxHeartbeats 2200000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial (paintAll)
open R5ZRaisedBT (Outer)
variable {s t : Forward} {f : ℕ → ℕ} {p n : ℕ}
  {c : Column} {cs ds : List Column} {vs : List Layer}

open R5ZTreeBT (packet nilT)

theorem piece {l : Layer} (r p : ℕ) (u : Solid l) :
    ∃ d ds, putLayer r p l = d::ds ∧ trigger true d = some p := by
  have b := u.1.data.shape.blocks;rw [u.1.data.back] at b
  obtain ⟨ks,v⟩ := l
  cases ks with
  | cons => exact ⟨_,_,rfl,rfl⟩
  | nil =>
    have y : R5ZTreeBT.Base v := b.1
    rcases y with rfl|⟨vs,g⟩
    · exact (u.2 rfl).elim
    rw [put_nil,g];exact ⟨_,_,rfl,rfl⟩

theorem fill_gap (g : trigger true c = some p) (l : Live s p)
    (uu : Safe true (skip s (c::segment p cs).length) n (cs.dropWhile (stays p)))
    (ih : Fill (skip s (c::segment p cs).length) n (cs.dropWhile (stays p))) : Fill s n (c::cs) := by
  intro t f a z0 k0 vs h z
  rw [read_cons,g] at z
  cases vs with
  | nil => contradiction
  | cons v vs =>
    obtain ⟨y,hg⟩ := List.forall_mem_cons.mp h
    obtain ⟨d,bs,b,bg⟩ := piece t.length (f p) y
    have lk := a.skip (c::segment p cs).length (d::bs).length
    obtain ⟨ds,sd,r,w⟩ := ih _ _ lk (fun j => z0 (unskip j)) (by simp [skip]) _ hg (Nat.succ.inj z)
    have lt := (a.live l).lt
    have e := shifted_exit lk (l.append _) (exit_drop _ _) uu r
    have bl := y.1.data.shape.blocks;rw [y.1.data.back] at bl
    have hi := R5ZTreeBT.put_high lt bl;rw [b] at hi
    obtain ⟨cut,tail⟩ := split_segment (List.forall_mem_cons.mp hi).2 e
    have val : readLayer true t.length (f p) (d::bs) = v := by
      rw [← b,readLayer,if_pos rfl,R5ZTreeBT.peel_put lt bl]
    refine ⟨d::(bs ++ ds),.gap bg (a.live l) ?_ ?_,⟨by simp,?_⟩,?_⟩
    · rw [cut,val,b]
    · rw [cut,tail];exact sd
    · rcases trigger_iff.mp g with rfl|⟨_,rfl⟩ <;> rcases trigger_iff.mp bg with rfl|⟨_,rfl⟩ <;> rfl
    rw [read_cons,bg,read_cons true s n c cs,g]
    dsimp only;rw [cut,tail,w,a.key l,val]

theorem fill (b : Safe true s n cs) : Fill s n cs := by
  induction b with
  | nil =>
    intro t f _ _ _ vs _ z
    rw [read_nil] at z
    obtain rfl : vs = [] := List.length_eq_zero_iff.mp z
    exact ⟨[],.nil _ _,⟨by simp,rfl⟩,rfl⟩
  | gap e l _ u ih => exact fill_gap e l u ih
  | @keep s n c cs e l _ _ ir it =>
    intro t f a z0 k0 vs h z
    rw [read_cons,e] at z
    dsimp only at z
    rw [List.length_append] at z
    obtain ⟨xs,ys,rfl,gx,gy,lx,ly⟩ := divide h z
    obtain ⟨d,md,u,v,y⟩ := fill_row a z0 k0 l ir gx lx
    obtain ⟨ds,sd,_,w⟩ := it _ _ (a.push n) (z0.push k0) (by simp) _ gy ly
    have k : trigger true d = none := by
      cases j : trigger true d with
      | none => rfl
      | some p =>
        rcases trigger_iff.mp j with rfl|⟨_,rfl⟩
        · have q := md.low;rw [port_none e] at q;contradiction
        exact (z0 (u (0,.empty) (.tail _ (.head _)))).elim
    refine ⟨d::ds,.keep k u v sd,⟨by simp,md.head⟩,?_⟩
    rw [read_cons,k,read_cons true s n c cs,e]
    dsimp only
    unfold R5ZZoneBTRun.row at y
    rw [w,y]
end R5ZRaiseImageBT
