import R5ZZoneBTRunRow

/-! 对任意等长的正值表重提取。允许不同出现换成不同值。 -/
set_option maxHeartbeats 1800000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial

variable {s t : Forward} {f : ℕ → ℕ} {p n : ℕ} {m : Bool}
  {c : Column} {cs ds : List Column} {vs : List Forest}

theorem replay_gap (g : trigger m c = some p) (l : Live s p)
    (uu : Safe m (skip s (c::segment p cs).length) n (cs.dropWhile (stays p)))
    (ih : Replay m (skip s (c::segment p cs).length) n (cs.dropWhile (stays p))) :
    Replay m s n (c::cs) := by
  intro t f a vs h z
  rw [read_cons,g] at z
  cases vs with
  | nil => contradiction
  | cons v vs =>
    obtain ⟨⟨bs,e⟩,hg⟩ := List.forall_mem_cons.mp h
    obtain ⟨ws⟩ := v; change ws = _ at e;subst ws
    let ps := paintAll t.length (f p) bs
    let piece := bare (f p) :: ps
    have lk := a.skip (c::segment p cs).length piece.length
    obtain ⟨ds,sd,b,w⟩ := ih _ _ lk vs hg (Nat.succ.inj z)
    have lt := (a.live l).lt
    have e' : Exit (f p) ds := shifted_exit lk (l.append _) (exit_drop _ _) uu b
    obtain ⟨u,r⟩ := split_paint lt bs e'
    change segment (f p) (ps ++ ds) = ps at u
    change (ps ++ ds).dropWhile (stays (f p)) = ds at r
    have un : readLayer false t.length (f p) piece = plain (.node ([]::bs)) := unpaint_plain lt bs
    refine ⟨bare (f p)::(ps ++ ds),.gap (trigger_iff.mpr (.inl rfl)) (a.live l) ?_ ?_,⟨by simp,?_⟩,?_⟩
    · rw [u,un,plain,put_nil];rfl
    · rw [u,r];exact sd
    · rcases trigger_iff.mp g with rfl|⟨_,rfl⟩ <;> rfl
    rw [read_cons,show trigger false (bare (f p)) = some (f p) from rfl,read_cons m s n c cs,g]
    dsimp only
    unfold piece at w un
    rw [u,r,w,a.key l,un];rfl

theorem Safe.replay (b : Safe m s n cs) : Replay m s n cs := by
  induction b with
  | nil =>
    intro t f _ vs _ z
    rw [read_nil] at z
    obtain rfl : vs = [] := List.length_eq_zero_iff.mp z
    exact ⟨[],.nil _ _,⟨by simp,rfl⟩,by rw [read_nil,read_nil];rfl⟩
  | gap e l _ u ih => exact replay_gap e l u ih
  | @keep s n c cs e l _ _ ir it =>
    intro t f a vs h z
    rw [read_cons,e] at z
    dsimp only at z
    rw [List.length_append] at z
    obtain ⟨xs,ys,rfl,gx,gy,lx,ly⟩ := partition h z
    obtain ⟨d,md,u,v,y⟩ := replay_row a l ir gx lx
    obtain ⟨ds,sd,_,w⟩ := it _ _ (a.push n) _ gy ly
    have k : port c = none := by
      cases b : port c with
      | none => rfl
      | some p => rw [port_iff.mp b] at e;contradiction
    have k' : trigger false d = none := by rw [trigger_false,md.low,k];rfl
    refine ⟨d::ds,.keep k' u v sd,⟨by simp,md.head⟩,?_⟩
    rw [read_cons,k',read_cons m s n c cs,e]
    dsimp only
    unfold row at y
    rw [w,y,List.map_append]
end R5ZZoneBTRun
