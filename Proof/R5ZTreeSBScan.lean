import R5ZTreeBT

/-! 普通区的名字列表在闭合切口处拼接，在孩子的正父平移下不变。 -/
set_option maxHeartbeats 1800000
namespace R5ZTreeSB
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5ZTreeBT
variable {r p : ℕ} {bs cs : List Column}

theorem scan_append (hi : ∀ q, bare q ∈ bs → p ≤ q) (exit : Exit p cs) (r : ℕ) :
    scan r (bs ++ cs) = scan r bs ++ scan (r+bs.length) cs := by
  induction bs using (measure List.length).wf.induction generalizing r with
  | h ls ih =>
    cases ls with
    | nil => rfl
    | cons t ls =>
      rw [List.cons_append,unfold_scan,R5ZBTZone.step,unfold_scan r (t::ls),R5ZBTZone.step,
        List.length_cons,show r+(ls.length+1) = r+1+ls.length by omega]
      cases f : port t with
      | none =>
        dsimp only
        rw [ih ls (Nat.lt_succ_self _) (fun q l => hi q (.tail _ l)),List.append_assoc]
      | some q =>
        obtain rfl := port_iff.mp f
        let ws := ls.dropWhile (stays q)
        have w : segment q ls ++ ws = ls := List.takeWhile_append_dropWhile
        have g : Exit q (ws ++ cs) := by
          have v : Exit q ws := exit_drop _ _
          revert v;cases ws with
          | nil => exact fun _ => exit.mono (hi q (.head _))
          | cons => exact fun v => v
        obtain ⟨l,h⟩ := split_segment (cs:=segment q ls) (fun _ m => in_segment m) g
        rw [← List.append_assoc,w] at l h
        have n := congrArg List.length w;rw [List.length_append] at n
        have sub : ws ⊆ bare q :: ls := fun _ x => .tail _ (by rw [← w];exact List.mem_append_right _ x)
        dsimp only
        rw [value,value,l,h,ih ws (by change ws.length < ls.length+1;omega) (fun _ j => hi _ (sub j)),
          show r+1+(segment q ls).length+ws.length = r+1+ls.length by omega,List.cons_append]

theorem port_moved (b : ℕ) (c : Column) : port (movedCol b c) = (port c).map (raised b) := by
  cases c with
  | nil => rfl
  | cons e es =>
    obtain ⟨i,⟨ls⟩⟩ := e
    cases es <;> cases ls <;> rfl

theorem move_drop (p b : ℕ) (cs : List Column) :
    (moved b cs).dropWhile (stays (raised b p)) = moved b (cs.dropWhile (stays p)) := by
  apply List.append_cancel_left (as:=segment (raised b p) (moved b cs))
  rw [show segment (raised b p) (moved b cs) ++ (moved b cs).dropWhile (stays (raised b p)) =
    moved b cs from List.takeWhile_append_dropWhile,move_seg,moved,moved,← List.map_append,
    segment,List.takeWhile_append_dropWhile]

theorem scan_shift (b r : ℕ) (cs : List Column) : scan (r+b) (moved b cs) = scan r cs := by
  induction cs using (measure mass).wf.induction generalizing r with
  | h cs ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [show moved b (c::cs) = movedCol b c :: moved b cs from rfl,
        unfold_scan,R5ZBTZone.step,port_moved,unfold_scan r (c::cs),R5ZBTZone.step]
      cases h : port c with
      | some q =>
        have k : mass (cs.dropWhile (stays q)) < mass (c::cs) := by
          have := rest_lt c cs;have := segment_mass q cs;omega
        dsimp only [Option.map]
        rw [value_shift,move_seg,move_drop,show (moved b (segment q cs)).length = (segment q cs).length
          from List.length_map _,show r+b+1+(segment q cs).length = r+1+(segment q cs).length+b by omega,
          ih _ k]
      | none =>
        dsimp only [Option.map]
        rw [show r+b+1 = r+1+b by omega,ih cs (rest_lt c cs),movedCol,treeMapCol_eq_map,
          List.flatMap_map]
        congr 1
        apply R5Z.Cantor.Named.flat_same
        intro e m
        simp only [ker_map_cols]
        exact ih _ (inner_lt m cs) _
end R5ZTreeSB
