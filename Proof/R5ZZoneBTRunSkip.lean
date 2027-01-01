import R5ZZoneBTRunRemap

/-! 在给定退出列前跳过若干闭合底树，后续普通名字仍是原扫描中出现的名字。 -/
set_option maxHeartbeats 1800000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
variable {p q r : ℕ} {v : Forest} {a : Column} {bs ts ds cs : List Column}

theorem in_segment (h : a ∈ segment p cs) : stays p a = true := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    rw [segment,List.takeWhile_cons] at h
    split at h
    · next l => rcases List.mem_cons.mp h with rfl|g;exact l;exact ih g
    contradiction

theorem Exit.mono (e : Exit p ts) (h : p ≤ q) : Exit q ts := fun _ l => (e _ l).trans_le h

theorem scan_past (h : ∀ a ∈ bs, stays p a = true) (e : Exit p ts)
    (m : v ∈ scan (r+bs.length) ts) : v ∈ scan r (bs ++ ts) := by
  induction bs using (measure List.length).wf.induction generalizing r with
  | h bs ih =>
    cases bs with
    | nil => exact m
    | cons a bs =>
      rw [List.cons_append,unfold_scan,R5ZBTZone.step]
      rw [List.length_cons,show r+(bs.length+1) = r+1+bs.length by omega] at m
      cases g : port a with
      | none => exact List.mem_append_right _ (ih bs (Nat.lt_succ_self _) (List.forall_mem_cons.mp h).2 m)
      | some q =>
        obtain rfl := port_iff.mp g
        have le : p ≤ q := of_decide_eq_true (h _ (.head _))
        let ds := bs.dropWhile (stays q)
        have w : segment q bs ++ ds = bs := List.takeWhile_append_dropWhile
        have z : Exit q (ds ++ ts) := by
          have k : Exit q ds := exit_drop _ _
          revert k;cases ds with
          | nil => intro;exact e.mono le
          | cons => exact fun k => k
        obtain ⟨u,b⟩ := split_segment (cs:=segment q bs) (fun _ l => in_segment l) z
        rw [← List.append_assoc,w] at u b
        have len := congrArg List.length w
        rw [List.length_append] at len
        dsimp only
        rw [u,b]
        apply List.mem_cons_of_mem
        apply ih ds (by change ds.length < bs.length+1;omega)
        · intro c a;apply h c;right;rw [← w];exact List.mem_append_right _ a
        rw [show r+1+(segment q bs).length+ds.length = r+1+bs.length by omega];exact m

theorem cut (p : ℕ) (cs : List Column) :
    segment p cs = segment (p+1) cs ++ segment p (cs.dropWhile (stays (p+1))) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [segment,segment,List.takeWhile_cons,List.takeWhile_cons,List.dropWhile_cons]
    by_cases h : stays (p+1) c = true
    · have y : stays p c = true := by
        cases c with
        | nil => contradiction
        | cons a => exact decide_eq_true (Nat.le_trans (Nat.le_succ p) (of_decide_eq_true h))
      rw [if_pos h,if_pos h,if_pos y,List.cons_append];exact congrArg _ ih
    rw [if_neg h,if_neg h,List.nil_append,segment,List.takeWhile_cons]

theorem unkid_width (r : ℕ) (bs : List Column) : (unkid r bs).cols.length = bs.length+1 := by
  rw [unkid,ker_map_cols,Tree.cols,Tree.cols,List.length_cons,List.length_map]
end R5ZZoneBTRun
