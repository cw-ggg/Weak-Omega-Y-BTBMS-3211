import R5ZStableLineYMass
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZStableLineY
open R5Z R5Z.Outer R5Z.OY R5Z.Fee R5Z.Failure R5ZStableScanY
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {x i j d : ℕ}

variable {xs pre : List ℕ}
open R5Z.Fee.Pieces R5Z.Failure.FeeStar

theorem private_value (z d : ℕ) :
    (fillChild z ⟨ground,secondRow,level d,none⟩ (copyRow z)).bind (save (profile (d+8))) =
      some (d+8+5) := by
  rw [fillChild,if_pos rfl,Option.bind_some]
  change some (1+1+2+5+(d+8-4)) = _
  congr 1;omega

theorem private_values (z d n : ℕ) :
    (List.replicate n (copyRow z)).mapM (fun a =>
      (fillChild z ⟨ground,secondRow,level d,none⟩ a).bind (save (profile (d+8)))) =
      some (List.replicate n (d+8+5)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.mapM_cons,private_value,Option.bind_eq_bind,Option.bind_some,ih];rfl

theorem write_private (z d n : ℕ) :
    writeBlock z (tree d (n+1)) = some ((d+1+8) :: List.replicate n (d+1+8+5)) := by
  rw [writeBlock,charge d n [] rfl,Option.bind_eq_bind,Option.bind_some,render_eq]
  simp only [List.length_nil,List.replicate_zero,List.append_nil]
  have a : fillRoot [Outer.entry 2 (level (d+1))] = some ⟨ground,secondRow,level (d+1),none⟩ := by
    simp [fillRoot,Outer.entry,level]
  rw [decode,a,Option.bind_eq_bind,Option.bind_some,root_value,Option.bind_eq_bind,Option.bind_some,private_values];rfl

theorem write_even (z : ℕ) : writeBlock z branch = some [8,13] := by
  have h : put branch = some ⟨0,0,1⟩ := by rfl
  rw [writeBlock,h,Option.bind_eq_bind,Option.bind_some,render_eq]
  change decode z [[Outer.entry 2 (level 0)],[Outer.entry z secondRow]] = _
  have a : fillRoot [Outer.entry 2 (level 0)] = some ⟨ground,secondRow,level 0,none⟩ := rfl
  have e : [Outer.entry z secondRow] ≠ copyRow z := by simp [copyRow]
  simp only [decode,a,Option.bind_eq_bind,Option.bind_some,root_value,List.mapM_cons,fillChild,if_neg e,if_true]
  rfl

theorem drop_num (h : x < len s) : s.val.drop x = num s.val x :: s.val.drop (x+1) := by
  rw [val_num h,List.drop_eq_getElem_cons h]

theorem private_trace (a : Input s) (r : Root s x) (v : 8 < num s.val x)
    {L : List (ℕ × ℕ)} (p : Replicas (code s) (copyRow x) i L j)
    (b : L.all (fun z => z.2 == z.1+1)) :
    j = i+L.length ∧
    s.val.drop i = List.replicate L.length (num s.val x + 5) ++ s.val.drop j ∧
    (i < j → ¬lastPublic s.val (j-1)) := by
  induction p with
  | nil => exact ⟨rfl,rfl,fun t => (Nat.lt_irrefl _ t).elim⟩
  | @cons y z t R w _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at b
    obtain rfl : z = y+1 := eq_of_beq b.1
    obtain ⟨l,k,h⟩ := ih b.2
    have n : y < len s := w.nonempty.trans_le (w.bound.trans_eq (code_n _))
    refine ⟨by rw [List.length_cons];omega,?_,?_⟩
    · rw [drop_num n,copy_value a r v w.starts,k,List.length_cons,List.replicate_succ,List.cons_append]
    intro m
    rcases (show y+1 ≤ t by omega).eq_or_lt with e|e
    · rw [←e,Nat.add_sub_cancel,lastPublic,symbol_eq,w.starts]
      have u : ¬level 1 ≤ publicRow := (level_mono (by decide : 0 < 1)).not_ge
      simp [biggest,symbol_eq,w.starts,copyRow,Outer.entry,u]
    exact h e
end R5ZStableLineY
