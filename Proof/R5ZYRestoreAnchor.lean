import R5ZYRestoreScan

/-! 逐列逆搬和三个首锚出口。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.YRestore
open OmegaY.Normalization Scale Table Machine R5Series
open OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
open Letter Letter.SupportY CrownThin LetterRun StrongRun
variable {s t v : Expr} {j i n : ℕ} {d : Word}

/-- 第 0 列空。其它列先写最低标，再从源列的第 2 格起作逆移。 -/
def projectRow (R : Sheet) : ℕ → Line
  | 0 => []
  | j+1 => some G :: ((row R (j+2)).drop 2).map inverseSlot

def project (R : Sheet) (n : ℕ) : Grid := (List.range n).map (projectRow R)

theorem first_slot (g : ReadPrefix t s n) : Slot (code s) 0 1 (some G) := by
  have b : BaseStrong (Dynamics.take s 2) := .inl g.init
  have e := b.thin.pre
  rw [code_take] at e
  have z := (take_same (code s) 2).symm.trans e
  exact ⟨(z (by decide : 1 < 2)).mpr (base_peak 0).bit,fun _ h => ((base_peak 0).high ((z (by decide : 1 < 2)).mp h)).1⟩

theorem projectRow_eq (g : ReadPrefix t s n) (w : n+1 ≤ len t) (l : j < n) :
    projectRow (input t.val) j = row (quickInput s) j := by
  cases j with
  | zero => rfl
  | succ j =>
    have r := (quickInput_ok s).shows (by rw [code_n,g.width];exact l : j+1 < (code s).n)
    have low : Slot (code s) 0 (j+1) (some G) := by
      rcases Nat.eq_zero_or_pos j with rfl|h
      · exact first_slot g
      exact g.early (by omega) l
    rw [projectRow,row,List.range_succ_eq_map,List.range_succ_eq_map,row,List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map,List.drop_succ_cons,List.drop_zero,strength_of_slot r low]
    apply congrArg (List.cons (some G))
    apply List.map_congr_left
    intro i m
    have e := List.mem_range.mp m
    exact (strength_of_slot r (g.rows (Nat.succ_pos i) (Nat.succ_lt_succ e) l
      (cell_slot (by omega : j+2 < len t) (i+2)))).symm

theorem project_eq (g : ReadPrefix t s n) (w : n+1 ≤ len t) :
    project (input t.val) n = rows (quickInput s) := by
  rw [project,rows,(quickInput_ok s).len,code_n,g.width]
  exact List.map_congr_left fun _ m => projectRow_eq g w (List.mem_range.mp m)

/-- 在已逆移的表中找最后一个非空格。 -/
theorem parent_rows {q : ℕ} (p : (code s).Child q i) :
    parent (LetterRun.restore (rows (quickInput s))) i = q := by
  have l : i < len s := by rw [←code_n];exact bound p.path.choose_spec
  have a := (restore_records (quickInput_ok s)).shows (l.trans_eq (code_n _).symm)
  have e : cell (LetterRun.restore (rows (quickInput s))) i = cell (input s.val) i := by
    funext k
    exact strength_of_slot a (cell_slot l k)
  unfold parent
  rw [e]
  exact parent_eq l p

def close (w : Word) (R : Sheet) (n : ℕ) (a : Grid) : Word :=
  let u := decode a
  if w.length = n+1 then u else
  if num w (n+1) = 5 then u ++ [4] else
  let i := bad R (n+1) - 1
  let p := parent R (n+1) - 1
  let q := parent (LetterRun.restore a) i
  u ++ [num u p + 1 + num u i - num u q]

theorem close_eq (g : ReadPrefix t s n) (r : ReturnAt t s n v) :
    close t.val (input t.val) n (project (input t.val) n) = v.val := by
  rw [project_eq g r.width,close,decode_rows (quickInput_ok s)]
  rcases r with ⟨e,rfl⟩|⟨l,k,y⟩|⟨l,k,a,p,q,b,h,z,y⟩
  · rw [if_pos e]
  · rw [if_neg l.ne',if_pos k,y]
  have c := g.cut
  rw [if_neg l.ne',if_neg k,bad_eq (by omega) l b,parent_eq l h]
  simp only [Nat.add_sub_cancel,parent_rows z,y]

def anchorY (d : Word) : Word :=
  let w := 1 :: 2 :: d
  let R := input w
  let n := seek w R 2 (w.length - 3)
  close w R n (project R n)

theorem anchor_eq (h : AnchorY d v) : anchorY d = v.val := by
  obtain ⟨t,s,n,e,g,r⟩ := h
  have c := g.cut
  have l := r.width
  have b : 2+1+(t.val.length-3) = len t := by unfold len at *;omega
  unfold anchorY
  dsimp only
  rw [←e,seek_eq g r le_rfl c b,close_eq g r]

end R5Z.YRestore
