import R5ZRaiseImageBTAlign
import R5ZRaiseDescBT
/-! convert.cpp 的 decodeHead。普通片不压名时，补空根就是原名表中的实际入口。 -/
set_option maxHeartbeats 2100000
-- 本模块的普通切口论证据 ../raised-bt-stable/R5ZStableBTDecode.lean 改写。
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaiseDescBT R5ZRaisedBT
open R5ZBTMaterial (paintAll)
open R5ZRenameBTFull (paint_up)
variable {d e y : Forest} {cs ds : List Column} {s t : Forward} {n : ℕ} {f : ℕ → ℕ}

abbrev decodeHead (d : Forest) : Forest := .node ([] :: d.cols.tail.map (Tree.mapCol Nat.pred))

theorem decode_encode (r : y = fullHead (dropBase y)) : decodeHead (rebuildHead y) = y := by
  rw [decodeHead,rebuildHead,body,Tree.cols,List.tail_cons,List.map_map,
    show Tree.mapCol Nat.pred ∘ Tree.mapCol Nat.succ = id from funext pred_col,List.map_id]
  exact r.symm

def Original (d : Forest) (w : Layer) (y : Forest) := w = plain y ∧ y ∈ values d

theorem original_cols (a : Align (Original d) s t f n cs ds) (v : Next s f)
    (k : t.length+1 = s.length) : ds.map (Tree.mapCol Nat.succ) = cs := by
  induction a with
  | nil => rfl
  | @keep s t f n cs ds es _ _ l _ _ ir it =>
    have eq : (t ++ [some n]).length+1 = (s ++ [some n]).length := by simp [k]
    rw [List.map_cons,it (v.push k) eq,treeMapCol_eq_map,dst,List.map_map]
    congr 1;apply List.map_congr_left
    intro e m
    have j : Tree.map Nat.succ e.2.2 = e.2.1 := by
      rw [← R5ZPaste.node_cols (Tree.map Nat.succ _),ker_map_cols,ir e m (v.push k) eq,R5ZPaste.node_cols]
    change (f e.1+1,Tree.map Nat.succ e.2.2) = (e.1,e.2.1)
    rw [v _ (l _ m),j]
  | @gap s t f n cs ds p c xs ys w l _ inv rel _ _ _ ih =>
    obtain ⟨rfl,_⟩ := rel
    obtain ⟨rfl,rfl⟩ := List.cons.inj (show bare p :: paintAll s.length p ys = c::xs from inv)
    have eq : (skip t (ys.length+1)).length+1 = (skip s ((paintAll s.length p ys).length+1)).length := by
      simp only [skip,paintAll,List.length_append,List.length_replicate,List.length_map];omega
    have z := ih (fun i a => v i (unskip a)) eq
    have g := paint_up (a:=t.length) (r:=0) (by omega) (f p) 1 ys
    rw [show shiftVal 0 1 = Nat.succ by funext x;simp [shiftVal],Nat.succ_eq_add_one,v p l,k] at g
    rw [List.map_cons,List.map_append,z,g,show Tree.mapCol Nat.succ (bare (f p)) = bare (f p+1) from rfl,v p l]

theorem original_run (u : Supplied d) (h : ClearPairs d.cols.tail) :
    pack d (values d) = some (decodeHead d) ∧ AtRoot (Original d) d (decodeHead d) ∧
    rebuildHead (decodeHead d) = d ∧ (extractZones false (decodeHead d)).2 = (values d).map plain := by
  have a : Paired (Original d) (lifted d).2 (values d) := by
    rw [layers u h,Paired,List.forall₂_map_left_iff]
    exact List.forall₂_iff_get.mpr ⟨rfl,fun _ i _ => ⟨⟨rfl,List.getElem_mem i⟩,positive d _ (List.getElem_mem i)⟩⟩
  have len : (values d).length = (lifted d).2.length := a.length_eq.symm
  obtain ⟨y,g,r,_⟩ := lift_again u (positive d) len
  obtain ⟨start,b⟩ := installed u a g
  have eq : rebuildHead y = d := by
    have next : Next [none,some 0] (·-1) := by
      intro i m;have l : i < 2 := m.lt
      by_cases z : i = 0
      · subst i;obtain ⟨_,e⟩ := m;simp at e
      change i-1+1 = i;omega
    obtain ⟨cs,k⟩ := u.1.start
    rw [rebuildHead,body,original_cols b next rfl,k,List.tail_cons,← k,R5ZPaste.node_cols]
  have j := decode_encode start;rw [eq] at j
  rw [j];exact ⟨g,b,eq,by rw [r]⟩

end R5ZRaiseImageBT
