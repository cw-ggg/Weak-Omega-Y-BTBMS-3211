import R5ZEvenFamilyRows
import R5ZEvenYNested
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace R5ZNestWrite
open R5Z R5Z.Fee R5Z.Outer R5ZStableScanY R5ZTipCompress
open R5ZEvenY (childOf host render block highRows highStep spine reindexed move place payload recordsAt)
open R5ZEvenFamily (original physical highLine rootLine)
open R5ZStableLineY (strict evenRow)
open OmegaY.Normalization.Scale Table

def records (n : ℕ) : List Symbol := recordsAt 3 1 ++ [[entry 4 (bare 4 0)]] ++
  List.replicate n [entry 5 secondRow]

theorem body (n : ℕ) : payload (YSide.encode ((original n).map Int.ofNat)) = some (original n) := by
  have pos : ((original n).map Int.ofNat).all (fun x => decide (0 ≤ x)) = true := by
    simp [List.all_eq_true]
  have back : ((original n).map Int.ofNat).map Int.toNat = original n := by
    simp [List.map_map,Function.comp_def]
  have tail : ((original n).drop 3).all (fun x => decide (4 < x)) = true := by
    change (8 :: List.replicate n (13 : ℕ)).all _ = true
    simp
  have e : (YSide.encode ((original n).map Int.ofNat)).map Equiv.intEquivNat.symm =
      (original n).map Int.ofNat := by simp [YSide.encode,List.map_map,Function.comp_def]
  simp only [payload,e,pos,back,tail,show (original n).take 3 = [1,2,4] from rfl]
  rfl

theorem move_high (k : ℕ) : move 4 (highLine k) =
    [some secondRow,some secondRow] ++ List.replicate k none := by
  change List.map (Option.map (Addr.map (place 4)))
      ([some secondRow,some secondRow] ++ List.replicate k none) = _
  rw [List.map_append,List.map_replicate];rfl

theorem strict_high (k : ℕ) : strict (reindexed 3 4 (highLine k)) = [entry 5 secondRow] := by
  have empty_tail (i : ℕ) : ((List.replicate k (none : Option Addr)).zipIdx i).filterMap
      (fun a => a.1.map (entry a.2)) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro a ha
    rw [(List.mem_replicate.mp (List.fst_mem_of_mem_zipIdx ha)).2];rfl
  rw [reindexed,move_high,List.filterMap_reverse,List.zipIdx_append,List.filterMap_append,
    empty_tail,List.append_nil];rfl

theorem high_rows (n : ℕ) : highRows 3 4 [childOf (original n)] = some (evenRow 3 ::
    (rootLine :: (List.range n).map highLine).map (reindexed 3 4)) := by
  rw [childOf,empty,highRows,List.foldr_cons,highStep]
  simp only [show (two.val == 2) = true from rfl,guard,Option.pure_def,Option.bind_eq_bind,
    Option.bind_some,body,spine,(physical n).1,List.foldr_nil,List.append_nil,if_true]
  rfl

theorem rendered (n : ℕ) : render 3 [host [] [childOf (original n)]] = some (records n) := by
  apply R5ZEvenY.render_one
  change (highRows 3 4 [childOf (original n)]).bind (fun r =>
      some (([[entry 2 publicRow]] ++ r).map strict)) = _
  rw [high_rows,Option.bind_some,List.singleton_append,List.map_cons,List.map_cons,List.map_cons,
    List.map_cons,List.map_map,List.map_map]
  have e : (strict ∘ reindexed 3 4) ∘ highLine = fun _ => [entry 5 secondRow] := funext strict_high
  rw [e,List.map_const',List.length_range];rfl
end R5ZNestWrite
