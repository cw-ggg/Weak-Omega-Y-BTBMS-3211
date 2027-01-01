import R5ZHeadWF
import R5ZRaiseNativeBT
import R5ZRaiseDescBT
import R5ZTreeSB
import R5ZCantorFiniteTree

/-! 两栈对齐中的原普通扫描与新普通扫描。 -/
set_option maxHeartbeats 2200000
namespace R5ZRaiseTagsBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaisedBT
open R5ZTreeBT (packet tree book packets raiseHead)
open R5ZTreeSB (tailNames scan_put)
open R5ZBTMaterial (paintAll)
open R5Z.Cantor (Named B Codec)
open R5Z.Cantor.Codec (forests forest_ready)
open R5Z.Cantor.Queries (Tagged)
open R5ZHeadWF (bFace)
variable {s t : Forward} {n : ℕ} {f : ℕ → ℕ} {cs ds : List Column} {b : Book}
  {d e h x y : Forest} {w : Layer}

noncomputable abbrev original (w : Layer) := w.kids.flatMap names ++ tailNames w.val

theorem gather_layers (s : Forward) (n : ℕ) (c : Column) :
    (R5ZZoneBTRun.row true s n c).2 = c.flatMap fun e => (read true (s ++ [some n]) (n+1) e.2.cols).2 := by
  induction c with
  | nil => rfl
  | cons e c ih => rw [List.flatMap_cons,← ih];rfl

theorem pair_append {ws us : List Layer} {xs ys : List Forest}
    (p : Paired (Charged b) ws xs) (q : Paired (Charged b) us ys) :
    Paired (Charged b) (ws ++ us) (xs ++ ys) := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h ih

theorem align (a : Align (Charged b) s t f n cs ds) (l : Link s t f) :
    scan s.length cs = (read true s n cs).2.flatMap original ∧
    Paired (Charged b) (read true s n cs).2 (scan t.length ds) := by
  induction a with
  | nil => exact ⟨rfl,.nil⟩
  | @keep s t f n cs ds es g k live inner _ ir it =>
    have u : port (src es) = none := by
      cases j : port (src es) with
      | none => rfl
      | some => rw [port_iff.mp j] at g;contradiction
    obtain ⟨ht,kt⟩ := it (l.push _)
    rw [List.length_append,List.length_singleton] at ht kt
    have rows : (src es).flatMap (fun e => scan (s.length+1) e.2.cols) =
          (R5ZZoneBTRun.row true s n (src es)).2.flatMap original ∧
        Paired (Charged b) (R5ZZoneBTRun.row true s n (src es)).2
          ((dst f es).flatMap (fun e => scan (t.length+1) e.2.cols)) := by
      rw [gather_layers,src,dst,List.flatMap_map,List.flatMap_map,List.flatMap_map]
      clear g k u live inner
      induction es with
      | nil => exact ⟨rfl,.nil⟩
      | cons e es ih =>
        obtain ⟨r,m⟩ := ir e (.head _) (l.push _)
        rw [List.length_append,List.length_singleton] at r m
        obtain ⟨j,z⟩ := ih (fun _ v => ir _ (.tail _ v))
        simp only [List.flatMap_cons,List.flatMap_append]
        exact ⟨congrArg₂ List.append r j,pair_append m z⟩
    rw [unfold_scan,R5ZBTZone.step,u,unfold_scan t.length,R5ZBTZone.step,k,read_cons,g]
    dsimp only
    rw [List.flatMap_append,rows.1,ht]
    exact ⟨rfl,pair_append rows.2 kt⟩
  | @gap s t f n cs ds p c as bs w live g inv charge ex ey _ ih =>
    obtain ⟨ht,kt⟩ := ih (l.skip _ _)
    have bl := charge.ready.shape.blocks
    rw [charge.ready.back] at bl
    have hi := R5ZTreeBT.put_high live.lt bl
    rw [inv] at hi
    obtain ⟨st,en⟩ := split_segment (List.forall_mem_cons.mp hi).2 ex
    obtain ⟨st',en'⟩ := split_paint (l.live live).lt bs ey
    simp only [skip,List.length_append,List.length_replicate] at ht kt
    have left := R5ZTreeSB.scan_append (fun _ m => of_decide_eq_true (hi _ m)) ex s.length
    rw [List.cons_append,List.length_cons,← inv,scan_put live.lt bl] at left
    rw [left,read_cons,g]
    simp only [st,en,readLayer,← inv,R5ZTreeBT.peel_put live.lt bl]
    rw [inv,List.length_cons,List.flatMap_cons,ht]
    refine ⟨rfl,?_⟩
    rw [unfold_scan,R5ZBTZone.step,show port (bare (f p)) = some (f p) from rfl]
    dsimp only
    rw [value,st',en',show bare (f p) :: paintAll t.length (f p) bs = paintAll t.length (f p) ([]::bs) from rfl,
      unpaint (l.live live).lt,paintAll,List.length_map,show t.length+1+bs.length = t.length+(bs.length+1) by omega]
    exact .cons ⟨charge,⟨bs,rfl⟩⟩ kt

theorem vals_eq (y : Forest) (s : y = fullHead (dropBase y)) : vals y = scan 1 y.cols.tail := by
  have v : vals y = values (dropBase y) := by unfold vals;rw [s];rfl
  rw [v,values_eq,names,unfold_scan];rfl

theorem scans (a : Raised b d y) :
    names d = (lifted d).2.flatMap original ∧ Paired (Charged b) (lifted d).2 (vals y) := by
  have t := align a.align start_link
  obtain ⟨cs,k⟩ := a.block.1.start
  have e : names d = scan 2 d.cols.tail := by rw [names_eq k,k,List.tail_cons]
  rw [e,vals_eq _ a.start];exact t

end R5ZRaiseTagsBT
