import R5ZRaisedBTSender
set_option maxHeartbeats 1800000
namespace R5ZRaisedBT
open R5ZTreeBT hiding origin
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t a b : T} {es : List Forest}

variable {x y : Cut} {stk : Stack} {f : Forward}


open R5ZBTAdmit (spot spot_resolve first_spot pos_num after_spot spot_col positive)

theorem anchor_pair (h : Admission x y d) (z : Context d stk (pair p::cs)) (ne : cs ≠ [])
    (pos : 0 < stk.length) :
    ∃ b o, y.val.val.colAt o = some (pair (raised b p)) ∧ o.num 0 = stk.length+1+b ∧
      (after y.val.val o).cols = moved b cs ∧
      o.resolve 0 x.val.val.cols.length = some (R5ZFan.outer x.val.val.cols.length) := by
  have a := z 1 _ (visit_iff.mpr ⟨[],pair p,cs,rfl,.inr ⟨ne,rfl⟩⟩)
  simp only [Mark.extend,List.map_nil,List.append_nil] at a
  obtain ⟨c,_,n,_,t,v⟩ := locate (π:=[]) (E:=d) rfl a
  change c.num 0 = 0+stk.length at n
  have l : 0 < c.num 0 := by omega
  have m := (Tree.mem_colAddrs_iff _ _).mpr (by rw [t];rfl)
  have r := spot_resolve x.val.val (root_resolve l)
  rw [first_spot,Nat.add_zero] at r
  refine ⟨x.val.val.cols.length-1,spot x.val.val c,?_,?_,?_,r⟩
  · rw [h.2.2,spot_col,t];rfl
  · rw [pos_num (positive h.1),n,Nat.zero_add]
  rw [h.2.2,after_spot _ m,v,ker_shift_node];rfl

theorem lift_at (h : Admission x y d) (z : Context d stk (pair p::cs)) (ne : cs ≠ []) (pos : 0 < stk.length) :
    ∃ o q, o.resolve 0 x.val.val.cols.length = some (R5ZFan.outer x.val.val.cols.length) ∧ Locs y o q (peel (stk.length+1) p (pair p::segment p cs)) := by
  obtain ⟨b,o,t,n,e,res⟩ := anchor_pair h z ne pos
  let q := raised b p
  let ts := (moved b cs).dropWhile (stays q)
  let bs := pair q::segment q (moved b cs)
  have eq : (localSuffix y.val.val o).cols = bs ++ ts := by
    have m := (Tree.mem_colAddrs_iff _ _).mpr (by rw [t];rfl)
    rw [R5ZBTAdmit.suffix_split m,Tree.cols,R5Z.Phys.raw,t,Option.getD_some]
    change pair q :: (after y.val.val o).cols = _
    rw [e];unfold bs ts;rw [List.cons_append,segment,List.takeWhile_append_dropWhile]
  have hi : ∀ a ∈ bs, stays q a = true := List.forall_mem_cons.mpr
    ⟨decide_eq_true le_rfl,fun _ m => in_segment m⟩
  obtain ⟨k,w⟩ := strip (exit_drop _ _) hi eq (fun _ _ u => by rw [← (List.cons.inj u).1];rfl)
  generalize peel (o.num 0) q bs = a at k w
  have a1 : bs = moved b (pair p::segment p cs) := by unfold bs q;rw [move_seg];rfl
  have l : p < stk.length+1 := by
    have g : q < o.num 0 := parent_lt (std_inL y.val.property).1 (k:=0) (by rw [parents,t];rfl)
    unfold q raised shiftVal at g;split at g <;> omega
  rw [n,shift_put (Nat.succ_pos _) b p,a1] at k
  have a2 := moved_inj b k
  rw [← a2,peel_put l w.blocks];exact ⟨_,_,res,w⟩

theorem origin_pos (pos : 0 < stk.length) (z : Context d stk cs) (l : f.length = stk.length+1)
    (m : w ∈ (read true f n cs).2) :
    ∃ v a ds p, 0 < List.length v ∧ Context d v (a::ds) ∧ trigger true a = some p ∧
      w = peel (v.length+1) p (a::segment p ds) := by
  induction cs using (measure mass).wf.induction generalizing f stk n with
  | h cs ih =>
    cases cs with
    | nil => rw [read_nil] at m;contradiction
    | cons c cs =>
      rw [read_cons] at m
      cases e : trigger true c with
      | none =>
        rw [e] at m
        rcases List.mem_append.mp m with u|u
        · obtain ⟨⟨p,F⟩,a,r⟩ := row_in (s:=f) (n:=n) (c:=c) u
          obtain ⟨es,ds,v⟩ := List.append_of_mem a
          exact ih _ (inner_lt a cs) (by simp) (z.inner v) (by simp [l]) r
        exact ih _ (rest_lt c cs) (by simp) (Context.tail (ds:=[c]) z) (by simp [l]) u
      | some p =>
        rw [e] at m
        rcases List.mem_cons.mp m with rfl|u
        · exact ⟨_,_,_,_,pos,z,e,by rw [l];rfl⟩
        have eq : (c :: segment p cs) ++ cs.dropWhile (stays p) = c :: cs := by
          rw [List.cons_append,segment,List.takeWhile_append_dropWhile]
        rw [← eq] at z
        have q : mass (cs.dropWhile (stays p)) < mass (c::cs) := by
          have := rest_lt c cs;have := segment_mass p cs;omega
        exact ih _ q (by simp) z.tail (by simp only [skip,List.length_append,List.length_map,List.length_replicate];omega) u

end R5ZRaisedBT
