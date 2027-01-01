import R5ZRaiseImageBTMatch
set_option maxHeartbeats 2100000
namespace R5ZRaiseImageBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZRaisedBT R5ZRaiseDescBT
open R5ZTreeBT (book depth raiseHead)
open R5Z.Cantor hiding pair
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5ZRenameBT (On Graph Result)
variable {d e y z : Forest} {S : List Forest} {w : List Forest} {b : Book}
open R5ZTreeBT (packet nilT)
variable {l : Layer} {ls : List Layer} {xs : List Forest}

theorem price_positive (q : Legal b) (p : Charged b l y) (g : Positive y) : packet l ≠ nilT := by
  intro h
  have r := p.ready.back;rw [h] at r;subst l
  obtain ⟨_,⟨z,rfl⟩,j⟩ := plain_price q.order.old p
  change Across _ .zero _ at j
  have eq : (forests.read (B.raw z)).term = .zero := by generalize (forests.read (B.raw z)).term = t at j ⊢;cases j;rfl
  have rank := (forests_ok.read z).2
  rw [eq] at rank
  obtain ⟨bs,t⟩ := g
  have pos := (R5ZFan.nonempty (x:=z)).mp (by intro e;rw [show B.raw z = Tree.empty from e] at t;contradiction)
  exact pos.ne rank

def Solid (l : Layer) := R5ZGraftBT.Prepared l ∧ packet l ≠ nilT

theorem invert_values (q : Legal b) (n : Codec.Native B xs) (g : Good xs)
    (a : forests.directory xs ⊆ labels (b.old.length + b.high.length)) :
    ∃ ls, Paired (Charged b) ls xs ∧ ∀ l ∈ ls, Solid l := by
  have f (y) (m : y ∈ xs) : ∃ l, (Charged b l y ∧ Positive y) ∧ Solid l := by
    obtain ⟨x,rfl⟩ := n y m
    obtain ⟨l,p,v,_⟩ := price_inverse q x (fun _ h => a (Table.inside.mpr ⟨_,List.mem_map_of_mem m,h⟩))
    exact ⟨l,⟨p,g _ m⟩,v,price_positive q p (g _ m)⟩
  clear n g a
  induction xs with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons y xs ih =>
    obtain ⟨l,p,u⟩ := f y (.head _)
    obtain ⟨ls,r,v⟩ := ih (fun _ m => f _ (.tail _ m))
    exact ⟨l::ls,.cons p r,List.forall_mem_cons.mpr ⟨u,v⟩⟩

abbrev cost (ls : List Layer) := (ls.map R5ZTreeBT.budget).sum

theorem batch_of_solid (s : ∀ l ∈ ls, Solid l) : Batch (cost ls) ls := by
  refine ⟨?_,fun _ m => (s _ m).1.data,fun _ m => (s _ m).2⟩
  intro l m
  have k := (s _ m).1.2.2
  exact (R5ZTreeBT.height_packet (es:=l.kids) (fun _ j =>
    ⟨(k _ j).1,R5ZTreeBT.height_tree (k _ j).1⟩) l.val).trans
      (List.le_sum_of_mem (List.mem_map_of_mem (f:=R5ZTreeBT.budget) m))

theorem demote_values (s : ∀ l ∈ ls, Solid l) (p : Paired (Charged b) ls xs) :
    R5ZTreeBT.demote (cost ls) b xs = some ls := by
  have j := batch_of_solid s
  rw [R5ZTreeBT.demote,p.back,Option.map_some,List.map_map]
  apply congrArg some;apply Eq.trans _ (List.map_id _);apply List.map_congr_left
  intro l m;rw [Function.comp_apply,R5ZTreeBT.back_eq (j.depth l m),(j.ready l m).back,id_eq]

theorem upper_values (t : Valid w) :
    Codec.Native B (vals (joinLetters w)) ∧ Good (vals (joinLetters w)) ∧
      forests.directory (vals (joinLetters w)) = atoms (dropBase (joinLetters w)) := by
  obtain ⟨g,s,_⟩ := t.decode
  obtain ⟨x,j⟩ := R5ZPaste.check_iff.mp g
  rw [j] at s ⊢
  have u := real s
  have r := (original_run u.1 (clear_body _)).2.2.2
  have st : x.val.val = fullHead (dropBase x.val.val) := by
    conv_lhs => rw [← R5ZPaste.node_cols x.val.val,(regular_tail s).1]
    rfl
  rw [decode_encode st] at r
  have a : vals x.val.val = values (rebuildHead x.val.val) := by
    rw [vals,r,List.map_map];exact List.map_id _
  rw [a,support_eq,(from_table s).2.1];exact ⟨native u.1,positive _,rfl⟩
end R5ZRaiseImageBT
