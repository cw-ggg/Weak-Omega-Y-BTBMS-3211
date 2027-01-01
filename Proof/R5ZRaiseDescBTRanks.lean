import R5ZRaiseDescBTStable
set_option maxHeartbeats 1900000
namespace R5ZRaiseDescBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaisedBT
open R5ZTreeBT (head low layer tree packet book raiseHead Blocks)
open R5Z.Cantor (Named)
open R5ZBTMaterial (paintAll)
variable {d e y h : Forest} {cs ds bs : List Column} {c : Column} {p q r i n : ℕ}
  {s t : Forward} {f : ℕ → ℕ} {w : Layer} {b : Book}

open Classical in
noncomputable def rank (d : Forest) := 2 * size d + if Fix d.cols.tail then 1 else 0

theorem rank_lt (a : size h < size d) : rank h < rank d := by
  unfold rank;split_ifs <;> omega

theorem highRank (u : Supplied d) (k : h ∈ (book d).high) :
    RealHead h ∧ h < d ∧ rank h < rank d := by
  obtain ⟨_,_,r⟩ := raise u
  exact ⟨R5ZTreeBT.book_real u k,high_lt u k,rank_lt (highSize r k)⟩

theorem tieStable (r : Raised b d y) (u : RealHead d) (a : Interior y)
    (k : e ∈ scanLetters y) (m : h ∈ Named.heads (tree e)) (lt : rank d ≤ rank h) :
    Stable d ∧ scanLetters y = [h] ∧ h = lift y ∧ rank h = rank d ∧ (book d).high = [] := by
  have v := (r.read u (r.local_iff.mpr a)).1
  obtain ⟨x,rfl⟩ := R5ZPaste.check_iff.mp (local_iff.mp (r.local_iff.mpr a))
  have t := treeSize ((valid_iff.mp v).2.1 _ k) m
  have z := alignBound r.align start_link
  have le : size x.val.val ≤ size d := z.1
  rcases letterSize (r.strong u).1 k with g|⟨g,eq,w,oneLetter⟩
  · exfalso;apply lt.not_gt;apply rank_lt;rcases t with t|rfl <;> omega
  rcases t with t|rfl
  · exfalso;apply lt.not_gt;apply rank_lt;omega
  rcases le.eq_or_lt with j|j
  case inr => exfalso;apply lt.not_gt;apply rank_lt;omega
  have n : d.cols.tail ≠ [] := by
    intro b;rw [(r.strong u).2.mpr b] at k;contradiction
  have clean : ClearPairs d.cols.tail := clearOfNone (s:=[none,some 0]) (n:=1)
    (fun _ m => ((z.2 _ m).2.ne j))
  have high : twice 1 ∉ d.cols.tail := fun m => w (List.mem_of_mem_tail
    (doubleKept r.align start_link ⟨0,rfl⟩ rfl (outer u) m))
  have zero : ¬ Fix (lift x.val.val).cols.tail := capFixed _
  have value : rank h = 2 * size d := by
    rw [rank,if_neg (eq.symm ▸ zero),g,j,add_zero]
  have no : ¬ Fix d.cols.tail := by
    intro one;rw [value,rank,if_pos one] at lt;omega
  refine ⟨⟨n,high,no,clean⟩,oneLetter,eq,by rw [value,rank,if_neg no,add_zero],?_⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t mt
  have g := (Named.covers R5Z.Cantor.Codec.forest_ready (R5ZTreeBT.input_packets u.1)).high t
  obtain ⟨v,k,q⟩ := List.mem_flatMap.mp (g.mp mt)
  obtain ⟨w,l,rfl⟩ := List.mem_map.mp k
  obtain ⟨e,j,_⟩ := owner (R5ZTreeBT.supplied_packets u.1 l).2.1 q
  exact noneOfClear clean e ⟨w,l,j⟩

theorem upperRank (r : Raised b d y) (u : RealHead d) (a : Interior y) (f : ¬ Stable d)
    (k : e ∈ scanLetters y) (m : h ∈ Named.heads (tree e)) : RealHead h ∧ rank h < rank d := by
  refine ⟨((r.read u (r.local_iff.mpr a)).1.trees k).2 h m,lt_of_not_ge ?_⟩
  intro inv;exact f (tieStable r u a k m inv).1

theorem drop (r : Raised b d y) (u : RealHead d) (a : Interior y) (f : ¬ Stable d)
    (k : Calls d (scanLetters y) h) : RealHead h ∧ rank h < rank d := by
  rcases k with m|⟨e,k,m⟩
  · have t := highRank u.1 m;exact ⟨t.1,t.2.2⟩
  exact upperRank r u a f k m

theorem dropSyntax (r : Raised b d y) (u : RealHead d)
    (a : Valid (scanLetters y)) (j : joinLetters (scanLetters y) = y) (f : ¬ Stable d)
    (k : Calls d (scanLetters y) h) : RealHead h ∧ rank h < rank d :=
  drop r u ((read_iff r u).mpr ⟨a,j⟩) f k

end R5ZRaiseDescBT
