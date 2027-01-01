import R5ZRaisedBT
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

/- 普通弱区整片计一，其余各列计二并叠加所有槽内的可见量。 -/
def countStep : (xs : List Column) → (∀ ys, mass ys < mass xs → ℕ) → ℕ
  | [], _ => 0
  | a::xs, recu => match port a with
    | some x => 1 + recu (xs.dropWhile (stays x)) (by
        have := segment_mass x xs; have := rest_lt a xs; omega)
    | none => 2 + (a.pmap (fun slot m => recu slot.2.cols (inner_lt m xs)) (fun _ m => m)).sum +
        recu xs (rest_lt a xs)

def vis := bounded mass countStep
def rowSize (a : Column) := (a.map (fun slot => vis slot.2.cols)).sum
def size (d : Forest) := vis d.cols.tail

theorem nil : vis [] = 0 := rfl

theorem keep (u : port c = none) : vis (c::cs) = 2 + rowSize c + vis cs := by
  rw [vis,bounded_eq,countStep,u,List.pmap_eq_map];rfl

theorem weak (p : ℕ) (cs : List Column) :
    vis (bare p :: cs) = 1 + vis (cs.dropWhile (stays p)) := by
  rw [vis,bounded_eq,countStep];rfl

theorem pos (a : cs ≠ []) : 0 < vis cs := by
  obtain ⟨c,cs,rfl⟩ := List.exists_cons_of_ne_nil a
  cases g : port c with
  | none => rw [keep g];omega
  | some p => rw [port_iff.mp g,weak];omega

theorem add (hi : ∀ j, bare j ∈ bs → p ≤ j) (ex : Exit p cs) :
    vis (bs ++ cs) = vis bs + vis cs := by
  induction bs using (measure List.length).wf.induction with
  | h bs ih =>
    cases bs with
    | nil => rw [List.nil_append,nil,zero_add]
    | cons a bs =>
      rw [List.cons_append]
      cases g : port a with
      | none => rw [keep g,keep g,ih bs (Nat.lt_succ_self _) (fun j m => hi j (.tail _ m))];omega
      | some j =>
        obtain rfl := port_iff.mp g
        have l := hi j (.head _)
        have z : Exit j (bs.dropWhile (stays j) ++ cs) := by
          have k := exit_drop j bs
          revert k;cases bs.dropWhile (stays j) with
          | nil => exact fun _ => ex.mono l
          | cons => exact fun k => k
        have a := (split_segment (cs:=segment j bs) (fun _ m => in_segment m) z).2
        rw [← List.append_assoc,segment,List.takeWhile_append_dropWhile] at a
        rw [weak,weak,a,ih _ (drop_lt j _ _) (fun i m => hi i (.tail _ ((List.dropWhile_suffix _).subset m))),add_assoc]

theorem add_above (hi : ∀ a ∈ bs, stays p a = true) (ex : Exit p cs) :
    vis (bs ++ cs) = vis bs + vis cs :=
  add (fun _ m => of_decide_eq_true (hi _ m)) ex

theorem mappedPort (f : ℕ → ℕ) (u : port c = none) : port (Tree.mapCol f c) = none := by
  cases c with
  | nil => rfl
  | cons e es =>
    obtain ⟨j,⟨xs⟩⟩ := e
    cases es <;> cases xs <;> first | rfl | contradiction

theorem mapSize (g : StrictMono f) (cs : List Column) : vis (cs.map (Tree.mapCol f)) = vis cs := by
  induction cs using (measure mass).wf.induction with
  | h cs ih =>
    cases cs with
    | nil => rfl
    | cons a cs =>
      rw [List.map_cons]
      cases u : port a with
      | none =>
        rw [keep (mappedPort f u),keep u,ih cs (rest_lt _ _)]
        have k : rowSize (Tree.mapCol f a) = rowSize a := by
          rw [rowSize,rowSize,treeMapCol_eq_map,List.map_map]
          congr 1
          apply List.map_congr_left
          intro e m
          change vis (Tree.map f e.2).cols = _
          rw [ker_map_cols,ih _ (inner_lt m cs)]
        rw [k]
      | some j =>
        obtain rfl := port_iff.mp u
        have a : stays (f j) ∘ Tree.mapCol f = stays j := by
          funext c;cases c with
          | nil => rfl
          | cons e es =>
            change decide (f j ≤ f e.1) = decide (j ≤ e.1)
            simp [g.le_iff_le]
        rw [show Tree.mapCol f (bare j) = bare (f j) from rfl,weak,weak,List.dropWhile_map,a]
        exact congrArg (1+·) (ih _ (by change mass _ < mass _;have := rest_lt (bare j) cs;have := segment_mass j cs;omega))

theorem mapRow (g : StrictMono f) (c : Column) : rowSize (Tree.mapCol f c) = rowSize c := by
  rw [rowSize,rowSize,treeMapCol_eq_map,List.map_map]
  congr 1;apply List.map_congr_left
  intro e _;change vis (Tree.map f e.2).cols = _;rw [ker_map_cols,mapSize g]

theorem pairSize (p : ℕ) (cs : List Column) : vis (pair p :: cs) = 2 + vis cs := by
  rw [keep (show port (pair p) = none from rfl),show rowSize (pair p) = 0 from rfl]

end R5ZRaiseDescBT
