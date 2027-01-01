import R5ZStableBTSelf

/-! convert.cpp 的 decodeHead。普通片不压名时，补空根就是原名表中的实际入口。 -/
set_option maxHeartbeats 2100000
namespace R5ZStableBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaiseDescBT R5ZRaisedBT
open R5ZBTMaterial (paintAll)
open R5ZRenameBTFull (paint_up)
variable {d e y : Forest} {cs ds : List Column} {s t : Forward} {n : ℕ} {f : ℕ → ℕ}

def decodeHead (d : Forest) : Forest := .node ([] :: d.cols.tail.map (Tree.mapCol Nat.pred))

theorem decode_encode (r : y = fullHead (dropBase y)) : decodeHead (encodeHead y) = y := by
  rw [decodeHead,encodeHead,Tree.cols,List.tail_cons,List.map_map,
    show Tree.mapCol Nat.pred ∘ Tree.mapCol Nat.succ = id from funext pred_col,List.map_id]
  exact r.symm

def Original (d : Forest) (w : Layer) (y : Forest) := w = plain y ∧ y ∈ values d

theorem original_order (u : Supplied d) (h : ClearPairs d.cols.tail) : Preserves (Original d) := by
  constructor
  · rintro _ y ⟨rfl,m⟩;exact R5ZTreeBT.prepared u (by rw [layers u h];exact List.mem_map_of_mem m)
  rintro _ x _ y ⟨rfl,_⟩ ⟨rfl,_⟩
  change R5Z.Cantor.Named.Before (.tail x) (.tail y) ↔ _
  exact ⟨by intro g;cases g;assumption,.low⟩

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
    encodeHead (decodeHead d) = d ∧ (extractZones false (decodeHead d)).2 = (values d).map plain := by
  have a : Paired (Original d) (lifted d).2 (values d) := by
    rw [layers u h,Paired,List.forall₂_map_left_iff]
    exact List.forall₂_iff_get.mpr ⟨rfl,fun _ i _ => ⟨⟨rfl,List.getElem_mem i⟩,positive d _ (List.getElem_mem i)⟩⟩
  have len : (values d).length = (lifted d).2.length := a.length_eq.symm
  obtain ⟨y,g,r,_⟩ := lift_again u (positive d) len
  obtain ⟨start,b⟩ := installed u a g
  have eq : encodeHead y = d := by
    have next : Next [none,some 0] (·-1) := by
      intro i m;have l : i < 2 := m.lt
      by_cases z : i = 0
      · subst i;obtain ⟨_,e⟩ := m;simp at e
      change i-1+1 = i;omega
    obtain ⟨cs,k⟩ := u.1.start
    rw [encodeHead,original_cols b next rfl,k,List.tail_cons,← k,R5ZPaste.node_cols]
  have j := decode_encode start;rw [eq] at j
  rw [j];exact ⟨g,b,eq,by rw [r]⟩

theorem decode_lift (u : Supplied d) (h : Stable d) : lift (decodeHead d) = d := by
  have q := (original_run u h.2.2.2).2.2.1
  exact (lift_same (y:=decodeHead d) (by rw [q];exact h)).trans q

theorem decode_primary (u : Supplied d) (h : Stable d) : decodeHead d = primary d := by
  have k := primary_lift (A:=decodeHead d) rfl
  rw [decode_lift u h] at k;exact k.symm

theorem decode_shape (u : RealHead d) (h : Stable d) :
    leaf (decodeHead d) ∧ doubleRoot ∉ (decodeHead d).cols ∧ ∀ i, R5ZFan.finite i < decodeHead d := by
  obtain ⟨_,a,g,_⟩ := original_run u.1 h.2.2.2
  have b := R5ZRaisedBT.strong u (y:=decodeHead d) rfl a
  have ne : (decodeHead d).cols.tail ≠ [] := a.same.empty.not.mpr h.1
  have no : doubleRoot ∉ (decodeHead d).cols.tail := by
    intro m
    have j : twice 1 ∈ (encodeHead (decodeHead d)).cols.tail := List.mem_map_of_mem (f:=Tree.mapCol Nat.succ) m
    rw [g] at j;exact h.2.1 j
  refine ⟨⟨b.1,b.2.not.mpr h.1⟩,fun m => no ((List.mem_cons.mp m).resolve_left (by decide)),?_⟩
  intro i;apply lt_of_not_ge;intro le
  have x := a.outer start_link ⟨0,rfl⟩ rfl (outer u)
  rw [decodeHead,R5ZFan.finite,board_le] at le
  obtain ⟨k,j⟩ := R5ZRaiseNativeBT.finite_or_above x (i+1) ((cons_cases le).resolve_left (lt_irrefl _)).2
  rw [j] at no ne
  cases k with
  | zero => exact ne rfl
  | succ => rw [List.replicate_succ] at no;exact no (.head _)

end R5ZStableBT
