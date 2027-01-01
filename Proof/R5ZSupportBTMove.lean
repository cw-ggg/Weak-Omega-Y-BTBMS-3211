import R5ZSupportBTStack

/-! 改号前后枚举同一可归根位置。 -/
set_option maxHeartbeats 1600000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan
open R5WReselectReview (Cut)
variable {n i j k p r : ℕ} {E F : Forest} {m : Mark} {u v : Stack} {a : Column}
  {q : List Key}

def move (f : ℕ → ℕ) (v : Visible) : Visible := (Tree.mapCol f v.1,v.2.map f)

def Mark.map (f : ℕ → ℕ) (m : Mark) : Mark :=
  ⟨m.before.map (move f),Tree.mapCol f m.current,Tree.map f m.rest⟩

theorem move_whole (f : ℕ → ℕ) (cs : List Column) :
    (cs.map whole).map (move f) = (cs.map (Tree.mapCol f)).map whole := by
  rw [List.map_map,List.map_map];rfl

theorem move_visit (f : ℕ → ℕ) (a : m ∈ visits n F) : m.map f ∈ visits n (F.map f) := by
  induction n generalizing m F with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨bs,c,cs,b,h⟩ := visit_iff.mp a
    obtain ⟨ds⟩ := F
    rw [Tree.cols] at b;subst ds
    refine visit_iff.mpr ⟨bs.map (Tree.mapCol f),Tree.mapCol f c,cs.map (Tree.mapCol f),
      by rw [Tree.map,Tree.cols,treeMapCols_eq_map,List.map_append,List.map_cons],?_⟩
    rcases h with ⟨es,p,G,t,w,r,h,rfl⟩|⟨l,rfl⟩
    · refine .inl ⟨Tree.mapCol f es,f p,Tree.map f G,Tree.mapCol f t,w.map f,?_,ih h,?_⟩
      · rw [r,treeMapCol_eq_map,List.map_append,← treeMapCol_eq_map,← treeMapCol_eq_map];rfl
      simp only [Mark.extend,Mark.map,List.map_append,move_whole];rfl
    exact .inr ⟨by simpa,by simp only [Mark.map,move_whole,Tree.map,treeMapCols_eq_map]⟩

theorem respond_shift (k : ℕ) (l : r ≤ p) (v : Visible) (q : List Key) :
    respond (p+k) (move (shiftVal r k) v) (q.map (kappa r k 1)) =
      (respond p v q).map (shiftVal r k) := by
  have z : keys (priceRow (p+k) (Tree.mapCol (shiftVal r k) v.1)) =
      (keys (priceRow p v.1)).map (kappa r k 1) := by
    simp only [keys,priceRow,treeMapCol_eq_map,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro a _
    simpa only [one_mul,shift] using relKey_shift r k 1 p l a.2
  simp only [respond,move,pos,z,cursor_map (kappa_strictMono r k 1)]
  rw [treeMapCol_eq_map,List.getElem?_map]
  cases v.1[cursor (keys (priceRow p v.1)) q]? <;> rfl

theorem Walk.shifted (k : ℕ) (h : Walk 1 u q p) :
    Walk (1+k) (u.map (move (shiftVal 1 k))) (q.map (kappa 1 k 1)) (shiftVal 1 k p) := by
  induction h with
  | done => exact .done
  | @next i p v e t _ ih =>
    rw [shiftVal,if_pos (by omega),show 1+i+k = 1+k+i by omega]
    refine .next (v:=move (shiftVal 1 k) v) (by rw [List.getElem?_map,e];rfl) ?_ ih
    rw [show 1+k+i = 1+i+k by omega,respond_shift k (by omega),t];rfl

theorem any_true {α : Type} {a : Option α} {f : α → Bool} :
    a.any f = true ↔ ∃ v, a = some v ∧ f v = true := by cases a <;> simp

theorem of_returns (h : returns u q n p = true) : Walk 1 u q p := by
  induction n generalizing p with
  | zero => contradiction
  | succ n ih =>
    rw [returns] at h;dsimp only at h
    split at h
    · next e => subst p;exact .done
    next e =>
      obtain ⟨v,a,r⟩ := any_true.mp h
      obtain ⟨d,g,t⟩ := Option.bind_eq_some_iff.mp a
      rw [show p = 1+(p-1) by omega]
      exact .next g (by rw [Nat.add_sub_of_le (by omega : 1 ≤ p)];exact t) (ih r)

theorem value_le {x : Cut} {bs : List Column} (clean : R5Global.Ordinary.Clean x)
    (r : x.val.val.cols = bs ++ (shift 1 (bs.length-1) F).cols) (l : 0 < bs.length)
    (a : m ∈ visits n F) (h : m.pays = true) : m.value ≤ x.val.val := by
  obtain ⟨e,last,g⟩ := any_true.mp h
  let d := bs.length - 1
  let f := shiftVal 1 d
  have ma := move_visit f a
  have end' : (m.map f).current.getLast? = some (f e.1, Tree.map f e.2) := by
    simp [Mark.map,treeMapCol_eq_map,List.getLast?_map,last]
  have w := (of_returns g).shifted d
  have eq : 1+d = bs.length := by unfold d;omega
  have b : Walk bs.length (m.map f).before
      (amount (priceRow (bs.length+(m.map f).before.length) (m.map f).current)) (f e.1) := by
    simp only [Mark.map,List.length_map,show bs.length + m.before.length = m.before.length + 1 + d by omega]
    rw [eq] at w
    rw [amount_move d (by omega : 1 ≤ m.before.length+1)]
    exact w
  have y := from_visit clean r l ma end' b
  simp only [Mark.map,List.length_map] at y
  rw [Mark.value,material_le (head_empty clean)]
  apply le_of_lt;apply (shift_lt_shift 1 d).mp
  have z := gap_comp (x:=0) (u:=1) (z:=m.before.length+1) d (by decide) (by omega)
    (.node x.val.val.cols.tail)
  rw [Nat.sub_zero,Nat.sub_zero,show m.before.length+1+d = bs.length+m.before.length by omega] at z
  rw [z];exact y

theorem root_min {x : Cut} (h : R5Global.Ordinary.Clean x) : rootBT ≤ x.val.val := by
  obtain ⟨cs,e,_⟩ := clean_cols h
  have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  rw [← id x.val.val,e,rootBT,board_le]
  exact List.cons_le_cons _ (le_of_not_gt (List.not_lt_nil _))

theorem best_admitted {a b : Cut} (h : Admission a b F) : best F ≤ b.val.val := by
  have k := ((strong_raw _).mp h.2.1.1).1
  apply best_le.mpr
  refine ⟨root_min k,fun _ m p => value_le (bs:=a.val.val.cols) k ?_ ?_ m p⟩
  · rw [h.2.2,adjoin];rfl
  exact width_pos (R5Global.Ordinary.positive ((strong_raw _).mp h.1).1)
end R5ZSupportBT
