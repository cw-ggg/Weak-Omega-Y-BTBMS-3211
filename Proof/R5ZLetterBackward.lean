import R5ZLetterFast

/-! 正分量的逆搬号。在精确段上每个非空地址都可减号，并且逐格回写唯一。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push pull pull_push)
variable {s t r v w : Expr} {x p j i : ℕ} {o : Option Addr}

def unshift (r : Option Addr) := r.map (Addr.map (pull 0 1))

theorem slot_unique {A : Table} {r : Option Addr} (b : Slot A i j o) (c : Slot A i j r) : o = r := by
  cases o <;> cases r
  · rfl
  · exact (b _ c.1).elim
  · exact (c _ b.1).elim
  exact congrArg some ((c.2 _ b.1).antisymm (b.2 _ c.1))

theorem ExactCopy.unshift_slot (g : ExactCopy s t x) (a : i < j) (b : j ≤ x)
    (k : Slot (code t) (i+1) (j+1) o) :
    Slot (code s) i j (unshift o) ∧ (unshift o).map (Addr.map (push 0 1)) = o := by
  obtain ⟨r,h⟩ := slot_exists (code s) i j
  have eq := slot_unique k (slot_map g.slide (Nat.lt_succ_of_le b) (Nat.zero_le _) a h)
  have y : unshift o = r := by
    rw [eq];cases r
    · rfl
    simp only [unshift,Option.map_some,Addr.map_map,
      show pull 0 1 ∘ push 0 1 = id from funext (pull_push 0 1),Addr.map_id]
  rw [y];exact ⟨h,eq.symm⟩

structure ReverseRows (s t : Expr) (x : ℕ) : Prop where
  left : len s = x+1
  right : len t = x+1+1
  rows : ∀ ⦃i j r⦄, i < j → j ≤ x → Slot (code t) (i+1) (j+1) r → Slot (code s) i j (unshift r)

theorem ExactCopy.reverse (g : ExactCopy s t x) : ReverseRows s t x :=
  ⟨g.left,g.right,fun ⦃_ _ _⦄ l b k => (g.unshift_slot l b k).1⟩

theorem ReverseRows.unique (a : ReverseRows s t x) (b : ReverseRows v t x) : s = v := by
  suffices ∀ j, j ≤ x+1 → Same (code s) (code v) j from
    code_injective ((this _ le_rfl).eq ((code_n _).trans a.left) ((code_n _).trans b.left))
  intro j
  induction j with
  | zero => exact fun _ ⦃_ _ _⦄ y => (Nat.not_lt_zero _ y).elim
  | succ j ih =>
    intro h
    have l := Nat.le_of_succ_le_succ h
    have p := ih (Nat.le_succ_of_le l)
    apply p.column
    intro k i f
    obtain ⟨r,y⟩ := slot_exists (code t) (i+1) (j+1)
    exact slot_cmp (a.rows f l y) (b.rows f l y) p f

theorem Pause.over_four (g : Pause s t w x p) : 4 < w.val[len t]'g.fresh := by
  have y := g.more
  have l := g.target.high (Nat.succ_le_succ g.pos) g.parent.path.lt
  exact l.trans_lt y

theorem Strong.no_two (u : Strong w) : 2 ∉ w.val.drop 2 := by
  intro v
  obtain ⟨_,_,h⟩ := List.mem_drop_iff_getElem.mp v
  exact (by decide : ¬4 ≤ 2) ((u.high (by omega) _).trans_eq h)

theorem Strong.crown_cut (u : Strong w) : 2 + (w.val.drop 2).idxOf 2 = len w := by
  rw [List.idxOf_eq_length_iff.mpr u.no_two,List.length_drop]
  have := u.wide;unfold len at *;omega

def Recover (l : Blocks) (s : Expr) := Pieces l ∧ Sorted l ∧
  ∃ t, Join l t ∧ Strong t ∧ Relative t ∧ Fast t s

theorem recover_iff {l : Blocks} : Recover l s ↔ Read l s := by
  unfold Recover Read
  refine and_congr_right (fun _ => and_congr_right (fun _ => exists_congr (fun t => and_congr_right ?_)))
  exact fun _ => and_congr_right fun u => and_congr_right fun q => fast_normal u q

theorem recover_inverse {l : Blocks} : Recover l s ↔ Epsilon s ∧ Entry s l :=
  recover_iff.trans entry_inverse

theorem recover_total {l : Blocks} (a : Admissible l) : ∃! s, Recover l s := by
  simp only [recover_iff];exact read_total a

theorem recover_order {l m : Blocks} (a : Recover l s) (b : Recover m t) :
    Before l m ↔ Dynamics.Lex s t := read_order (recover_iff.mp a) (recover_iff.mp b)
end R5Z.Letter
