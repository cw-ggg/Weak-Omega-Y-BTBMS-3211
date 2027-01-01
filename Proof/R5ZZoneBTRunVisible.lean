import R5ZZoneBTRunPeel

/-! 升层的初始零号被废弃，保留列不用它。 -/
set_option maxHeartbeats 1800000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (headP nextA generated_ok)
open R4Validity (col)
variable {p n b k : ℕ} {s : Forward} {d : Forest} {c : Column} {cs ds : List Column}
    {A : ℕ → Prop}

theorem proper_drop (a : Proper (.node (ds ++ cs))) : Proper (.node cs) := by
  rintro ⟨π,j⟩ u t
  apply a (underCol (outer ds.length) ⟨π,j⟩)
  cases π with
  | nil =>
    change (ds ++ cs)[ds.length+j]? = some u
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];exact t
  | cons v π =>
    obtain ⟨i,k⟩ := v
    rw [Tree.colAt,ker_forestAt_cons] at t
    change (Tree.forestAt (.node (ds ++ cs)) ((ds.length+i,k)::π)).bind _ = _
    rw [ker_forestAt_cons,Tree.cols,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left];exact t

def PVisible (b : ℕ) (s : Forward) (A : ℕ → Prop) (cs : List Column) :=
  ∀ c ds, cs = c::ds → ∀ p, A (seen b p) → seen b p ≤ headP (col (movedCol b c)) →
    1 ≤ p → Live s p

theorem PVisible.more (r : PVisible b s A (c::cs)) (n : ℕ) (ds : List Column) :
    PVisible b (s ++ [some n]) (nextA A (s.length+b+1) (headP (col (movedCol b c)))) ds := by
  intro _ _ _ q a _ l
  rcases a with e|⟨t,g⟩
  · have z : q = s.length := by simp only [seen,raised,shiftVal] at e;split at e <;> omega
    rw [z];exact ⟨n,List.getElem?_concat_length⟩
  exact (r _ _ rfl q g t l).append _

theorem promoted_skip (u : Scope b A k (s.length+b) (c :: cs)) (r : PVisible b s A (c::cs))
    (m : (p,Tree.empty) ∈ c) :
    let rest := cs.dropWhile (stays p)
    let t := skip s (c :: segment p cs).length
    ∃ B, Scope b B k (t.length+b) rest ∧ PVisible b t B rest := by
  dsimp only
  have e : (c :: segment p cs) ++ cs.dropWhile (stays p) = c :: cs := by
    rw [List.cons_append,segment,List.takeWhile_append_dropWhile]
  obtain ⟨B,w,h⟩ := skip_scope (ds:=c :: segment p cs) (e.symm ▸ u : Scope b A k (s.length+b)
    ((c :: segment p cs) ++ cs.dropWhile (stays p)))
  refine ⟨B,by rw [skip,List.length_append,List.length_replicate,show s.length + (c :: segment p cs).length + b =
      s.length+b+(c :: segment p cs).length by omega];exact w,?_⟩
  intro a ds t q l o i
  have lt := o.trans_lt (low_seen (head_lower t) b)
  have v : seen b p < s.length+b+1 := (member (split_scope u).1 m).2.2.1
  exact (r _ _ rfl _ (h _ l (by omega)) (lt.le.trans (member (split_scope u).1 m).2.1) i).append _
end R5ZZoneBTRun
