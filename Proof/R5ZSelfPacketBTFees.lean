import R5ZSelfPacketBTData
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZSelfPacketBT
open BTBMS R5Z R5Z.HistStart.Bare
open R5Z.PhysBT (forest Stack)
open R5ZStableInflate (BPacket BTree Charges)
open R5ZStableScanY (plain one charged grade)
open R5ZFullTowerPacket (unpack pack push StackRun stack_eval)
open R5ZStableCrownBT (Pad Prune)
open R5ZStableLineBT (plainBit scan_count)
variable {z u p : ℕ} {path : List ℕ} {c a : Column} {cs : Charges}

theorem paid_back (i n : ℕ) (m : i ∈ path) (v : Forest) (r : Stack)
    (t : v = Tree.empty ∧ r = [] ∨ v = one ∧ r = [bar z 1]) :
    pack z path (path.idxOf i,.mk (List.replicate n (plain Tree.empty)) v) =
      some (i,forest (List.replicate n (bar z 2) ++ r)) := by
  have all : (List.replicate n (plain Tree.empty)).all plainBit = true := by
    apply List.all_eq_true.mpr
    intro b h
    rw [(List.mem_replicate.mp h).2];rfl
  simp only [pack,List.getElem?_idxOf m,Option.bind_eq_bind,Option.bind_some,scan_count,
    all,List.drop_replicate,Nat.sub_self,List.replicate_zero,List.isEmpty_nil,and_self,
    guard,if_true]
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

theorem fee_back {e : ℕ × Forest} {f : ℕ × BPacket} (h : unpack z path e = some f) :
    pack z path f = some e := by
  obtain ⟨i,⟨l⟩⟩ := e
  let b := fun c : Column => decide (c = bar z 2)
  let n := (l.takeWhile b).length
  have cut : l = List.replicate n (bar z 2) ++ l.drop n := by
    have t : l.takeWhile b = List.replicate n (bar z 2) :=
      List.eq_replicate_iff.mpr ⟨rfl,fun x g => of_decide_eq_true
        (List.all_eq_true.mp (List.all_takeWhile (p:=b)) x g)⟩
    have q : l.take n = l.takeWhile b := by
      simpa only [n,List.take_left] using congrArg (List.take n)
        (List.takeWhile_append_dropWhile (l:=l) (p:=b)).symm
    rw [←t,←q,List.take_append_drop]
  by_cases m : i ∈ path
  · simp only [unpack,guard,m,if_true,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def] at h
    by_cases g : l.drop n = []
    · erw [if_pos g] at h
      cases h
      exact (paid_back i n m Tree.empty (l.drop n) (.inl ⟨rfl,g⟩)).trans
        (congrArg (fun w => some (i,forest w)) cut.symm)
    erw [if_neg g] at h
    by_cases g : l.drop n = [bar z 1]
    · erw [if_pos g] at h
      cases h
      exact (paid_back i n m one (l.drop n) (.inr ⟨rfl,g⟩)).trans
        (congrArg (fun w => some (i,forest w)) cut.symm)
    erw [if_neg g] at h; contradiction
  simp [unpack,guard,m] at h

theorem fees_back (h : c.mapM (unpack z path) = some cs) : cs.mapM (pack z path) = some c := by
  induction c generalizing cs with
  | nil => cases h;rfl
  | cons e c ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨f,h,r,g,rfl⟩ := h
    rw [List.mapM_cons,fee_back h,Option.bind_eq_bind,Option.bind_some,ih g];rfl

open R5ZStableCrownBT (Smaller)
open R5ZFullTowerPacket (trim trim_eq)

/-- 每一步弹栈都满足同父严格比较，包括不弹的停点。 -/
theorem prune_trim (x : ℕ × Forest) (l : Column) : Prune x.1 x.2 l (trim x l) := by
  suffices ∃ r, Prune x.1 x.2 l r by
    obtain ⟨r,h⟩ := this;rw [trim_eq h];exact h
  induction l using List.reverseRecOn with
  | nil => exact ⟨[],.stop (by simp)⟩
  | append_singleton l e ih =>
    by_cases h : e.1 = x.1 ∧ e.2 < x.2
    · obtain ⟨r,p⟩ := ih;exact ⟨r,.pop h p⟩
    exact ⟨_,.stop (by intro y g;rw [List.getLast?_concat] at g;cases g;exact h)⟩

theorem stack_iff {b : Column} : StackRun a c b ↔ c.foldl push a = b := by
  refine ⟨stack_eval,?_⟩
  rintro rfl
  induction c generalizing a with
  | nil => exact .nil
  | cons x xs ih => exact .cons (prune_trim x a) ih

end R5ZSelfPacketBT
