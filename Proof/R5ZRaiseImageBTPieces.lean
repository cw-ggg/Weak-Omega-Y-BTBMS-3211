import R5ZRaiseImageBTOrdinary
set_option maxHeartbeats 2200000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial (paintAll moved movedCol value_eq)
open R5ZRaisedBT hiding outer
open R5ZTreeBT (packet)
variable {s t : Forward} {f : ℕ → ℕ} {p n r i : ℕ}
  {c : Column} {cs ds bs : List Column} {v d : Forest} {l : Layer} {b : Book} {w : List Forest}

theorem Ordinary.append (a : Ordinary r cs) (hi : ∀ q, bare q ∈ cs → p ≤ q) (exit : Exit p ds)
    (u : Ordinary (r+cs.length) ds) : Ordinary r (cs ++ ds) := by
  induction a with
  | nil => exact u
  | @keep r c cs g _ _ _ it =>
    refine .keep g ‹_› (it (fun _ m => hi _ (.tail _ m)) ?_)
    rw [List.length_cons,show r+(cs.length+1) = r+1+cs.length by omega] at u;exact u
  | @gap r q v cs k h j ex _ it =>
    have lt : p ≤ q := hi q (List.mem_append_left _ (by obtain ⟨_,e⟩ := j;rw [e];exact .head _))
    rw [List.append_assoc]
    refine .gap k h j ?_ (it (fun _ m => hi _ (List.mem_append_right _ m)) ?_)
    · cases cs with
      | nil => exact exit.mono lt
      | cons => exact ex
    rw [List.length_append,paintAll,List.length_map,← Nat.add_assoc] at u;exact u

theorem plain_child (u : Supplied d) : Ordinary 2 d.cols.tail := by
  have e := R5ZZoneBTRun.safe u
  obtain ⟨cs,t⟩ := u.1.start
  rw [t] at e ⊢
  refine ordinary_of_safe (R5ZRenameBT.safe_next e rfl).1 ?_
  intro v m
  obtain ⟨x,k⟩ := native u _ (by rw [values_eq,names_eq t];exact m)
  exact ⟨_,k.symm⟩

theorem ordinary_put (l0 : p < r) (u : R5ZGraftBT.Prepared l) : Ordinary r (putLayer r p l) := by
  obtain ⟨es,v⟩ := l
  induction es generalizing r with
  | nil =>
    rw [put_nil];rcases R5ZGraftBT.base u.2.1 with e|h
    · change v = _ at e;subst v;exact .nil
    simpa only [List.append_nil] using Ordinary.gap l0 u.2.1 h (cs:=[]) (by intro _ h;contradiction) .nil
  | cons d es ih =>
    have a := u.2.2 _ (.head _)
    have b : R5ZGraftBT.Prepared ⟨es,v⟩ := ⟨(List.pairwise_cons.mp u.1).2,u.2.1,fun _ m => u.2.2 _ (.tail _ m)⟩
    rw [put_cons,List.cons_append]
    refine .keep rfl (by intro e m;simp [pair,bare,lowRoot] at m;rcases m with rfl|rfl <;> exact .nil) ?_
    have h := (plain_child a).move (by decide) (r-1)
    rw [show 2+(r-1) = r+1 by omega] at h
    have hi := R5ZTreeBT.high_shift l0 a.1
    rw [ker_shift_node,Tree.cols] at hi ⊢
    refine h.append (p:=p+1) (fun q m => of_decide_eq_true (hi (bare q) m))
      (R5ZTreeBT.put_exit (w:=⟨es,v⟩) (R5ZGraftBT.base b.2.1) _ _) ?_
    have t := R5ZTreeBT.pos a.1;unfold R5ZTreeBT.width at t
    rw [moved,List.length_map,List.length_tail,show r+1+(d.cols.length-1) = r+d.cols.length by omega]
    exact ih (by omega) b

theorem ordinary_safe (a : Safe true s n cs) (u : ∀ l ∈ (read true s n cs).2, Solid l) : Ordinary s.length cs := by
  induction a with
  | nil => exact .nil
  | @keep s n c cs g _ _ _ ir it =>
    rw [read_cons,g] at u;dsimp only at u
    refine .keep (port_none g) ?_ ?_
    · intro e m
      have h := ir e m;rw [List.length_append,List.length_singleton] at h
      exact h (fun _ k => u _ (List.mem_append_left _ (R5ZRaiseDescBT.rowMember m k)))
    rw [List.length_append,List.length_singleton] at it
    exact it (fun _ k => u _ (List.mem_append_right _ k))
  | @gap s n c cs p g k inv _ ih =>
    rw [read_cons,g] at u
    have j := (u _ (.head _)).1
    have z := ordinary_put k.lt j
    have bl := j.data.shape.blocks;rw [j.data.back] at bl
    have high := R5ZTreeBT.put_high k.lt bl
    rw [inv] at z high
    have t := ih (fun _ m => u _ (.tail _ m))
    rw [skip,List.length_append,List.length_replicate] at t
    have y := z.append (p:=p) (fun q m => of_decide_eq_true (high (bare q) m)) (exit_drop p cs) t
    rw [List.cons_append,segment,List.takeWhile_append_dropWhile] at y;exact y

theorem Candidate.ordinary (v : Candidate b w d) : Ordinary 1 d.cols := by
  have z := ordinary_safe v.safe v.solid
  obtain ⟨cs,t⟩ := v.block.start
  rw [t] at z ⊢
  exact .keep rfl (by intro e m;simp [doubleRoot,lowRoot] at m;subst e;exact .nil) z
end R5ZRaiseImageBT
