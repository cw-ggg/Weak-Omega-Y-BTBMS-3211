import R5ZSupportBTMove

/-! 末笔例外只落在未查询的后缀中，或落在尚未读到的最后活动价格内。 -/
set_option maxHeartbeats 1800000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan
open R5WReselectReview (Cut)
variable {n i j k p r : ℕ} {E F : Forest} {m : Mark} {u v : Stack} {a : Column}
  {q : List Key}

private theorem mapped {α β : Type} {f : α → β} {xs : List α} {bs ds : List β} {c : β}
    (e : xs.map f = bs ++ c :: ds) :
    ∃ b x d, xs = b ++ x :: d ∧ bs = b.map f ∧ c = f x ∧ ds = d.map f := by
  induction bs generalizing xs with
  | nil =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨[],_,_,rfl,rfl,rfl,rfl⟩
  | cons a bs ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨rfl,h⟩ := List.cons.inj e
      obtain ⟨b,x,d,rfl,rfl,rfl,rfl⟩ := ih h
      exact ⟨y::b,_,_,rfl,rfl,rfl,rfl⟩

private theorem finished {α β : Type} {f g : α → β} {xs : List α} {bs ds : List β} {c : β}
    (e : finish f g xs = bs ++ c :: ds) : ∃ b x d, xs = b ++ x :: d ∧ bs = b.map f ∧
      ((c = f x ∧ ds = finish f g d) ∨ (d = [] ∧ c = g x ∧ ds = [])) := by
  induction bs generalizing xs with
  | nil =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      refine ⟨[],y,ys,rfl,rfl,?_⟩
      by_cases z : ys = []
      · subst ys;exact .inr ⟨rfl,(List.cons.inj e).1.symm,(List.cons.inj e).2.symm⟩
      rw [finish_cons _ _ _ _ z] at e
      exact .inl ⟨(List.cons.inj e).1.symm,(List.cons.inj e).2.symm⟩
  | cons a bs ih =>
    cases xs with
    | nil => contradiction
    | cons y ys =>
      have nz : ys ≠ [] := by
        intro z;subst ys
        have z : ([] : List β) = bs ++ c :: ds := (List.cons.inj e).2
        simp at z
      rw [finish_cons _ _ _ _ nz] at e
      obtain ⟨rfl,h⟩ := List.cons.inj e
      obtain ⟨b,x,d,rfl,rfl,t⟩ := ih h
      exact ⟨y::b,x,d,rfl,rfl,t⟩

def Copy (F G : Forest) := G = Tree.map Nat.succ F ∨ G = capBT F

theorem Copy.le (h : Copy F E) : E ≤ Tree.map Nat.succ F := h.elim Eq.le (fun v => v.trans_le (cap_le _))

private theorem copy_col {bs ds : List Column} {c : Column} (h : Copy F E)
    (e : E.cols = bs ++ c :: ds) : ∃ b a d, F.cols = b ++ a :: d ∧ bs = b.map (Tree.mapCol Nat.succ) ∧
      ((c = Tree.mapCol Nat.succ a ∧ Copy (.node d) (.node ds)) ∨
        (c = capCol capBT a ∧ ds = [])) := by
  obtain ⟨xs⟩ := F
  rcases h with rfl|rfl
  · rw [Tree.map,Tree.cols,treeMapCols_eq_map] at e
    obtain ⟨b,x,d,z,y,k,rfl⟩ := mapped e
    exact ⟨_,_,_,z,y,.inl ⟨k,.inl (by rw [Tree.map,treeMapCols_eq_map])⟩⟩
  rw [cap_eq,step,Tree.cols,Tree.cols] at e
  obtain ⟨b,x,d,z,y,t⟩ := finished e
  refine ⟨_,_,_,z,y,?_⟩
  rcases t with ⟨u,rfl⟩|⟨_,w⟩
  · exact .inl ⟨u,.inr (by rw [cap_eq];rfl)⟩
  exact .inr w

private theorem copy_slot {G : Forest} {c es t : Column}
    (h : c = Tree.mapCol Nat.succ a ∨ c = capCol capBT a)
    (e : c = es ++ (p,G) :: t) (nz : G ≠ .empty) :
    ∃ b x H d, a = b ++ (x,H) :: d ∧ es = Tree.mapCol Nat.succ b ∧ p = x+1 ∧ Copy H G := by
  rcases h with rfl|rfl
  · rw [treeMapCol_eq_map] at e
    obtain ⟨b,⟨x,H⟩,d,z,y,k,_⟩ := mapped e
    exact ⟨_,_,_,_,z,by rw [treeMapCol_eq_map];exact y,(Prod.mk.inj k).1,.inl (Prod.mk.inj k).2⟩
  rw [capCol] at e
  obtain ⟨b,⟨x,H⟩,d,z,y,k⟩ := finished e
  refine ⟨_,_,_,_,z,by rw [treeMapCol_eq_map];exact y,?_⟩
  rcases k with ⟨k,_⟩|⟨_,k,_⟩
  · exact ⟨(Prod.mk.inj k).1,.inl (Prod.mk.inj k).2⟩
  have v : G = capBT H := (Prod.mk.inj k).2
  have no : ¬ (Keep a.dropLast ∧ (x,H) = (0,Tree.empty)) := by
    intro u;exact nz (v.trans (by rw [(Prod.mk.inj u.2).2,cap_empty]))
  rw [tip,if_neg no] at k
  exact ⟨(Prod.mk.inj k).1,.inr v⟩

theorem visit_nonempty (a : m ∈ visits n F) : F ≠ Tree.empty := by
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨_,_,_,e,_⟩ := visit_iff.mp a
    intro t;rw [t] at e;simp [Tree.empty,Tree.cols] at e

theorem copy_visit (h : Copy F E) (s : m ∈ visits n E) :
    ∃ w ∈ visits n F, m.before = w.before.map (move Nat.succ) ∧
      m.current = Tree.mapCol Nat.succ w.current ∧ Copy w.rest m.rest := by
  induction n generalizing E F m with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨bs,c,cs,e,z⟩ := visit_iff.mp s
    obtain ⟨b,a,d,k,rfl,t⟩ := copy_col h e
    rcases z with ⟨es,p,G,r,u,eq,v,rfl⟩|⟨l,rfl⟩
    · obtain ⟨bs,x,H,j,y,rfl,rfl,cop⟩ := copy_slot (t.imp And.left And.left) eq (visit_nonempty v)
      obtain ⟨w,o,g,f,q⟩ := ih cop v
      refine ⟨w.extend (b.map whole ++ [active bs x]),visit_iff.mpr ⟨_,_,_,k,.inl ⟨_,_,_,_,_,y,o,rfl⟩⟩,
        ?_,f,q⟩
      simp only [Mark.extend,List.map_append,move_whole,g];rfl
    obtain ⟨rfl,cop⟩ := t.resolve_right (fun t => l t.2)
    have r : d ≠ [] := by
      intro y;subst d;apply l
      rcases cop with z|z
      · exact Tree.node.inj z
      rw [show (Tree.node [] : Forest) = Tree.empty from rfl,cap_empty] at z
      exact Tree.node.inj z
    exact ⟨⟨b.map whole,a,.node d⟩,visit_iff.mpr ⟨_,_,_,k,.inr ⟨r,rfl⟩⟩,(move_whole _ _).symm,rfl,cop⟩

theorem cap_visit (a : m ∈ visits (n+1) (lift F)) :
    m.value = primary (lift F) ∨ ∃ w ∈ visits (n+1) (.node F.cols.tail),
    m.before = whole doubleRoot :: w.before.map (move Nat.succ) ∧
    m.current = Tree.mapCol Nat.succ w.current ∧ Copy w.rest m.rest := by
  obtain ⟨bs,c,cs,e,z⟩ := visit_iff.mp a
  rw [lift,Tree.cols] at e
  cases bs with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    rcases z with ⟨es,p,G,r,u,eq,v,rfl⟩|⟨_,rfl⟩
    · have mem : (p,G) ∈ doubleRoot := by rw [eq];simp
      simp [doubleRoot,lowRoot] at mem
      exact (visit_nonempty v mem.2).elim
    exact .inl rfl
  | cons d bs =>
    obtain ⟨rfl,h⟩ := List.cons.inj e
    have t : ∃ b ∈ visits (n+1) (capBT (.node F.cols.tail)), m = b.extend [whole doubleRoot] := by
      rcases z with ⟨es,p,G,r,u,eq,v,rfl⟩|⟨l,rfl⟩
      · exact ⟨u.extend (bs.map whole ++ [active es p]),visit_iff.mpr ⟨_,_,_,h,.inl ⟨_,_,_,_,_,eq,v,rfl⟩⟩,rfl⟩
      exact ⟨⟨bs.map whole,c,.node cs⟩,visit_iff.mpr ⟨_,_,_,h,.inr ⟨l,rfl⟩⟩,rfl⟩
    obtain ⟨b,u,rfl⟩ := t
    obtain ⟨w,y,g,j,b⟩ := copy_visit (F:=.node F.cols.tail) (.inr rfl) u
    exact .inr ⟨_,y,congrArg (whole doubleRoot :: ·) g,j,b⟩

theorem undo_walk {w : Visible} (h : Walk 1 (w :: u.map (move Nat.succ)) (q.map (kappa 0 1 1)) p) :
    Walk 1 u q (p-1) := by
  induction h with
  | done => exact .done
  | @next i p v e t _ ih =>
    cases i with
    | zero => exact .done
    | succ i =>
      rw [List.getElem?_cons_succ,List.getElem?_map] at e
      obtain ⟨v,h,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [show Nat.succ = shiftVal 0 1 by funext a;simp [shiftVal],← Nat.add_assoc,
        respond_shift 1 (Nat.zero_le _)] at t
      obtain ⟨j,r,rfl⟩ := Option.map_eq_some_iff.mp t
      simp only [shiftVal,Nat.zero_le,if_true,Nat.add_sub_cancel] at ih
      rw [show 1+i.succ-1 = 1+i by omega];exact .next h r ih

theorem cap_best {x : Cut} (c : R5Global.Ordinary.Clean x) : best (lift x.val.val) = x.val.val := by
  have h := primary_lift (head_empty c)
  refine le_antisymm (best_le.mpr ⟨root_min c,?_⟩) (h.ge.trans (best_primary (lift_block c)))
  intro m a p
  rcases cap_visit a with y|⟨w,b,g,f,t⟩
  · exact (y.trans h).le
  obtain ⟨e,last,d⟩ := any_true.mp p
  rw [f,treeMapCol_eq_map,List.getLast?_map] at last
  obtain ⟨v,j,rfl⟩ := Option.map_eq_some_iff.mp last
  have l := of_returns d
  have num : m.before.length+1 = 1+w.before.length+1 := by rw [g,List.length_cons,List.length_map];omega
  rw [num,g,f] at l
  have succ : Nat.succ = shiftVal 0 1 := by funext a;simp [shiftVal]
  rw [succ,amount_move 1 (Nat.zero_le _),← succ] at l
  have u := undo_walk l
  have r : x.val.val.cols = [[]] ++ (Tree.node x.val.val.cols.tail).cols := by
    obtain ⟨cs,y,_⟩ := clean_cols c;rw [y];rfl
  have k := from_visit c r (by decide) b j u
  change w.rest < shift 0 (1+w.before.length) _ at k
  rw [Mark.value,material_le (head_empty c),num]
  have y := (shift_lt_shift 0 1).mpr k
  rw [shift_succ w.rest] at y
  have z := gap_comp (x:=0) (u:=0) (z:=1+w.before.length) 1 (by decide) (by omega)
    (.node x.val.val.cols.tail)
  rw [Nat.sub_zero,Nat.sub_zero] at z
  rw [← z];exact t.le.trans y.le
end R5ZSupportBT
