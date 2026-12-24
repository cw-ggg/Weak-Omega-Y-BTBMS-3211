import R5WRebaseCode

/-! Internal comparisons start either at the first child or at the root of an entire block. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WRebase
open R5WCode R5WInternal R5WBlocks R5WPool R5WBranches R5WMixedRows OneY.PairPTO.ACA
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {f g a b c e h : Raw.Func} {x y i j : N}

def value (z f B k : N) := norm R (R.pair (R.pair f (R.pair B (number R z))) (colAt R (raw R z) k))

theorem value_pr (u : Raw.PR a) (v : Raw.PR f) (w : Raw.PR b) (k : Raw.PR g) :
    Raw.PR (fun A z => value A (a A z) (f A z) (b A z) (g A z)) :=
  (show Raw.PR norm from compute_pr _ _).comp ((v.pair (w.pair (add_pr u.left.right u.right))).pair
    (col_pr (u.left.left.pair u.right) k))

def BlockLT (z f v g B : N) := ∃ k < len R (layer R v), present R v k ∧
  (∀ i < k, present R v i → present R z i ∧ value R z f B i = value R v g B i) ∧
  (¬present R z k ∨ EarlierCol R D (value R z f B k) (value R v g B k))

def BodyLT (x f y g B : N) :=
  let z := loc R x
  let v := loc R y
  ∃ k < len R (layer R v), R.zero < k ∧ present R v k ∧
    (∀ i < k, R.zero < i → present R v i → present R z i ∧ value R z f B i = value R v g B i) ∧
    (¬present R z k ∨ EarlierCol R D (value R z f B k) (value R v g B k))

theorem block_pr (u : Raw.PR a) (l : Raw.PR f) (v : Raw.PR c) (r : Raw.PR g) (w : Raw.PR b) :
    Raw.PRPred (fun A z => BlockLT A D (a A z) (f A z) (c A z) (g A z) (b A z)) := by
  have p := Raw.PR.id.left
  have k := Raw.PR.id.right
  have x := u.comp p
  have y := v.comp p
  have t := value_pr (x.comp p) (l.comp p.left) (w.comp p.left) k
  have s := value_pr (y.comp p) (r.comp p.left) (w.comp p.left) k
  have pre := ((present_pr (y.comp p) k).imp ((present_pr (x.comp p) k).and (t.eq s))).allBound k
  have d := earlier_pr D (value_pr x (l.comp p) (w.comp p) k) (value_pr y (r.comp p) (w.comp p) k)
  refine (((present_pr y k).and (pre.and ((present_pr x k).neg.or d))).exBound (len_pr v.left.left)).of_iff ?_
  intro M _ _ Y A z
  simp only [BlockLT,layer,A.left_pair,A.right_pair]

theorem body_pr (u : Raw.PR a) (l : Raw.PR f) (v : Raw.PR c) (r : Raw.PR g) (w : Raw.PR b) :
    Raw.PRPred (fun A z => BodyLT A D (a A z) (f A z) (c A z) (g A z) (b A z)) := by
  have p := Raw.PR.id.left
  have k := Raw.PR.id.right
  have x := (loc_pr.comp u).comp p
  have y := (loc_pr.comp v).comp p
  have t := value_pr (x.comp p) (l.comp p.left) (w.comp p.left) k
  have s := value_pr (y.comp p) (r.comp p.left) (w.comp p.left) k
  have pos := Raw.PR.zero.lt k
  have pre := (pos.imp ((present_pr (y.comp p) k).imp ((present_pr (x.comp p) k).and (t.eq s)))).allBound k
  have d := earlier_pr D (value_pr x (l.comp p) (w.comp p) k) (value_pr y (r.comp p) (w.comp p) k)
  refine ((pos.and ((present_pr y k).and (pre.and ((present_pr x k).neg.or d)))).exBound (len_pr (loc_pr.comp v).left.left)).of_iff ?_
  intro M _ _ Y A z
  simp only [BodyLT,layer,A.left_pair,A.right_pair]

def Less (x f i y g j B : N) := ∃ k < width R x, CellAt R x i k ∧
  ∃ l < width R y, CellAt R y j l ∧ BlockLT R D (entry R x k) f (entry R y l) g (R.S B)

theorem less_pr (u : Raw.PR a) (l : Raw.PR f) (i : Raw.PR e) (v : Raw.PR c) (r : Raw.PR g)
    (j : Raw.PR h) (w : Raw.PR b) :
    Raw.PRPred (fun A z => Less A D (a A z) (f A z) (e A z) (c A z) (g A z) (h A z) (b A z)) := by
  have p := Raw.PR.id.left
  have q := Raw.PR.id.right
  have d := block_pr D (entry_pr (u.comp p.left) p.right) (l.comp p.left)
    (entry_pr (v.comp p.left) q) (r.comp p.left) (w.comp p.left).succ
  have s := ((cell_pr (v.comp p.left) (j.comp p.left) q).and d).exBound (width_pr.comp (v.comp p))
  refine (((cell_pr (u.comp p) (i.comp p) q).and s).exBound (width_pr.comp u)).of_iff ?_
  intro M _ _ Y A z
  simp only [Less,A.left_pair,A.right_pair]

theorem less_iff (f g B : N) (hi : i < count R x) (hj : j < count R y) :
    Less R D x f i y g j B ↔ BlockLT R D (entry R x (pos R x i)) f (entry R y (pos R y j)) g (R.S B) := by
  obtain ⟨a,b,c⟩ := scan.pos_spec R width hi
  obtain ⟨d,e,f⟩ := scan.pos_spec R width hj
  refine ⟨?_,fun w => ⟨_,a,⟨b,c⟩,_,d,⟨e,f⟩,w⟩⟩
  rintro ⟨k,_,⟨p,q⟩,l,_,⟨r,s⟩,w⟩
  rw [pos,pos,scan.unique R b p (c.trans q.symm),scan.unique R e r (f.trans s.symm)]
  exact w
end
end R5WRebase
