import R5WMixedRowsPaint

/-! Bounded lookup by scan number and a single check on pairs of histories. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace R5WMixedRows
open R5WCode R5WInternal R5WBlocks R5WPool R5WBranches R5WMixed OneY.PairPTO.ACA
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {f g a b : Raw.Func} {x y i j : N}

def CellAt (x i k : N) := scan.sees R x k ∧ scan.count R x k = i

theorem cell_pr (u : Raw.PR f) (v : Raw.PR g) (s : Raw.PR a) :
    Raw.PRPred (fun A t => CellAt A (f A t) (g A t) (a A t)) :=
  (scan.test.pre (u.pair s)).and ((scan.count_pr.comp (u.pair s)).eq v)

def entry (x k : N) := site R (word R x) (base R x) k

def Less (x i y j : N) := ∃ k < width R x, CellAt R x i k ∧
  ∃ l < width R y, CellAt R y j l ∧ lt D R (R.pair (entry R x k) (entry R y l))

theorem entry_pr (u : Raw.PR f) (v : Raw.PR g) : Raw.PR (fun A t => entry A (f A t) (g A t)) :=
  site_pr (loc_pr.comp u).left.left (loc_pr.comp u).left.right v

theorem less_pr (u : Raw.PR f) (v : Raw.PR g) (s : Raw.PR a) (t : Raw.PR b) :
    Raw.PRPred (fun A z => Less A D (f A z) (g A z) (a A z) (b A z)) := by
  have p := Raw.PR.id.left
  have q := Raw.PR.id.right
  have l := (lt_pr D).pre ((entry_pr (u.comp p.left) p.right).pair (entry_pr (s.comp p.left) q))
  have j := ((cell_pr (s.comp p.left) (t.comp p.left) q).and l).exBound (width_pr.comp (s.comp p))
  refine (((cell_pr (u.comp p) (v.comp p) q).and j).exBound (width_pr.comp u)).of_iff ?_
  intro M _ _ Y A z
  simp only [Less,A.left_pair,A.right_pair]

theorem less_iff (hi : i < count R x) (hj : j < count R y) :
    Less R D x i y j ↔ lt D R (R.pair (entry R x (pos R x i)) (entry R y (pos R y j))) := by
  obtain ⟨a,b,c⟩ := scan.pos_spec R width hi
  obtain ⟨d,e,f⟩ := scan.pos_spec R width hj
  refine ⟨?_,fun w => ⟨_,a,⟨b,c⟩,_,d,⟨e,f⟩,w⟩⟩
  rintro ⟨k,_,⟨p,q⟩,l,_,⟨r,s⟩,w⟩
  rw [pos,pos,scan.unique R b p (c.trans q.symm),scan.unique R e r (f.trans s.symm)]
  exact w

theorem count_pr (u : Raw.PR f) : Raw.PR (fun A z => count A (f A z)) :=
  scan.count_pr.comp (u.pair (width_pr.comp u))

def Weak (x : N) := ∀ j < count R x, ∀ i < R.S j, ¬ Less R D x i x j

def Split (x y : N) := CleanLT R D (loc R x) (loc R y) →
  ∃ i < count R y, (∀ j < i, j < count R x ∧ ¬ Less R D x j y j ∧ ¬ Less R D y j x j) ∧
    (i < count R x → Less R D x i y i)

theorem weak_pr (u : Raw.PR f) : Raw.PRPred (fun A z => Weak A D (f A z)) := by
  have p := Raw.PR.id.left
  have a := u.comp p.left
  refine ((((less_pr D a Raw.PR.id.right a p.right).neg.allBound Raw.PR.id.right.succ).allBound
    (count_pr u))).of_iff ?_
  intro M _ _ Y A z
  simp only [Weak,A.left_pair,A.right_pair]

theorem split_pr (u : Raw.PR f) (v : Raw.PR g) :
    Raw.PRPred (fun A z => Split A D (f A z) (g A z)) := by
  have p := Raw.PR.id.left
  have q := Raw.PR.id.right
  have x := u.comp p.left
  have y := v.comp p.left
  have a := ((q.lt (count_pr x)).and ((less_pr D x q y q).neg.and (less_pr D y q x q).neg)).allBound q
  have b := (q.lt (count_pr (u.comp p))).imp (less_pr D (u.comp p) q (v.comp p) q)
  refine ((clean_pr D (loc_pr.comp u) (loc_pr.comp v)).imp ((a.and b).exBound (count_pr v))).of_iff ?_
  intro M _ _ Y A z
  simp only [Split,A.left_pair,A.right_pair]

open R5WHistory

def terminal (m : Nat) (h : N) := R.right (atTime R m h (time R h))

def Realized (m : Nat) (u x : N) := Closed R (word R x) (col R x) ∧
  ∃ h < R.S u, terminal R m h ≠ R.zero ∧ Seen R (terminal R m h) (base R x) (word R x)

theorem real_pr (m : Nat) (u : Raw.PR f) (x : Raw.PR g) :
    Raw.PRPred (fun A z => Realized A m (f A z) (g A z)) := by
  have v := loc_pr.comp x
  have p := v.comp Raw.PR.id.left
  have q := Raw.PR.id.right
  have h := ((frame_pr m).comp (q.pair (time_pr.comp q))).right
  have b := ((h.eq Raw.PR.zero).neg.and (seen_pr h p.left.right p.left.left)).exBound u.succ
  refine ((closed_pr v.left.left v.right).and b).of_iff ?_
  intro M _ _ Y A z
  simp only [Realized,terminal,atTime,R5WBranches.word,base,col,A.left_pair,A.right_pair]

def Check (u : N) := ∀ x < R.S u, Realized R m u x → Weak R D x ∧
  ∀ y < R.S u, Realized R m u y → Split R D x y

theorem check_pr : Raw.PRPred (fun A u => Check A D u) := by
  have p := Raw.PR.id.left
  have q := Raw.PR.id.right
  have a := ((real_pr m p.left q).imp (split_pr D p.right q)).allBound p.succ
  refine (((real_pr m p q).imp ((weak_pr D q).and a)).allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ Y A z
  simp only [Check,A.left_pair,A.right_pair]

open Encodable BTBMS BTBMS.Closure TBMS.Native
open scoped R5WCode

theorem realized_std {x u : Nat} (h : Realized StdM m u x) : ∃ X : Mother, X.z = x := by
  obtain ⟨c,i,_,ne,g⟩ := h
  have tr : ∃ t, terminal StdM m i = encode t ∧ Relation.TransGen TBMSY.BTBMS.NER.Raw.Step t (WeakE.Fn m) := by
    rw [terminal,frame_std,StdM.right_pair,time,compute_std,List.take_length] at ne ⊢
    cases a : TBMSY.BTBMS.NER.Raw.walk (WeakE.Fn m) (R5WHistory.script i) with
    | none => rw [a] at ne;exact (ne rfl).elim
    | some t =>
      refine ⟨t,rfl,?_⟩
      rw [R5WHistory.script,TBMSY.BTBMS.NER.Raw.walk] at a
      split at a
      · contradiction
      next ne =>
        obtain ⟨z,hz,hx⟩ := Option.bind_eq_some_iff.mp a
        exact .tail' (TBMSY.BTBMS.NER.Raw.walk_path hx) ⟨ne,_,hz⟩
  obtain ⟨_,eq,path⟩ := tr
  obtain ⟨E,rfl,std,_⟩ := R5WColors.descendants path
  rw [eq] at g
  obtain ⟨π,p,F,v,b,y⟩ := R5WBranches.layer_std g
  rw [y] at c
  exact ⟨⟨x,E,F,π,p,std,v,y,b,c⟩,rfl⟩

theorem less_std (X Y : Mother) {i j : Nat} (hi : i < X.n) (hj : j < Y.n) :
    Less StdM D X.z i Y.z j ↔ full X.E (X.t i) < full Y.E (Y.t j) := by
  rw [less_iff StdM D hi hj,entry,entry,X.y,Y.y,X.b,Y.b]
  exact lt_std D X.src X.ctx (X.lim hi) (X.nonempty hi) Y.src Y.ctx (Y.lim hj) (Y.nonempty hj)

theorem weak_std (X : Mother) : Weak StdM D X.z := by
  intro j hj i hi
  have le := (lt_next StdM).mp hi
  have h := le.trans_lt hj
  rw [less_std D X X h hj]
  apply weak_full X.std (closed_out X.ctx X.cl) (X.root_mem h) (X.root_mem hj)
    (X.edge h) (X.edge hj) rfl
  rcases le.eq_or_lt with rfl|l
  · exact le_rfl
  exact (X.rising h hj l).le

theorem split_std (X Y : Mother) : Split StdM D X.z Y.z := by
  intro l
  obtain ⟨i,hi,p,f⟩ := X.split_full Y D l
  refine ⟨i,hi,?_,fun h => (less_std D X Y h hi).mpr (f h)⟩
  intro j hj
  obtain ⟨x,e⟩ := p j hj
  exact ⟨x,mt (less_std D X Y x (hj.trans hi)).mp e.not_lt,
    mt (less_std D Y X (hj.trans hi) x).mp e.symm.not_lt⟩

theorem check_std (u : Nat) : Check StdM D u := by
  intro x _ h
  obtain ⟨X,rfl⟩ := realized_std h
  refine ⟨weak_std D X,?_⟩
  intro y _ g
  obtain ⟨Y,rfl⟩ := realized_std g
  exact split_std D X Y

def audit : Extra m where
  check A u := Check A D u
  pr := check_pr D
  std _ _ := check_std D _
end
end R5WMixedRows
