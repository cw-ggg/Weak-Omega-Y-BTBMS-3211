import R5WRebaseText

/-! One test ranges over pairs of original numerical addresses and arbitrary name tables. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5WRebase
open R5WCode R5WInternal R5WBlocks R5WPool R5WBranches R5WHistory OneY.PairPTO.ACA
open R5WMixedRows (terminal count_pr)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {f g a b c : Raw.Func}

abbrev phys (x : N) := number R (loc R x)
def Cap (x f B : N) := get R f (phys R x) = B ∧ ∀ i < phys R x, ¬ B < get R f i
def Increasing (x f : N) := ∀ j < R.S (phys R x), ∀ i < j, get R f i < get R f j

theorem phys_pr (x : Raw.PR f) : Raw.PR (fun A z => phys A (f A z)) :=
  add_pr (loc_pr.comp x).left.right (loc_pr.comp x).right

theorem cap_pr (x : Raw.PR a) (l : Raw.PR f) (w : Raw.PR b) :
    Raw.PRPred (fun A z => Cap A (a A z) (f A z) (b A z)) := by
  have p := Raw.PR.id.left
  have t := (w.comp p).lt (get_pr (l.comp p) Raw.PR.id.right)
  refine (((get_pr l (phys_pr x)).eq w).and (t.neg.allBound (phys_pr x))).of_iff ?_
  intro M _ _ Y A z
  simp only [Cap,A.left_pair,A.right_pair]

theorem increasing_pr (x : Raw.PR a) (l : Raw.PR f) :
    Raw.PRPred (fun A z => Increasing A (a A z) (f A z)) := by
  have p := Raw.PR.id.left
  have q := Raw.PR.id.right
  have v := l.comp p.left
  refine ((((get_pr v q).lt (get_pr v p.right)).allBound q).allBound (phys_pr x).succ).of_iff ?_
  intro M _ _ Y A z
  simp only [Increasing,A.left_pair,A.right_pair]

def Weak (x f B : N) := Increasing R x f → ∀ j < count R x, ∀ i < R.S j, ¬ Less R D x f i x f j B

def Split (x f y g B : N) := BodyLT R D x f y g B →
  ∃ i < count R y, (∀ j < i, j < count R x ∧ ¬ Less R D x f j y g j B ∧ ¬ Less R D y g j x f j B) ∧
    (i < count R x → Less R D x f i y g i B)

theorem weak_pr (u : Raw.PR a) (l : Raw.PR f) (w : Raw.PR b) :
    Raw.PRPred (fun A z => Weak A D (a A z) (f A z) (b A z)) := by
  have p := Raw.PR.id.left
  have x := u.comp p.left
  have y := l.comp p.left
  have a := less_pr D x y Raw.PR.id.right x y p.right (w.comp p.left)
  refine ((increasing_pr u l).imp ((a.neg.allBound Raw.PR.id.right.succ).allBound (count_pr u))).of_iff ?_
  intro M _ _ Y A z
  simp only [Weak,A.left_pair,A.right_pair]

theorem split_pr (u : Raw.PR a) (l : Raw.PR f) (v : Raw.PR c) (r : Raw.PR g) (w : Raw.PR b) :
    Raw.PRPred (fun A z => Split A D (a A z) (f A z) (c A z) (g A z) (b A z)) := by
  have p := Raw.PR.id.left
  have q := Raw.PR.id.right
  have x := u.comp p.left
  have y := v.comp p.left
  have s := l.comp p.left
  have t := r.comp p.left
  have h := w.comp p.left
  have a := ((q.lt (count_pr x)).and ((less_pr D x s q y t q h).neg.and
    (less_pr D y t q x s q h).neg)).allBound q
  have b := (q.lt (count_pr (u.comp p))).imp (less_pr D (u.comp p) (l.comp p) q
    (v.comp p) (r.comp p) q (w.comp p))
  refine ((body_pr D u l v r w).imp ((a.and b).exBound (count_pr v))).of_iff ?_
  intro M _ _ Y A z
  simp only [Split,A.left_pair,A.right_pair]
def Realized (m : Nat) (u x : N) := col R x < len R (word R x) ∧
  ∃ h < R.S u, terminal R m h ≠ R.zero ∧ Seen R (terminal R m h) (base R x) (word R x)

theorem real_pr (m : Nat) (u : Raw.PR f) (x : Raw.PR g) :
    Raw.PRPred (fun A z => Realized A m (f A z) (g A z)) := by
  have v := loc_pr.comp x
  have p := v.comp Raw.PR.id.left
  have q := Raw.PR.id.right
  have h := ((frame_pr m).comp (q.pair (time_pr.comp q))).right
  have b := ((h.eq Raw.PR.zero).neg.and (seen_pr h p.left.right p.left.left)).exBound u.succ
  refine ((v.right.lt (len_pr v.left.left)).and b).of_iff ?_
  intro M _ _ Y A z
  simp only [Realized,terminal,atTime,R5WBranches.word,base,col,A.left_pair,A.right_pair]

def Ready (m : Nat) (u B z : N) := Realized R m u (R.left z) ∧ Cap R (R.left z) (R.right z) B

def Check (u : N) := ∀ B < R.S u, ∀ x < R.S u, Ready R m u B x → Weak R D (R.left x) (R.right x) B ∧
  ∀ y < R.S u, Ready R m u B y → Split R D (R.left x) (R.right x) (R.left y) (R.right y) B

theorem ready_pr (m : Nat) (u : Raw.PR f) (w : Raw.PR b) (x : Raw.PR a) :
    Raw.PRPred (fun A z => Ready A m (f A z) (b A z) (a A z)) :=
  (real_pr m u x.left).and (cap_pr x.left x.right w)

theorem check_pr : Raw.PRPred (fun A u => Check A D u) := by
  have p := Raw.PR.id.left
  have q := Raw.PR.id.right
  have a := ((ready_pr m p.left.left p.left.right q).imp
    (split_pr D p.right.left p.right.right q.left q.right p.left.right)).allBound p.left.succ
  have b := ((ready_pr m p.left p.right q).imp ((weak_pr D q.left q.right p.right).and a)).allBound p.succ
  refine (b.allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ Y A z
  simp only [Check,A.left_pair,A.right_pair]
open Encodable BTBMS BTBMS.Closure TBMS.Native
open scoped R5WCode

theorem realized_std {x u : Nat} (h : Realized StdM m u x) : ∃ X : Frame, X.z = x := by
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
  rw [y,length] at c
  exact ⟨⟨x,E,F,π,p,std,v,y,b,c⟩,rfl⟩

theorem Frame.physical (X : Frame) : phys StdM X.z = X.m := by
  simp only [phys,X.location,number,bottom,site,StdM.left_pair,StdM.right_pair,add_std]

theorem Frame.capacity (X : Frame) {f B : Nat} (a : Cap StdM X.z f B) : X.Table f B := by
  rw [Cap,X.physical] at a
  exact ⟨a.1,fun j h => not_lt.mp (a.2 _ h)⟩

theorem weak_std (X : Frame) {f B : Nat} (a : X.Table f B) : Weak StdM D X.z f B := by
  intro inc j hj i hi
  have le := (lt_next StdM).mp hi
  have h := le.trans_lt hj
  rw [X.less_std X D f f B h hj]
  rw [Increasing,X.physical] at inc
  have t : X.a.num 0 = X.m := X.ctx.number _
  apply weak_full X.std (X.root_mem h) (X.root_mem hj) (X.edge h) (X.edge hj) rfl _
    (by rw [t];exact a.1) (by rw [t]; exact fun j l => inc _ ((lt_next StdM).mpr l))
  rcases le.eq_or_lt with rfl|l
  · exact le_rfl
  exact (X.rising h hj l).le

theorem split_std (X Y : Frame) {f g B : Nat} (a : X.Table f B) (b : Y.Table g B) :
    Split StdM D X.z f Y.z g B := by
  intro l
  obtain ⟨i,hi,p,d⟩ := X.split_full Y D a b l
  refine ⟨i,hi,?_,fun h => (X.less_std Y D f g B h hi).mpr (d h)⟩
  intro j hj
  obtain ⟨x,e⟩ := p j hj
  exact ⟨x,mt (X.less_std Y D f g B x (hj.trans hi)).mp e.not_lt,
    mt (Y.less_std X D g f B (hj.trans hi) x).mp e.symm.not_lt⟩

theorem check_std (u : Nat) : Check StdM D u := by
  intro B _ x _ h
  obtain ⟨X,e⟩ := realized_std h.1
  have a := X.capacity (e.symm ▸ h.2)
  rw [← e]
  refine ⟨weak_std D X a,?_⟩
  intro y _ g
  obtain ⟨Y,d⟩ := realized_std g.1
  rw [← d]
  exact split_std D X Y a (Y.capacity (d.symm ▸ g.2))

def audit : Extra m where
  check A u := Check A D u
  pr := check_pr D
  std _ _ := check_std D _
end
end R5WRebase
