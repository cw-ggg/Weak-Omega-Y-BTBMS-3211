import R5ZFeeMixedPermit
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q x y d n i j r m : ℕ} {h g : Addr}

variable {F G : Rule} {σ τ : Atlas} {C : Table}

theorem delta_mono (n m d : ℕ) : StrictMono (delta n m d) :=
  pair_strict (fun _ _ l => Nat.add_lt_add_right l n) (head_strict _ _)

def moving (σ : Atlas) (A B : Table) (q d i : ℕ) :=
  delta (rise A B q d) (positionOf A q) (gapWidth A B q d i) (leaf σ A i)

theorem shift_diff (s : Anchors C) (o : C.Ordered) (t : Anchors A) (p : A.Ordered)
    (e : C.Same A x) (c : Check F σ τ C A q x) (a : shown C q x) (b : shown A q x)
    (u : q ∈ pathOf C x) (v : q ∈ pathOf A x) (l : records C x < records A x) (B : Table) (d : ℕ) :
    image σ C B q d < image τ A B q d := by
  have r := a.1.left
  have eq : shownTo C q x = shownTo A q x := by
    apply List.filter_congr
    intro i k
    exact decide_eq_decide.mpr (c.keep (List.mem_range.mp k))
  have y : rise C B q d = rise A B q d := by rw [rise,rise,depth_same e r]
  have z : positionOf C q = positionOf A q := congrArg List.length (same_path e r)
  have same : (shownTo C q x).map (moving σ C B q d) = (shownTo A q x).map (moving τ A B q d) := by
    have w := common s o t p e c
    rw [eq] at w ⊢
    apply List.map_congr_left
    intro i k
    have m := List.mem_range.mp (List.mem_filter.mp k).1
    rw [moving,moving,y,z,gapWidth,gapWidth,same_path e m,List.map_inj_left.mp w i k]
  have k : Earlier (col C x) (col A x) x := by
    rcases e.tri with u|u|u
    · exact u
    · exact (l.ne (record_eq u)).elim
    exact (l.not_gt (record_lt e.symm u)).elim
  have g := stamp_lt s o a.2.1 t p b.2.1 e (parents_lt e k)
  have h := (((c.left.due le_rfl a).encoded s o).order ((c.right.due le_rfl b).encoded t p)).1.mp g
  have lt : moving σ C B q d x < moving τ A B q d x := by
    rw [moving,moving,y,z,gapWidth,gapWidth,if_pos u,if_pos v]
    exact delta_mono _ _ _ h
  obtain ⟨X,hx,_⟩ := path_before_cut (q:=q) (Table.bound a.1.choose_spec)
  obtain ⟨Y,hy,_⟩ := path_before_cut (q:=q) (Table.bound b.1.choose_spec)
  change toLex ((seen C q).map (moving σ C B q d),endFee σ C q) <
    toLex ((seen A q).map (moving τ A B q d),endFee τ A q)
  rw [hx,hy,if_pos a,if_pos b]
  simp only [List.map_append,List.cons_append,List.nil_append,same]
  exact Prod.Lex.left _ _ (List.Lex.append_left _ (.rel lt) _)

/-- 四份表用原有价格独立计算。两次比较可用不同费率。 -/
structure Inputs (F G : Rule) (C A B : Table) (q d j : ℕ) : Prop where
  before : Check F (left q d) (left q d) C A q (q+d)
  after : Check G (right q d) (right q d) B C (q+d) (j+d)
  old : shown C q (q+d)
  up : shown A q (q+d)
  star : shown B (q+d) (j+d)
  actual : shown C (q+d) (j+d)

def Compared (C A B : Table) (q d j : ℕ) :=
  let L := view (left q d) A q
  let R := view (right q d) B (q+d)
  let U := view (left q d) C q
  let V := view (right q d) C (q+d)
  R = image (left q d) A B q d ∧ U < L ∧ R ≤ V ∧ (j < q+d → R < V) ∧
    image (left q d) C B q d < image (left q d) A B q d ∧ image (left q d) C B q d < V

variable {w a b : Expr}

theorem compared_of_copy (head : w.val.take 3 = [1,2,4]) (f : FirstFrom (code w) 2 q d j)
    (top : SlotMax (code w) (q+d) q g) (fee : secondRow < g)
    (t : ActualTrial w a b q d j g n) (r : PublicTrial (code a) (code b) q d)
    (c : Inputs F G (code w) (code a) (code b) q d j) :
    Compared (code w) (code a) (code b) q d j := by
  have w0 := t.window
  have o := code_order w
  have s := relative head
  have p := code_order a
  obtain ⟨e,q0⟩ := s.at_public o top.bit fee
  have k := copy_view w0 t.width t.width' t.start p q0 e t.here r
  obtain ⟨_,h,v,pre⟩ := t.certificate
  have z := virtual_smaller v
  rw [← records_before (pre.trans v.start.symm) (Nat.lt_succ_self _)] at z
  have u := first_diff s o t.start p t.same c.before c.old c.up z
  obtain ⟨_,m,l⟩ := w0.raised
  have i := shift_diff s o t.start p t.same c.before c.old c.up
    (s.supplied o c.old.2.1 top.bit fee).2 (t.start.supplied p c.up.2.1 m.bit (fee.trans l)).2 z (code b) d
  have a0 := star_cut f o h v pre t.width'
  have lt (j0 : j < q+d) := first_diff t.finish w0.ord s o a0.common c.after c.star c.actual
    (a0.strict (by rw [t.width'];omega))
  have le : view (right q d) (code b) (q+d) ≤ view (right q d) (code w) (q+d) := by
    rcases (f.within o).2.lt_or_eq with j0|j0
    · exact (lt (by omega)).le
    exact last_le t.finish w0.ord s o a0.common c.after c.star c.actual a0.last (by rw [t.width'];omega)
  exact ⟨k,u,le,lt,i,(i.trans_eq k.symm).trans_le le⟩

theorem compressed (head : w.val.take 3 = [1,2,4]) (f : FirstFrom (code w) 2 q d j)
    (top : SlotMax (code w) (q+d) q g) (fee : secondRow < g)
    (t : ActualTrial w a b q d j g n) (edge : Edge (code w) q d (j+d))
    (c : Inputs F G (code w) (code a) (code b) q d j) :
    Compared (code w) (code a) (code b) q d j := by
  have pub : publicAt (code w) q := t.here.imp_right ((t.same t.window.last.earlier).mpr)
  exact compared_of_copy head f top fee t (each f top fee pub edge t).copy c

theorem local_compressed (head : w.val.take 3 = [1,2,4]) (f : FirstFrom (code w) 2 q d j)
    (top : SlotMax (code w) (q+d) q g) (fee : secondRow < g)
    (t : ActualTrial w a b q d j g n) (u : Permit (code a) (code b) q d)
    (c : Inputs F G (code w) (code a) (code b) q d j) :
    Compared (code w) (code a) (code b) q d j :=
  compared_of_copy head f top fee t (permit_copy fee t u) c
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Mixed
