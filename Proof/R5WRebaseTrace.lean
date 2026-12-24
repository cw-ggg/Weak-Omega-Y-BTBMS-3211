import R5WRebaseScale
import R5WKeysAudit

/-! The colours of every token in a genuine column. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5WRebase
open R5WCode R5WInternal R5WBlocks R5WPool R5WBranches R5WHistory OneY.PairPTO.ACA
open R5WKeys (Token Tape tape traverse traverse_eq spool column spool_cells)
open Encodable Denumerable TBMS.Native
open scoped R5WCode R5WBlocks.Standard
noncomputable section

def dye (a : Nat) (w : Token) : Token := (w.1, if w.1 = 2 then freeze a (w.2-1) + 1 else 0)
theorem norm_traverse (t : ℕ) (x : Expr) : traverse (normE t x) = (traverse x).map (dye t) := by
  rw [traverse_eq,traverse_eq,columns_norm,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro c hc
  simp only [List.map_cons,List.map_append,List.map_nil,tape,entries_norm,List.flatMap_map,List.map_flatMap]
  congr 2
  apply List.flatMap_congr
  intro e he
  simp only [norm_traverse t e.2];rfl
termination_by ec x
decreasing_by exact (lt_entry _ _ he).trans (lt_column _ _ hc)

theorem norm_tape (t : ℕ) (c : Column) : tape (normC t c) = (tape c).map (dye t) := by
  rw [tape,tape,entries_norm,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro e _
  simp only [List.map_cons,List.map_append,List.map_nil,norm_traverse];rfl


open BTBMS.Scan R4Validity

theorem clean_expr (E : BTBMS.Forest) (w : Token) (h : w ∈ traverse (enc E)) :
    w.1 = 2 ∧ 0 < w.2 ∨ w.1 ≠ 2 ∧ w.2 = 0 := by
  match E with
  | .node cs =>
    rw [traverse_eq,columns,BTBMS.Tree.cols,List.flatMap_map,List.mem_flatMap] at h
    obtain ⟨c,hc,v⟩ := h
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at v
    rcases v with (rfl|v)|rfl
    · decide
    · simp only [tape,entries,List.flatMap_map,List.mem_flatMap] at v
      obtain ⟨⟨p,F⟩,e,g⟩ := v
      simp only [R4Validity.cell,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at g
      rcases g with rfl|g|rfl
      · exact .inl ⟨rfl,Nat.succ_pos _⟩
      · exact clean_expr F _ g
      decide
    decide
termination_by sizeOf E
decreasing_by
  have b := List.sizeOf_lt_of_mem hc
  have d := List.sizeOf_lt_of_mem e
  simp at d ⊢;omega

theorem clean_tape (c : BTBMS.Column) (w : Token) (h : w ∈ tape (R4Validity.col c)) :
    w.1 = 2 ∧ 0 < w.2 ∨ w.1 ≠ 2 ∧ w.2 = 0 := by
  apply clean_expr (.node [c]) w
  simp only [traverse_eq,columns,BTBMS.Tree.cols,List.map_cons,List.map_nil,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.mem_append,List.mem_cons,h,true_or,or_true]

variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {f g a b c : Raw.Func}

abbrev gap (v t : N) := diff R (R.pair v t)

def Mark (f B t w v : N) := R.left v = R.left w ∧
  ((R.left w = R.S R.one ∧ ∃ j < R.right w, R.S j = R.right w ∧
    ((j < t ∧ gap R (R.right w) t = R.zero ∧ R.right v = R.S (get R f j)) ∨
    (t ≤ j ∧ gap R (R.right w) t = R.S (gap R j t) ∧ R.right v = R.S (add R B (gap R j t))))) ∨
   (R.left w ≠ R.S R.one ∧ R.right w = R.zero ∧ R.right v = R.zero ∧ gap R (R.right w) t = R.zero))

def Prints (f B t x y : N) := len R x = len R y ∧ ∀ i < len R y, Mark R f B t (get R x i) (get R y i)

theorem mark_std (f B t : Nat) (w : Token) (h : w.1 = 2 ∧ 0 < w.2 ∨ w.1 ≠ 2 ∧ w.2 = 0) :
    Mark StdM f B t (encode w) (encode (dye (spec f B t) w)) := by
  change Mark StdM f B t (StdM.pair w.1 w.2) (StdM.pair w.1 (dye (spec f B t) w).2)
  simp only [Mark,StdM.left_pair,StdM.right_pair,gap,diff_std,add_std,dye,freeze_spec,
    show StdM.S = Nat.succ from rfl,show StdM.one = 1 from rfl,show StdM.zero = 0 from rfl]
  rcases h with ⟨u,l⟩|⟨u,l⟩
  · refine ⟨trivial,.inl ⟨u,w.2-1,by omega,by omega,?_⟩⟩
    rw [if_pos u]
    split <;> omega
  simp [u,l]

theorem prints_std (f B t : Nat) (c : BTBMS.Column) :
    Prints StdM f B t (column StdM (encode (R4Validity.col c)))
      (column StdM (norm StdM (StdM.pair (spec f B t) (encode (R4Validity.col c))))) := by
  simp only [norm_std,column,compute_std,ofNat_encode,norm_tape,Prints,len_std,spool_cells,
    List.length_map,true_and,get_std,List.getD_eq_getElem?_getD,List.getElem?_map]
  intro k l
  rw [List.getElem?_eq_getElem l,Option.map_some,Option.map_some,Option.map_some,Option.getD_some,Option.getD_some]
  exact mark_std _ _ _ _ (clean_tape _ _ (List.getElem_mem _))

theorem mark_pr (p : Raw.PR f) (q : Raw.PR b) (r : Raw.PR a) (s : Raw.PR g) (d : Raw.PR c) :
    Raw.PRPred (fun A z => Mark A (f A z) (b A z) (a A z) (g A z) (c A z)) := by
  have i := Raw.PR.id.left
  have j := Raw.PR.id.right
  have g := diff_pr.comp (s.right.pair r)
  have h := diff_pr.comp (j.pair (r.comp i))
  have k := s.left.eq Raw.PR.zero.succ.succ
  have l := j.lt (r.comp i)
  have x := l.and (((g.comp i).eq Raw.PR.zero).and ((d.right.comp i).eq (get_pr (p.comp i) j).succ))
  have y := l.neg.and (((g.comp i).eq h.succ).and ((d.right.comp i).eq (add_pr (q.comp i) h).succ))
  have u := ((j.succ.eq (s.right.comp i)).and (x.or y)).exBound s.right
  refine ((d.left.eq s.left).and ((k.and u).or (k.neg.and ((s.right.eq Raw.PR.zero).and
    ((d.right.eq Raw.PR.zero).and (g.eq Raw.PR.zero)))))).of_iff ?_
  intro M _ _ Y A z
  simp only [Mark,gap,A.left_pair,A.right_pair,not_lt]; rfl

theorem prints_pr (p : Raw.PR f) (q : Raw.PR b) (r : Raw.PR a) (s : Raw.PR g) (d : Raw.PR c) :
    Raw.PRPred (fun A z => Prints A (f A z) (b A z) (a A z) (g A z) (c A z)) := by
  have i := Raw.PR.id.left
  have j := Raw.PR.id.right
  have h := mark_pr (p.comp i) (q.comp i) (r.comp i) (get_pr (s.comp i) j) (get_pr (d.comp i) j)
  refine (((len_pr s).eq (len_pr d)).and (h.allBound (len_pr d))).of_iff ?_
  intro M _ _ Y A z
  simp only [Prints,A.left_pair,A.right_pair]

def BodyPrint (x f B : N) := ∀ i < len R (word R x), R5WKeys.has R x i → Prints R f B (phys R x)
  (R5WKeys.sheet R x i) (column R (value R (loc R x) f B i))

theorem bodyPrint_pr (x : Raw.PR a) (l : Raw.PR f) (w : Raw.PR b) :
    Raw.PRPred (fun A z => BodyPrint A (a A z) (f A z) (b A z)) := by
  have i := Raw.PR.id.left
  have j := Raw.PR.id.right
  have t := x.comp i
  have u := (show Raw.PR column from compute_pr _ _).comp (value_pr (loc_pr.comp t) (l.comp i) (w.comp i) j)
  have h := prints_pr (l.comp i) (w.comp i) (phys_pr t) (R5WKeys.sheet_pr t j) u
  refine (((R5WKeys.has_pr t j).imp h).allBound (len_pr (loc_pr.comp x).left.left)).of_iff ?_
  intro M _ _ Y A z
  simp only [BodyPrint,R5WBranches.word,layer,A.left_pair,A.right_pair]

theorem bodyPrint_std (X : Frame) (f B : Nat) : BodyPrint StdM X.z f B := by
  intro i _ h
  have t := h.2.1
  rw [X.location] at t
  simp only [site,layer,StdM.left_pair,StdM.right_pair,add_std,R5WBranches.length] at t
  rw [R5WKeys.sheet,value,← phys,X.physical,X.location]
  simp only [R5WBlocks.colAt,raw,site,layer,StdM.left_pair,StdM.right_pair,add_std,R5WBranches.cellAt t]
  exact prints_std f B X.m _

def AuditCol (u : N) := ∀ z < R.S u,
  (EarlierCol R D (R.left z) (R.right z) ∨ R.left z = R.right z ∨ EarlierCol R D (R.right z) (R.left z)) ∧
  R5WKeys.Flat R D (R.left z) (R.right z) ∧
    ∀ B < R.S u, Ready R m u B z → BodyPrint R (R.left z) (R.right z) B

theorem auditCol_pr : Raw.PRPred (fun A z => AuditCol A D z) := by
  have i := Raw.PR.id.left
  have j := Raw.PR.id.right
  have z := i.right
  have t := ((ready_pr m i.left j z).imp (bodyPrint_pr z.left z.right j)).allBound i.succ
  have a := (earlier_pr D j.left j.right).or ((j.left.eq j.right).or (earlier_pr D j.right j.left))
  refine ((a.and ((R5WKeys.flat_pr D j.left j.right).and t)).allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ Y A z
  simp only [AuditCol,A.left_pair,A.right_pair]

def colGuard : Extra m where
  check A := AuditCol A D
  pr := auditCol_pr D
  std _ _ z _ := by
    refine ⟨?_,R5WKeys.flat_std D _ _,?_⟩
    · rw [Standard.earlier,Standard.earlier]
      exact (lt_trichotomy _ _).imp_right (Or.imp_left fun e => by simpa only [encode_ofNat] using congrArg encode e)
    intro B _ h
    obtain ⟨X,l⟩ := realized_std h.1
    rw [← l]; exact bodyPrint_std _ _ _

open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent OneY.PairPTO.ACA.Second
variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (M : RawModel (Tests V)) {d h : Num V → Num V} {Q : Extra m}

structure Colours (d : N → N) : Prop where
  tri : ∀ x y, EarlierCol R D x y ∨ x = y ∨ EarlierCol R D y x
  flat : ∀ x y, R5WKeys.Flat R D x y
  read : ∀ x f B, Covered R d x → Cap R x f B → BodyPrint R x f B

theorem colours (names : BareRun.Named H) (b : Book M H D Q d h)
    (ad : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier M (d j) (d i))
    (ok : ∀ n, (colGuard D).check M (d n)) : Colours M D d := by
  have t (x y) : (EarlierCol M D x y ∨ x = y ∨ EarlierCol M D y x) ∧ R5WKeys.Flat M D x y := by
    obtain ⟨n,l⟩ := R5WMixedRows.unbounded M names ad fall (M.pair x y)
    have w := ok n _ ((lt_next M).mpr l)
    rw [M.left_pair,M.right_pair] at w
    exact And.intro w.1 w.2.1
  refine ⟨fun x y => (t x y).1,fun x y => (t x y).2,?_⟩
  intro x f B p a
  obtain ⟨l,t⟩ := available M b p a
  obtain ⟨n,r⟩ := R5WMixedRows.unbounded M names ad fall l
  obtain ⟨u,v,w⟩ := t _ r
  simpa only [M.left_pair,M.right_pair] using (ok n _ v).2.2 _ u w
end
end R5WRebase
