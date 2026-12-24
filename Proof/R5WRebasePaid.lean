import R5WRebaseAudit

/-! Read open residuals at a one-empty cut. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WRebase
open R5WCode R5WInternal R5WBlocks R5WPool R5WBranches R5WMixedRows OneY.PairPTO.ACA Classical
open R5WMixed (Bare Shut bare_pr tail tail_std)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {f g a b c e h : Raw.Func} {x y i j : N}

def paidCol (z f B k : N) :=
  let c := colAt R (raw R z) k
  norm R (R.pair (R.pair f (R.pair B (number R z)))
    (@ite N (k = R.zero ∧ Bare R z) (propDecidable _) (tail R c) c))

theorem paidCol_pr (u : Raw.PR a) (v : Raw.PR f) (w : Raw.PR b) (k : Raw.PR g) :
    Raw.PR (fun A z => paidCol A (a A z) (f A z) (b A z) (g A z)) := by
  have c := col_pr (u.left.left.pair u.right) k
  have d := choose_pr ((k.eq Raw.PR.zero).and (bare_pr u)) ((show Raw.PR tail from compute_pr _ _).comp c) c
  exact (show Raw.PR norm from compute_pr _ _).comp ((v.pair (w.pair (add_pr u.left.right u.right))).pair d)

def PaidLT (z f v g B : N) := ∃ k < len R (layer R v), present R v k ∧
  (∀ i < k, present R v i → present R z i ∧ paidCol R z f B i = paidCol R v g B i) ∧
  (¬present R z k ∨ EarlierCol R D (paidCol R z f B k) (paidCol R v g B k))

theorem paid_pr (u : Raw.PR a) (l : Raw.PR f) (v : Raw.PR c) (r : Raw.PR g) (w : Raw.PR b) :
    Raw.PRPred (fun A z => PaidLT A D (a A z) (f A z) (c A z) (g A z) (b A z)) := by
  have p := Raw.PR.id.left
  have k := Raw.PR.id.right
  have x := u.comp p
  have y := v.comp p
  have t := paidCol_pr (x.comp p) (l.comp p.left) (w.comp p.left) k
  have s := paidCol_pr (y.comp p) (r.comp p.left) (w.comp p.left) k
  have pre := ((present_pr (y.comp p) k).imp ((present_pr (x.comp p) k).and (t.eq s))).allBound k
  have d := earlier_pr D (paidCol_pr x (l.comp p) (w.comp p) k) (paidCol_pr y (r.comp p) (w.comp p) k)
  refine (((present_pr y k).and (pre.and ((present_pr x k).neg.or d))).exBound (len_pr v.left.left)).of_iff ?_
  intro M _ _ Y A z
  simp only [PaidLT,layer,A.left_pair,A.right_pair]

def Mixed (z f v g B : N) :=
  (Shut R z ∧ (¬Shut R v ∨ CleanLT R D z v)) ∨
  (¬Shut R z ∧ ¬Shut R v ∧ ((Bare R z ∧ ¬Bare R v) ∨ ((Bare R z ↔ Bare R v) ∧ PaidLT R D z f v g B)))

theorem mixed_pr (u : Raw.PR a) (l : Raw.PR f) (v : Raw.PR c) (r : Raw.PR g) (w : Raw.PR b) :
    Raw.PRPred (fun A z => Mixed A D (a A z) (f A z) (c A z) (g A z) (b A z)) := by
  have x := closed_pr u.left.left u.right
  have y := closed_pr v.left.left v.right
  have p := bare_pr u
  have q := bare_pr v
  exact (x.and (y.neg.or (clean_pr D u v))).or (x.neg.and (y.neg.and
    ((p.and q.neg).or ((p.iff q).and (paid_pr D u l v r w)))))
end
noncomputable section
open TBMS.Native Denumerable
open scoped R5WCode R5WBlocks.Standard
variable {m : Nat} (D : Decoder m)
def paidText (z f B : Nat) : Lex (Nat → WithBot Column) := toLex fun k =>
  if present StdM z k then ↑(ofNat Column (paidCol StdM z f B k)) else ⊥

theorem paid_std (f g B x b i y c j : Nat) (hj : j < len StdM y) :
    PaidLT StdM D (site StdM x b i) f (site StdM y c j) g B ↔
      paidText (site StdM x b i) f B < paidText (site StdM y c j) g B := by
  let z := site StdM x b i
  let v := site StdM y c j
  have inj : Function.Injective (ofNat Column) := fun s t e => by
    simpa only [encode_ofNat] using congrArg Encodable.encode e
  have same (k : Nat) (p : present StdM v k) : ofLex (paidText z f B) k = ofLex (paidText v g B) k ↔
      present StdM z k ∧ paidCol StdM z f B k = paidCol StdM v g B k := by
    by_cases q : present StdM z k
    · simp only [paidText,ofLex_toLex,if_pos p,if_pos q,WithBot.coe_eq_coe,inj.eq_iff,and_iff_right q]
    simp [paidText,p,q]
  have diff (k : Nat) (p : present StdM v k) : ofLex (paidText z f B) k < ofLex (paidText v g B) k ↔
      ¬present StdM z k ∨ EarlierCol StdM D (paidCol StdM z f B k) (paidCol StdM v g B k) := by
    by_cases q : present StdM z k <;> simp [paidText,p,q,Standard.earlier]
  constructor
  · rintro ⟨k,_,p,t,d⟩
    refine ⟨k,fun l h => ?_,(diff _ p).mpr d⟩
    have g := earlier_present hj p h
    exact (same _ g).mpr (t _ h g)
  rintro ⟨k,t,d⟩
  have p : present StdM v k := by
    by_contra no
    change ofLex (paidText z f B) k < ofLex (paidText v g B) k at d
    simp [paidText,no] at d
  exact ⟨k,(shift_ge StdM _ _).trans_lt p.1,p,fun l h u => (same _ u).mp (t l h),(diff k p).mp d⟩

end
open R5WHistory Encodable Denumerable
noncomputable section
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank R5WBodies
open R5WSiblings (pad pad_lt_iff)
open scoped R5WCode R5WBlocks.Standard
variable {E F : Forest} {π : Route} {p : Line} {i : Nat} {a : ColAddr}

open R5WMixed (here cut rest slice_head)

theorem paid_eq (f B : Nat) (src : InL E) (v : Context E π p F) (hi : i < F.cols.length) :
    paidText (here F p i) f B = pad (enc ((Tree.node
      (cut (here F p i) F.cols[i] :: rest E ⟨π,i⟩)).map (freeze (spec f B (p.length+i))))).columns := by
  apply congrArg toLex
  funext k
  simp only [columns,Tree.map,Tree.cols,treeMapCols_eq_map,List.getElem?_map,here,present_iff src v hi]
  cases k with
  | zero =>
    have l : i+0 < stop E ⟨π,i⟩ := row_stop src (mem v hi)
    rw [if_pos l]
    simp only [List.getElem?_cons_zero,Option.map_some,paidCol,number,bottom,
      R5WBlocks.colAt,raw,layer,site,StdM.left_pair,StdM.right_pair,add_std,Nat.add_zero,
      cellAt hi,show StdM.zero = 0 from rfl,cut]
    by_cases h : Bare StdM (StdM.pair (StdM.pair (code F) p.length) i) <;>
      simp only [h,true_and,and_false,if_false,if_true,tail_std,norm_std,norm_col,ofNat_encode] <;> rfl
  | succ k =>
    rw [List.getElem?_cons_succ]
    have row (c : Column) : (rest E ⟨π,i⟩)[k]? = some c ↔
        (⟨π,i+(k+1)⟩ : ColAddr) ∈ blockCols E ⟨π,i⟩ ∧ E.colAt ⟨π,i+(k+1)⟩ = some c := by
      rw [← slice_row src,slice_head src v hi,Tree.cols,List.getElem?_cons_succ]
    cases e : (rest E ⟨π,i⟩)[k]? with
    | none =>
      have no : ¬ i+(k+1) < stop E ⟨π,i⟩ := by
        intro l
        have m : (⟨π,i+(k+1)⟩ : ColAddr) ∈ blockCols E ⟨π,i⟩ :=
          (row_iff src).mpr ⟨Nat.le_add_right _ _,l⟩
        obtain ⟨t,g⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff ..).mp (block_mem.mp m).1)
        have f := (row t).mpr ⟨m,g⟩
        rw [e] at f;contradiction
      rw [if_neg no];rfl
    | some c =>
      obtain ⟨m,g⟩ := (row _).mp e
      rw [Tree.colAt,v.atF,Option.bind_some] at g
      obtain ⟨l,eq⟩ := List.getElem?_eq_some_iff.mp g
      simp only [if_pos ((row_iff src).mp m).2,paidCol,number,bottom,R5WBlocks.colAt,raw,layer,
        site,StdM.left_pair,StdM.right_pair,add_std,show StdM.zero = 0 from rfl,
        Nat.succ_ne_zero,false_and,if_false,cellAt l,eq,norm_std,norm_col,ofNat_encode,Option.map_some]
      rfl
end
end R5WRebase
