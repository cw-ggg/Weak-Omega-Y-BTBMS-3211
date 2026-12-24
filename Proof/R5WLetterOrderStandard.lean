import R5WLetterOrderCode
/-! 同层的根只要求首父相同。母记录本身不必在这一层。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5WLetterOrder
open R5WCode R5WInternal R5WBranches R5WPool R5WHistory R5WRebase R5WBlocks OneY.PairPTO.ACA
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5WBodies Encodable Denumerable Classical
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {m : Nat} (D : Decoder m) {x y B : Nat}

structure Child (x B : Nat) extends Frame where
  addr : z = place StdM x
  valid : Direct StdM x B

namespace Child
variable (X : Child x B) (Y : Child y B)

theorem idx : index StdM x = X.r := by rw [index,← X.addr]
theorem word_eq : word StdM (place StdM x) = code X.F := X.addr ▸ X.y
theorem site_eq : atSite StdM x = R5WMixed.here X.F X.p X.r := by
  rw [atSite,← X.addr];exact X.location

theorem base_eq : X.p.length = par StdM x + 1 := X.b.symm.trans (X.addr ▸ X.valid.1)

theorem head : (parents X.E X.a)[0]? = some (par StdM x) := by
  have h := X.valid.2.1
  rw [X.word_eq,X.idx,cellAt X.here,parent_std (X.ctx.current (List.getElem?_eq_getElem X.here))] at h
  exact h

theorem edge : ∃ a, up X.E X.a = some a ∧ a.num 0 = par StdM x := by
  obtain ⟨a,h⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff ..).mpr
    ⟨Nat.zero_le _,parent_lt_num X.src.1 X.head⟩)
  exact ⟨a,by unfold R5KRank.up;rw [X.head,Option.bind_some,h],ColAddr.resolve_num h⟩

abbrev block := full X.E X.a (tab StdM x) B

theorem form : R5WRebase.Form (R5WMixed.here X.F X.p X.r) (tab StdM x) B X.block (paid X.E X.a) := by
  apply R5WRebase.form X.src X.ctx X.here
  · have h := X.head
    rw [parents,X.ctx.current (List.getElem?_eq_getElem X.here),Option.getD_some] at h
    intro e;rw [e] at h;contradiction
  intro q h
  rw [Option.some.inj (h.symm.trans X.head)]
  exact X.valid.2.2.1

include X Y in
theorem priced_iff : priced StdM D x y B ↔ X.block < Y.block := by
  rw [priced,X.site_eq,Y.site_eq]
  refine of_form D X.form Y.form ?_ (paid_std D _ _ _ _ _ _ _ _ _ (by rw [length];exact Y.here))
  exact fun p q => clean_paid D X.src X.ctx ((R5WMixed.shut_iff _ X.here).mp p)
    Y.src Y.ctx ((R5WMixed.shut_iff _ Y.here).mp q)

abbrev lifted := X.block.map (liftBy B (index StdM x))

theorem lift_eq : X.lifted = (slice X.E X.a).map (freeze (spec (tab StdM x) B (par StdM x))) := by
  obtain ⟨a,p,w⟩ := X.edge
  have k : X.a.num 0 - (a.num 0 + 1) = index StdM x := by
    rw [Frame.a,X.ctx.number,X.base_eq,w,X.idx,Nat.add_sub_cancel_left]
  have t := align X.src p (tab StdM x) B (by rw [w];exact X.valid.2.2.1)
    (by rw [w];exact fun j l => not_lt.mp (X.valid.2.2.2 _ l))
  rw [k,w] at t;exact t

def line (x B : Nat) : Lex (Nat → WithBot TBMS.Native.Column) := toLex fun k =>
  if present StdM (atSite StdM x) k then ↑(ofNat TBMS.Native.Column (paint StdM x B k)) else ⊥

theorem line_eq : line x B = R5WSiblings.pad (R4Validity.enc X.lifted).columns := by
  rw [X.lift_eq]
  apply congrArg toLex
  funext k
  have ww : slice X.E X.a = .node (slice X.E X.a).cols := by cases slice X.E X.a; rfl
  rw [ww]
  simp only [X.site_eq,R5WMixed.here,present_iff X.src X.ctx X.here,R4Validity.columns,Tree.map,Tree.cols,
    treeMapCols_eq_map,List.getElem?_map]
  change _ = Option.map R4Validity.col (Option.map (Tree.mapCol (freeze (spec (tab StdM x) B (par StdM x)))) (slice X.E X.a).cols[k]?)
  cases e : (slice X.E X.a).cols[k]? with
  | none =>
    have no : ¬ X.r+k < X.last := by
      intro l
      have a := X.in_block (Nat.le_add_right _ k) l
      obtain ⟨c,f⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff ..).mp (block_mem.mp a).1)
      have g := (slice_row (a := X.a) X.src k c).mpr ⟨a,f⟩
      rw [e] at g;contradiction
    rw [if_neg no];rfl
  | some c =>
    obtain ⟨m,h⟩ := (slice_row X.src k c).mp e
    change X.E.colAt ⟨X.π,X.r+k⟩ = some c at h
    rw [Tree.colAt,X.ctx.atF,Option.bind_some] at h
    obtain ⟨l,w⟩ := List.getElem?_eq_some_iff.mp h
    rw [if_pos ((row_iff X.src).mp m).2]
    simp only [paint,X.site_eq,R5WMixed.here,R5WBlocks.colAt,raw,layer,site,StdM.left_pair,StdM.right_pair,
      add_std,cellAt l,w,norm_std,norm_col,ofNat_encode,Option.map_some];rfl

include Y in
theorem whole_line (x : Nat) : Whole StdM D x y B ↔ line x B < line y B := by
  have inj : Function.Injective (ofNat TBMS.Native.Column) := fun s t e => by
    simpa only [encode_ofNat] using congrArg encode e
  have same (k : Nat) (p : present StdM (atSite StdM y) k) : ofLex (line x B) k = ofLex (line y B) k ↔
      present StdM (atSite StdM x) k ∧ paint StdM x B k = paint StdM y B k := by
    by_cases q : present StdM (atSite StdM x) k
    · simp only [line,ofLex_toLex,if_pos p,if_pos q,WithBot.coe_eq_coe,inj.eq_iff,and_iff_right q]
    simp [line,p,q]
  have diff (k : Nat) (p : present StdM (atSite StdM y) k) : ofLex (line x B) k < ofLex (line y B) k ↔
      ¬present StdM (atSite StdM x) k ∨ EarlierCol StdM D (paint StdM x B k) (paint StdM y B k) := by
    by_cases q : present StdM (atSite StdM x) k <;> simp [line,p,q,Standard.earlier]
  constructor
  · rintro ⟨k,_,p,t,d⟩
    refine ⟨k,fun l h => ?_,(diff _ p).mpr d⟩
    have g : present StdM (atSite StdM y) l := by
      rw [Y.site_eq] at p ⊢
      exact earlier_present (by rw [length];exact Y.here) p h
    exact (same _ g).mpr (t _ h g)
  rintro ⟨k,t,d⟩
  have p : present StdM (atSite StdM y) k := by
    by_contra no
    change ofLex (line x B) k < ofLex (line y B) k at d
    simp [line,no] at d
  exact ⟨k,(shift_ge StdM _ _).trans_lt p.1,p,fun l h u => (same _ u).mp (t l h),(diff k p).mp d⟩

include X Y in
theorem whole (h : index StdM x = index StdM y) : Whole StdM D x y B ↔ priced StdM D x y B := by
  rw [whole_line D Y,X.line_eq,Y.line_eq,R5WSiblings.pad_lt_iff,priced_iff D X Y,lifted,lifted,h,lift_lt]

include X Y in
theorem pair : Pair StdM D x y B := by
  refine ⟨whole D X Y,?_⟩
  intro w p t l inc
  have word : word StdM (place StdM y) = code X.F := w.symm.trans X.word_eq
  have b : base StdM (place StdM y) = X.p.length := Y.valid.1.trans (by rw [← p,X.base_eq];rfl)
  have valid : col StdM (place StdM y) < X.F.cols.length := by
    have e := Y.here
    rw [← Y.idx,← length,← Y.word_eq,word,length] at e
    exact e
  let Z : Child y B := ⟨⟨_,X.E,X.F,X.π,X.p,X.std,X.ctx,word,b,valid⟩,rfl,Y.valid⟩
  rw [priced_iff D X Z,block,block,← t]
  obtain ⟨a,e,n⟩ := X.edge
  have le : X.r ≤ Z.r := by rw [← X.idx,← Z.idx];exact le_of_not_gt l
  have eq : up X.E Z.a = some a := by
    have h : (parents X.E Z.a)[0]? = some (par StdM x) := p.symm ▸ Z.head
    unfold R5KRank.up at e ⊢
    rw [h,Option.bind_some]
    rw [X.head,Option.bind_some] at e
    rcases le.eq_or_lt with v|v
    · change ColAddr.resolve 0 ⟨X.π,Z.r⟩ _ = _
      rw [← v];exact e
    have g : Z.a.resolve 0 (X.a.num 0) = some X.a := (ColAddr.resolve_spec ..).mpr ⟨.inr ⟨rfl,v⟩,rfl⟩
    rw [← ColAddr.resolve_of_resolve_lt g (parent_lt_num X.src.1 X.head)]
    exact e
  exact weak_full X.std (mem X.ctx X.here) (mem Z.ctx Z.here) e eq rfl le
    (by rw [n];exact X.valid.2.2.1) (by rw [n];exact fun j h => inc j ((lt_next StdM).mpr h))
end Child

def extra : Extra m where
  check R := Check R D
  pr := check_pr D
  std := by
    intro u _ B _ x _ p a y _ q b
    obtain ⟨X,e⟩ := realized_std p
    obtain ⟨Y,d⟩ := realized_std q
    exact Child.pair D ⟨X,e,a⟩ ⟨Y,d,b⟩
end
end R5WLetterOrder
