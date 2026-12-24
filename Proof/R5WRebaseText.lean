import R5WRebaseRestore

/-! Standard meaning of the numerical block comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5WRebase
open R5WCode R5WInternal R5WBlocks R5WPool R5WHistory OneY.PairPTO.ACA Classical
open TBMS.Native Denumerable
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m)

def text (z f B : Nat) : Lex (Nat → WithBot Column) := toLex fun k =>
  if present StdM z k then ↑(ofNat Column (value StdM z f B k)) else ⊥

theorem block_std (f g B x b i y c j : Nat) (hj : j < len StdM y) :
    BlockLT StdM D (site StdM x b i) f (site StdM y c j) g B ↔
      text (site StdM x b i) f B < text (site StdM y c j) g B := by
  let z := site StdM x b i
  let v := site StdM y c j
  have inj : Function.Injective (ofNat Column) := fun s t e => by
    simpa only [encode_ofNat] using congrArg Encodable.encode e
  have same (k : Nat) (p : present StdM v k) : ofLex (text z f B) k = ofLex (text v g B) k ↔
      present StdM z k ∧ value StdM z f B k = value StdM v g B k := by
    by_cases q : present StdM z k
    · simp only [text,ofLex_toLex,if_pos p,if_pos q,WithBot.coe_eq_coe,inj.eq_iff,and_iff_right q]
    simp [text,p,q]
  have diff (k : Nat) (p : present StdM v k) : ofLex (text z f B) k < ofLex (text v g B) k ↔
      ¬present StdM z k ∨ EarlierCol StdM D (value StdM z f B k) (value StdM v g B k) := by
    by_cases q : present StdM z k <;> simp [text,p,q,Standard.earlier]
  constructor
  · rintro ⟨k,_,p,t,d⟩
    refine ⟨k,fun l h => ?_,(diff _ p).mpr d⟩
    have g := earlier_present hj p h
    exact (same _ g).mpr (t _ h g)
  rintro ⟨k,t,d⟩
  have p : present StdM v k := by
    by_contra no
    change ofLex (text z f B) k < ofLex (text v g B) k at d
    simp [text,no] at d
  exact ⟨k,(shift_ge StdM _ _).trans_lt p.1,p,fun l h u => (same _ u).mp (t l h),(diff k p).mp d⟩

end
noncomputable section
open R5WBranches BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5WBodies
open R5WSiblings (pad pad_lt_iff)
open R5WMixedRows (entry C lead lead_mono)
namespace Frame
variable (X Y : Frame) {i j k : Nat} {m : Nat} (D : Decoder m)

theorem location : loc StdM X.z = site StdM (code X.F) X.p.length X.r := by
  rw [← X.y,← X.b]
  simp only [site,R5WBranches.word,base,r,col,layer,bottom,StdM.pair_unpair]

theorem all_read (f b : Nat) (hi : i < X.F.cols.length) :
    text (site StdM (code X.F) X.p.length i) f b =
      pad (R4Validity.enc ((slice X.E (X.u i)).map (freeze (spec f b (X.p.length+i))))).columns := by
  apply congrArg toLex
  funext k
  have ww : slice X.E (X.u i) = .node (slice X.E (X.u i)).cols := by cases slice X.E (X.u i);rfl
  rw [ww]
  simp only [present_iff X.src X.ctx hi,R4Validity.columns,Tree.map,Tree.cols,treeMapCols_eq_map,
    List.getElem?_map]
  change _ = Option.map R4Validity.col (Option.map (Tree.mapCol (freeze (spec f b (X.p.length+i)))) (slice X.E (X.u i)).cols[k]?)
  cases e : (slice X.E (X.u i)).cols[k]? with
  | none =>
    have no : ¬ i+k < X.endAt i := by
      intro l
      have m : X.u (i+k) ∈ blockCols X.E (X.u i) := (row_iff X.src).mpr ⟨Nat.le_add_right _ _,l⟩
      obtain ⟨c,f⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff ..).mp (block_mem.mp m).1)
      have g := (slice_row (a := X.u i) X.src k c).mpr ⟨m,f⟩
      rw [e] at g;contradiction
    rw [if_neg no];rfl
  | some c =>
    obtain ⟨m,h⟩ := (slice_row X.src k c).mp e
    change X.E.colAt ⟨X.π,i+k⟩ = some c at h
    rw [Tree.colAt,X.ctx.atF,Option.bind_some] at h
    obtain ⟨l,w⟩ := List.getElem?_eq_some_iff.mp h
    rw [if_pos ((row_iff X.src).mp m).2]
    simp only [value,number,bottom,R5WBlocks.colAt,raw,layer,site,StdM.left_pair,StdM.right_pair,
      add_std,cellAt l,w,norm_std,norm_col,ofNat_encode,Option.map_some];rfl

theorem less_std (f g B : Nat) (hi : i < X.n) (hj : j < Y.n) :
    Less StdM D X.z f i Y.z g j B ↔ full X.E (X.t i) f B < full Y.E (Y.t j) g B := by
  rw [less_iff StdM D f g B hi hj,entry,entry,X.y,Y.y,X.b,Y.b,
      block_std D _ _ _ _ _ _ _ _ _ (by rw [length]; exact Y.lim hj),
      X.all_read _ _ (X.lim hi),Y.all_read _ _ (Y.lim hj),pad_lt_iff,full,full,t,t,u,u,
      X.ctx.number,Y.ctx.number]
  rfl

theorem live_iff : present StdM (loc StdM X.z) (k+1) ↔ k < X.size := by
  rw [X.location,present_iff X.src X.ctx X.here]
  change _ < X.last ↔ k < X.last - (X.r+1);omega

theorem value_eq (f B k : Nat) :
    ofNat C (value StdM (loc StdM X.z) f B (k+1)) = X.paint (spec f B X.m) k := by
  rw [X.location]
  simp only [value,number,bottom,R5WBlocks.colAt,raw,layer,site,StdM.left_pair,StdM.right_pair,
    add_std,show X.r+(k+1) = X.r+1+k by omega,paint]
  simp only [normalized,norm,compute_std,
    show StdM.pair = Nat.pair from rfl,Nat.unpair_pair,ofNat_encode]
  rfl

theorem difference (f g B : Nat) (lt : BodyLT StdM D X.z f Y.z g B) :
    Diff (X.row (spec f B X.m)) (Y.row (spec g B Y.m)) := by
  obtain ⟨k,_,h,q,p,d⟩ := lt
  cases k with
  | zero => exact (lt_irrefl _ h).elim
  | succ k =>
    have ky : k < Y.size := Y.live_iff.mp q
    have pre (j) (l : j < k) : j < X.size ∧ X.paint (spec f B X.m) j = Y.paint (spec g B Y.m) j := by
      obtain ⟨u,v⟩ := p (j+1) (Nat.succ_lt_succ l) (Nat.succ_pos _) (Y.live_iff.mpr (l.trans ky))
      exact ⟨X.live_iff.mp u,by rw [← X.value_eq,← Y.value_eq,v]⟩
    refine ⟨k,ky,fun j l => (pre j l).2,?_⟩
    by_cases l : k < X.size
    · have a := d.resolve_left (not_not.mpr (X.live_iff.mpr l))
      rw [Standard.earlier,X.value_eq,Y.value_eq] at a
      exact .inr ⟨l,a⟩
    exact .inl (le_antisymm (le_of_not_gt fun a => (lt_irrefl _ (pre _ a).1)) (not_lt.mp l))

def block (i d : Nat) := pad (R4Validity.enc ((slice X.E (X.t i)).map (freeze d))).columns

theorem block_read (f B k : Nat) (hi : i < X.n) : ofLex (X.block i (spec f B X.m)) k =
    if X.start i+k < X.start (i+1) then (↑(X.paint (spec f B X.m) (X.start i+k)) : WithBot C) else ⊥ := by
  have a := X.start_eq hi
  have b := X.stop_eq hi
  have eq : X.r+1+(X.start i+k) = X.atI i+k := by omega
  have key : (slice X.E (X.t i)).map (freeze (spec f B X.m)) =
      .node ((slice X.E (X.t i)).cols.map (Tree.mapCol (freeze (spec f B X.m)))) := by
    cases slice X.E (X.t i);simp only [Tree.map,Tree.cols,treeMapCols_eq_map]
  unfold block
  rw [key,R4Validity.columns]
  change @Eq (WithBot C) ((((slice X.E (X.t i)).cols.map (Tree.mapCol (freeze (spec f B X.m)))).map R4Validity.col)[k]?) _
  simp only [List.getElem?_map,paint,eq]
  cases e : (slice X.E (X.t i)).cols[k]? with
  | none =>
    have no : ¬ X.start i+k < X.start (i+1) := by
      intro l
      have m : X.u (X.atI i+k) ∈ blockCols X.E (X.t i) := (row_iff X.src).mpr
        ⟨Nat.le_add_right _ _,show X.atI i+k < X.endAt (X.atI i) by omega⟩
      obtain ⟨c,f⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff ..).mp (block_mem.mp m).1)
      have g := (slice_row (a := X.t i) X.src k c).mpr ⟨m,f⟩
      rw [e] at g;contradiction
    rw [if_neg no];rfl
  | some c =>
    obtain ⟨m,f⟩ := (slice_row X.src k c).mp e
    have z : X.atI i+k < X.endAt (X.atI i) := ((row_iff X.src).mp m).2
    change X.E.colAt ⟨X.π,X.atI i+k⟩ = some c at f
    rw [Tree.colAt,X.ctx.atF,Option.bind_some] at f
    obtain ⟨l,w⟩ := List.getElem?_eq_some_iff.mp f
    rw [if_pos (show X.start i+k < X.start (i+1) by omega),cellAt l,ofNat_encode,w,norm_col];rfl

def Table (f B : Nat) := get StdM f X.m = B ∧ ∀ p < X.m, get StdM f p ≤ B

variable {f g B : Nat}

theorem aligned (hi : i < X.n) (a : X.Table f B) :
    (full X.E (X.t i) f B).map (liftBy B (X.start i)) =
      (slice X.E (X.t i)).map (freeze (spec f B X.m)) := by
  have n : X.a.num 0 = X.m := X.ctx.number _
  have s : X.start i = (X.t i).num 0 - (X.a.num 0 + 1) := by
    rw [t,u,X.ctx.number,n];have := X.start_eq hi; unfold m;omega
  rw [s,← n]
  exact align X.src (X.edge hi) f B (by rw [n];exact a.1) (by rw [n];exact a.2)

theorem compare_block (hx : i < X.n) (hy : i < Y.n) (e : X.start i = Y.start i)
    (a : X.Table f B) (b : Y.Table g B) :
    X.block i (spec f B X.m) < Y.block i (spec g B Y.m) ↔ full X.E (X.t i) f B < full Y.E (Y.t i) g B := by
  rw [block,block,pad_lt_iff,← X.aligned hx a,← Y.aligned hy b,e,lift_lt]

theorem match_block (hx : i < X.n) (hy : i < Y.n) (e : X.start i = Y.start i)
    (h : Match (X.row (spec f B X.m)) (Y.row (spec g B Y.m)) i) : X.block i (spec f B X.m) = Y.block i (spec g B Y.m) := by
  apply ofLex.injective
  funext k
  have w : X.start (i+1) = Y.start (i+1) := h.1
  rw [X.block_read f B k hx,Y.block_read g B k hy,w,e]
  split
  · rename_i l
    exact congrArg (fun c : C => (↑c : WithBot C)) (h.2 _ (Nat.le_add_right _ _) l)
  rfl

theorem before_block (hx : i < X.n) (hy : i < Y.n) (e : X.start i = Y.start i)
    (h : R5WBodies.Before (X.row (spec f B X.m)) (Y.row (spec g B Y.m)) i) : X.block i (spec f B X.m) < Y.block i (spec g B Y.m) := by
  obtain ⟨k,l,t,pre,d⟩ := h
  change Y.start i ≤ k at l
  change k < Y.start (i+1) at t
  change k = X.start (i+1) ∨ k < X.start (i+1) ∧ X.paint (spec f B X.m) k < Y.paint (spec g B Y.m) k at d
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨j,fun k a => ?_,?_⟩
  · change ofLex (X.block i (spec f B X.m)) k = ofLex (Y.block i (spec g B Y.m)) k
    change k < j at a
    rw [X.block_read f B k hx,Y.block_read g B k hy,e,if_pos (by omega),if_pos (by omega)]
    exact congrArg (fun c : C => (↑c : WithBot C)) (pre _ (Nat.le_add_right _ _) (Nat.add_lt_add_left a _))
  change ofLex (X.block i (spec f B X.m)) j < ofLex (Y.block i (spec g B Y.m)) j
  rw [X.block_read f B j hx,Y.block_read g B j hy,e,if_pos t]
  rcases d with w|⟨a,b⟩
  · rw [if_neg w.not_lt];exact WithBot.bot_lt_coe _
  rw [if_pos a];exact WithBot.coe_lt_coe.mpr b

theorem split_full (a : X.Table f B) (b : Y.Table g B) (lt : BodyLT StdM D X.z f Y.z g B) :
    ∃ i < Y.n, (∀ j < i, j < X.n ∧ full X.E (X.t j) f B = full Y.E (Y.t j) g B) ∧
      (i < X.n → full X.E (X.t i) f B < full Y.E (Y.t i) g B) := by
  obtain ⟨i,hy,pre,d⟩ := divideBy (fun a b : C => a < b) Nat.zero_le (by intro i;cases i with | zero => exact .inl rfl | succ n => exact .inr ⟨n,rfl⟩)
    (fun _ _ => Nat.lt_succ_iff) (fun a b h => Nat.sub_le_sub_right (lead_mono a b h) _)
    (X.layout f B) (Y.layout g B) (by
      intro _ p h
      classical
      exact ⟨_,(Nat.find_spec h).1,(Nat.find_spec h).2,fun j l v => Nat.find_min h l ⟨l.trans (Nat.find_spec h).1,v⟩⟩)
    (X.difference Y D f g B lt)
  refine ⟨i,hy,?_,fun hx => (X.compare_block Y hx hy (d hx).1 a b).mp
    (X.before_block Y hx hy (d hx).1 (d hx).2)⟩
  intro j hj
  obtain ⟨u,v,e,h⟩ := pre j hj
  have eq := X.match_block Y v u e h
  exact ⟨v,le_antisymm (le_of_not_gt (mt (Y.compare_block X u v e.symm b a).mpr eq.symm.not_lt))
    (le_of_not_gt (mt (X.compare_block Y v u e a b).mpr eq.not_lt))⟩
end Frame
end
end R5WRebase
