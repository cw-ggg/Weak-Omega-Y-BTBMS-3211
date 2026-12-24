import R5WMixedRowsLayout
import R5WMixed

/-! Shifted parent and child scripts at a common origin. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WMixedRows
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5WBodies R5WMixed R5WBranches
open R5WHistory R5WPool R5WCode R5WInternal Denumerable TBMSY.BTBMS.NER.Raw
open R5WSiblings (pad pad_lt_iff)
open scoped R5WBlocks.Standard R5WCode
noncomputable section
namespace Mother
variable (X Y : Mother) {i j k : Nat} {m : Nat} (D : Decoder m)

theorem location : loc StdM X.z = site StdM (code X.F) X.p.length X.r := by
  rw [← X.y,← X.b]
  simp only [site,R5WBranches.word,base,r,col,layer,bottom,StdM.pair_unpair]

def textAt (b : Nat) := R5WPool.script b (code X.F) X.p.length X.r

theorem text_read (b d k : Nat) (h : X.m+d = b) : ofLex (X.textAt b) (k+1) =
    if k < X.size then (↑(X.paint d k) : WithBot C) else ⊥ := by
  have u : X.r+1+k < stop X.E ⟨X.π,X.r⟩ ↔ k < X.size := by
    change _ < X.last ↔ k < X.last - (X.r+1);omega
  change X.p.length + X.r + d = b at h
  simp only [textAt,R5WPool.script,ofLex_toLex,Nat.succ_ne_zero,if_false,
    present_iff X.src X.ctx X.here,u,paint,show b-(X.p.length+X.r) = d by omega,
    show X.r+(k+1) = X.r+1+k by omega]

theorem difference (lt : CleanLT StdM D (loc StdM X.z) (loc StdM Y.z)) :
    Diff (X.row Y.m) (Y.row X.m) := by
  rw [X.location,Y.location,clean_std D _ _ _ _ _ _ (X.m+Y.m) X.cl.1 Y.cl.1 le_rfl] at lt
  obtain ⟨k,g,h⟩ := lt
  cases k with
  | zero => simp [R5WPool.script] at h
  | succ k =>
    change ofLex (X.textAt _) _ < ofLex (Y.textAt _) _ at h
    rw [X.text_read _ _ _ rfl,Y.text_read _ _ _ (Nat.add_comm ..)] at h
    have ky : k < Y.size := by by_contra no; simp [no] at h
    rw [if_pos ky] at h
    have pre (j) (l : j < k) : j < X.size ∧ X.paint Y.m j = Y.paint X.m j := by
      have e : ofLex (X.textAt (X.m+Y.m)) (j+1) = ofLex (Y.textAt (X.m+Y.m)) (j+1) :=
        g (j+1) (Nat.succ_lt_succ l)
      rw [X.text_read _ _ _ rfl,Y.text_read _ _ _ (Nat.add_comm ..),if_pos (l.trans ky)] at e
      split at e
      · rename_i a;exact ⟨a,WithBot.coe_eq_coe.mp e⟩
      contradiction
    refine ⟨k,ky,fun j l => (pre j l).2,?_⟩
    split at h
    · rename_i l;exact .inr ⟨l,WithBot.coe_lt_coe.mp h⟩
    rename_i l
    exact .inl (le_antisymm (le_of_not_gt fun a => (lt_irrefl _ (pre _ a).1)) (not_lt.mp l))

def block (i d : Nat) := pad (R4Validity.enc (shift 0 d (slice X.E (X.t i)))).columns

theorem block_read (d k : Nat) (hi : i < X.n) : ofLex (X.block i d) k =
    if X.start i+k < X.start (i+1) then (↑(X.paint d (X.start i+k)) : WithBot C) else ⊥ := by
  have a := X.start_eq hi
  have b := X.stop_eq hi
  have eq : X.r+1+(X.start i+k) = X.atI i+k := by omega
  unfold block
  rw [← R4Validity.raise_enc,← R5WSiblings.lift_enc 0 d _ (fun _ _ _ => Nat.zero_le _),
    raised_columns,R4Validity.columns]
  change @Eq (WithBot C) (((slice X.E (X.t i)).cols.map R4Validity.col).map (raiseColumn 0 d))[k]? _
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
    rw [if_pos (show X.start i+k < X.start (i+1) by omega),cellAt l,ofNat_encode,w];rfl

theorem compare_block (hx : i < X.n) (hy : i < Y.n) (e : X.start i = Y.start i) :
    X.block i Y.m < Y.block i X.m ↔ full X.E (X.t i) < full Y.E (Y.t i) := by
  have ca := closed_out X.ctx X.cl
  have cb := closed_out Y.ctx Y.cl
  have ax : X.a.num 0 + Y.m = Y.a.num 0 + X.m := by rw [a,a,X.ctx.number,Y.ctx.number];exact Nat.add_comm ..
  have tx : (X.t i).num 0 + Y.m = (Y.t i).num 0 + X.m := by
    rw [t,t,u,u,X.ctx.number,Y.ctx.number]
    have := X.start_eq hx
    have := Y.start_eq hy
    unfold m;omega
  rw [block,block,pad_lt_iff,← align X.src ca (X.edge hx),← align Y.src cb (Y.edge hy)]
  change (full X.E (X.t i)).map (restore (X.a.num 0+Y.m) _) <
    (full Y.E (Y.t i)).map (restore (Y.a.num 0+X.m) _) ↔ _
  rw [ax,tx,restore_lt (Nat.add_lt_add_right (up_lt (Y.edge hy)) _)]

theorem match_block (hx : i < X.n) (hy : i < Y.n) (e : X.start i = Y.start i)
    (h : Match (X.row Y.m) (Y.row X.m) i) : X.block i Y.m = Y.block i X.m := by
  apply ofLex.injective
  funext k
  have w : X.start (i+1) = Y.start (i+1) := h.1
  rw [X.block_read _ k hx,Y.block_read _ k hy,w,e]
  split
  · rename_i l
    exact congrArg (fun c : C => (↑c : WithBot C)) (h.2 _ (Nat.le_add_right _ _) l)
  rfl

theorem before_block (hx : i < X.n) (hy : i < Y.n) (e : X.start i = Y.start i)
    (h : R5WBodies.Before (X.row Y.m) (Y.row X.m) i) : X.block i Y.m < Y.block i X.m := by
  obtain ⟨k,l,t,pre,d⟩ := h
  change Y.start i ≤ k at l
  change k < Y.start (i+1) at t
  change k = X.start (i+1) ∨ k < X.start (i+1) ∧ X.paint Y.m k < Y.paint X.m k at d
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨j,fun k a => ?_,?_⟩
  · change ofLex (X.block i Y.m) k = ofLex (Y.block i X.m) k
    change k < j at a
    rw [X.block_read _ k hx,Y.block_read _ k hy,e,if_pos (by omega),if_pos (by omega)]
    exact congrArg (fun c : C => (↑c : WithBot C)) (pre _ (Nat.le_add_right _ _) (Nat.add_lt_add_left a _))
  change ofLex (X.block i Y.m) j < ofLex (Y.block i X.m) j
  rw [X.block_read _ j hx,Y.block_read _ j hy,e,if_pos t]
  rcases d with w|⟨a,b⟩
  · rw [if_neg w.not_lt];exact WithBot.bot_lt_coe _
  rw [if_pos a];exact WithBot.coe_lt_coe.mpr b

theorem split_full (lt : CleanLT StdM D (loc StdM X.z) (loc StdM Y.z)) :
    ∃ i < Y.n, (∀ j < i, j < X.n ∧ full X.E (X.t j) = full Y.E (Y.t j)) ∧
      (i < X.n → full X.E (X.t i) < full Y.E (Y.t i)) := by
  obtain ⟨i,hy,pre,d⟩ := divideBy (fun a b : C => a < b) Nat.zero_le (by intro i;cases i with | zero => exact .inl rfl | succ n => exact .inr ⟨n,rfl⟩)
    (fun _ _ => Nat.lt_succ_iff) (fun a b h => Nat.sub_le_sub_right (lead_mono a b h) _)
    (X.layout Y.m _ rfl) (Y.layout X.m _ (Nat.add_comm ..)) (by
      intro _ p h
      classical
      exact ⟨_,(Nat.find_spec h).1,(Nat.find_spec h).2,fun j l v => Nat.find_min h l ⟨l.trans (Nat.find_spec h).1,v⟩⟩)
    (X.difference Y D lt)
  refine ⟨i,hy,?_,fun hx => (X.compare_block Y hx hy (d hx).1).mp
    (X.before_block Y hx hy (d hx).1 (d hx).2)⟩
  intro j hj
  obtain ⟨u,v,e,g⟩ := pre j hj
  have eq := X.match_block Y v u e g
  exact ⟨v,le_antisymm (le_of_not_gt (mt (Y.compare_block X u v e.symm).mpr eq.symm.not_lt))
    (le_of_not_gt (mt (X.compare_block Y v u e).mpr eq.not_lt))⟩
end Mother
end
end R5WMixedRows
