import R5WLetterOrderLayout
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5WLetterOrder.Divide
open R5WCode R5WInternal R5WPool R5WRebase OneY.PairPTO.ACA
open R5WHistory R5WBranches BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5WBodies Encodable Denumerable
open R5WLetterRows (dbl)
open R5WMixedRows (C lead lead_mono)
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {m x y B i j k : Nat} (D : Decoder m)
namespace Slice
variable (X : Slice x B) (Y : Slice y B)

abbrev text := R5WSiblings.pad (R4Validity.enc (X.dyed B)).columns
abbrev ink (k : Nat) := normC (X.tone B) (ofNat C (get StdM (cols StdM x) k))

theorem text_eq (k : Nat) : ofLex X.text k = if k < X.len then (↑(X.ink k) : WithBot C) else ⊥ := by
  have e : X.dyed B = .node (X.tree.cols.map (Tree.mapCol (freeze (X.tone B)))) := by
    unfold Layer.dyed;cases X.tree;simp only [Tree.map,Tree.cols,treeMapCols_eq_map]
  rw [text,e,R4Validity.columns]
  change (((X.tree.cols.map (Tree.mapCol (freeze (X.tone B)))).map R4Validity.col)[k]?) = _
  simp only [List.getElem?_map]
  split
  · rename_i l
    rw [List.getElem?_eq_getElem l,ink,X.word',cellAt l,ofNat_encode,norm_col];rfl
  rename_i l;rw [List.getElem?_eq_none (not_lt.mp l)];rfl

theorem pre (l : k < X.d) : X.ink k = R4Validity.col (R5WColors.pair B) := by
  have e : dbl StdM X.m = encode (R4Validity.col (R5WColors.pair X.m)) := by
    simp only [R4Validity.col,R5WColors.pair,List.map_cons,R4Validity.cell,R4Validity.enc_empty];rfl
  rw [ink,X.beginAt.2.1 _ l,X.original,e,ofNat_encode,norm_col]
  simp only [R5WColors.pair,Tree.mapCol,Layer.tone,freeze_spec,lt_self_iff_false,↓reduceIte,
    Nat.sub_self,Nat.add_zero,Tree.empty,Tree.map,Tree.mapCols]

theorem difference (eq : X.d = Y.d) (l : LT StdM D (shade StdM x B) (shade StdM y B)) :
    Diff X.row Y.row := by
  rw [X.shade_eq,Y.shade_eq] at l
  have lt := (D.compare.std _ _).mp l
  rw [precedes,code,code,ofNat_encode,ofNat_encode,R4Validity.lt_iff,← R5WSiblings.pad_lt_iff] at lt
  obtain ⟨k,p,h⟩ := lt
  change ofLex X.text k < ofLex Y.text k at h
  rw [X.text_eq,Y.text_eq] at h
  have lo : X.d ≤ k := by
    by_contra! a
    have b := a.trans_eq eq
    rw [if_pos (a.trans_le X.low),if_pos (b.trans_le Y.low),X.pre a,Y.pre b] at h
    exact h.false
  have ky : k < Y.len := by by_contra no;rw [if_neg no] at h;exact not_lt_bot h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
  have pre (j) (t : j < i) : X.d+j < X.len ∧ X.paint j = Y.paint j := by
    have e := p (X.d+j) (Nat.add_lt_add_left t _)
    change ofLex X.text (X.d+j) = ofLex Y.text (X.d+j) at e
    rw [X.text_eq,Y.text_eq,if_pos ((Nat.add_lt_add_left t _).trans ky)] at e
    split at e
    · rename_i g
      refine ⟨g,?_⟩
      change X.ink (X.d+j) = Y.ink (Y.d+j)
      rw [← eq];exact WithBot.coe_eq_coe.mp e
    exact (WithBot.bot_ne_coe e).elim
  refine ⟨i,show i < Y.len-Y.d by omega,fun j t => (pre j t).2,?_⟩
  rw [if_pos ky] at h
  split at h
  · rename_i g
    refine .inr ⟨show i < X.len-X.d by omega,?_⟩
    change X.ink (X.d+i) < Y.ink (Y.d+i)
    rw [← eq];exact WithBot.coe_lt_coe.mp h
  rename_i g
  have a := X.low
  left;change i = X.len-X.d
  by_contra bad
  have := (pre (X.len-X.d) (by omega)).1;omega

set_option maxHeartbeats 800000
theorem loc_eq (hi : i < X.n) : atSite StdM (addressAt StdM x i) =
    site StdM (code X.tree) X.line.length (X.atI i) := by
  have l := X.beginAt.2.2.2 _ ((X.lim hi).trans_eq X.width'.symm)
  rw [X.word',X.original,← show X.line.length = StdM.S X.m from X.base'] at l
  rw [atSite,addressAt,root,place,pack,StdM.left_pair];exact l

theorem idx (hi : i < X.n) : index StdM (addressAt StdM x i) = X.atI i := by
  change StdM.right (atSite StdM (addressAt StdM x i)) = _
  rw [X.loc_eq hi,site,StdM.right_pair]

def child (hi : i < X.n) : Child (addressAt StdM x i) B := by
  have w : word StdM (place StdM (addressAt StdM x i)) = code X.tree := by
    change layer StdM (atSite StdM (addressAt StdM x i)) = _
    rw [X.loc_eq hi,layer,site,StdM.left_pair,StdM.left_pair]
  have b : base StdM (place StdM (addressAt StdM x i)) = X.line.length := by
    change bottom StdM (atSite StdM (addressAt StdM x i)) = _
    rw [X.loc_eq hi,bottom,site,StdM.left_pair,StdM.right_pair]
  refine ⟨⟨_,X.E,X.tree,X.e.heightPath,X.line,X.std,X.ctx',w,b,?_⟩,rfl,?_⟩
  · change index StdM (addressAt StdM x i) < X.len
    rw [X.idx hi];exact X.lim hi
  rw [Direct,b,w,X.idx hi,cellAt (X.lim hi),parent_std (X.ctx'.current (List.getElem?_eq_getElem (X.lim hi)))]
  simp only [par,tab,addressAt,root,pack,StdM.right_pair,StdM.left_pair]
  exact ⟨X.base'.trans (congrArg Nat.succ X.original.symm),(X.seen hi).2.trans (congrArg some X.original.symm),X.bound⟩

abbrev block (_X : Slice x B) (i : Nat) := Child.line (addressAt StdM x i) B

theorem read (k : Nat) (hi : i < X.n) : ofLex (X.block i) k =
    if X.start i+k < X.start (i+1) then (↑(X.paint (X.start i+k)) : WithBot C) else ⊥ := by
  have e : X.d + (X.start i+k) = X.atI i+k := by rw [← Nat.add_assoc,X.begin_eq hi]
  have h : present StdM (atSite StdM (addressAt StdM x i)) k ↔ X.start i+k < X.start (i+1) := by
    rw [X.loc_eq hi,present_iff X.src X.ctx' (X.lim hi),X.inside hi]
    have := X.end_eq hi;omega
  rw [block,Child.line,ofLex_toLex,h]
  split
  · rw [R5WLetterOrder.paint,X.loc_eq hi,paint,e,X.word']
    simp only [tab,par,addressAt,root,pack,StdM.left_pair,StdM.right_pair,X.original,
      R5WBlocks.colAt,raw,layer,site,add_std]
    generalize get StdM _ _ = c
    obtain ⟨a,rfl⟩ : ∃ a : C, encode a = c := ⟨_,encode_ofNat _⟩
    rw [norm_std,ofNat_encode,ofNat_encode];rfl
  rfl

set_option maxHeartbeats 3000000

theorem compare (eq : X.d = Y.d) (hx : i < X.n) (hy : i < Y.n) (e : X.start i = Y.start i) :
    Less StdM D x y B i ↔ X.block i < Y.block i := by
  have t : index StdM (addressAt StdM x i) = index StdM (addressAt StdM y i) := by
    rw [X.idx hx,Y.idx hy,← X.begin_eq hx,← Y.begin_eq hy,eq,e]
  rw [less_iff StdM D B hx hy,← Child.whole D (X.child hx) (Y.child hy) t,Child.whole_line D (Y.child hy)]

theorem same_block (hx : i < X.n) (hy : i < Y.n) (e : X.start i = Y.start i)
    (h : Match X.row Y.row i) : X.block i = Y.block i := by
  apply ofLex.injective
  funext k
  have w : X.start (i+1) = Y.start (i+1) := h.1
  rw [X.read k hx,Y.read k hy,w,e]
  split
  · rename_i l
    exact congrArg (fun c : C => (↑c : WithBot C)) (h.2 _ (Nat.le_add_right _ _) l)
  rfl

theorem before (hx : i < X.n) (hy : i < Y.n) (e : X.start i = Y.start i)
    (h : R5WBodies.Before X.row Y.row i) : X.block i < Y.block i := by
  obtain ⟨k,l,t,pre,d⟩ := h
  change Y.start i ≤ k at l
  change k < Y.start (i+1) at t
  change k = X.start (i+1) ∨ k < X.start (i+1) ∧ X.paint k < Y.paint k at d
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨j,fun k a => ?_,?_⟩
  · change ofLex (X.block i) k = ofLex (Y.block i) k
    change k < j at a
    rw [X.read k hx,Y.read k hy,e,if_pos (by omega),if_pos (by omega)]
    exact congrArg (fun c : C => (↑c : WithBot C)) (pre _ (Nat.le_add_right _ _) (Nat.add_lt_add_left a _))
  change ofLex (X.block i) j < ofLex (Y.block i) j
  rw [X.read j hx,Y.read j hy,e,if_pos t]
  rcases d with w|⟨a,b⟩
  · rw [if_neg w.not_lt];exact WithBot.bot_lt_coe _
  rw [if_pos a];exact WithBot.coe_lt_coe.mpr b
end Slice

theorem split_std (X : Layer x) (Y : Layer y) (B : Nat) : Split StdM D x y B := by
  intro a b e h g l
  let L : Slice x B := ⟨X,a,h⟩
  let U : Slice y B := ⟨Y,b,g⟩
  obtain ⟨i,hi,pre,d⟩ := divideBy (fun a b : C => a < b) Nat.zero_le
    (by intro i;cases i with | zero => exact .inl rfl | succ n => exact .inr ⟨n,rfl⟩)
    (fun _ _ => Nat.lt_succ_iff) (fun a b h => Nat.sub_le_sub_right (lead_mono a b h) _)
    L.layout U.layout (by
      intro _ p v
      classical
      exact ⟨_,(Nat.find_spec v).1,(Nat.find_spec v).2,fun j t f => Nat.find_min v t ⟨t.trans (Nat.find_spec v).1,f⟩⟩)
    (L.difference D U e l)
  refine ⟨i,hi,?_,fun t => (L.compare D U e t hi (d t).1).mpr (L.before U t hi (d t).1 (d t).2)⟩
  intro j hj
  obtain ⟨r,s,w,t⟩ := pre j hj
  have z := L.same_block U s r w t
  exact ⟨s,mt (L.compare D U e s r w).mp z.not_lt,mt (U.compare D L e.symm r s w.symm).mp z.symm.not_lt⟩

def extra : Extra m where
  check R := Check R D
  pr := check_pr D
  std := by
    intro _ _ B _ x _ p y _ q
    obtain ⟨X⟩ := layer_exists p
    obtain ⟨Y⟩ := layer_exists q
    exact ⟨X.prints B,split_std D X Y B⟩
end
end R5WLetterOrder.Divide
