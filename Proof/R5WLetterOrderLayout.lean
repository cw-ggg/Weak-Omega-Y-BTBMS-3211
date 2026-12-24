import R5WLetterOrderDivide
/-! 标准附高的根区间。扫描跳过的前缀必须恰好是双裸列。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5WLetterOrder.Divide
open R5WCode R5WInternal R5WPool R5WRebase OneY.PairPTO.ACA
open R5WHistory R5WBranches BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5WBodies Encodable Denumerable
open R5WLetterRows (dbl)
open R5WMixedRows (C lead)
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {m x y B i j k : Nat} (D : Decoder m)

structure Layer (x : Nat) extends Frame where
  orig : z = src StdM x
  lt : slot StdM x < F.cols[col StdM z].length

namespace Layer
variable (X : Layer x)
abbrev e : EntryAddr := ⟨X.a,slot StdM x⟩
abbrev cell := X.F.cols[X.r]'X.here
abbrev tree := (X.cell[slot StdM x]'X.lt).2
abbrev line := X.p ++ (R4Validity.enc X.F).columns.take (X.r+1)
abbrev node (k : Nat) : ColAddr := ⟨X.e.heightPath,k⟩
abbrev tone (B : Nat) := spec (StdM.right x) B X.m
abbrev dyed (B : Nat) := X.tree.map (freeze (X.tone B))

theorem ctx' : Context X.E X.e.heightPath X.line X.tree :=
  X.ctx.child (List.getElem?_eq_getElem X.here) (List.getElem?_eq_getElem X.lt)

theorem base' : X.line.length = X.m + 1 := by
  simp only [line,List.length_append,List.length_take,R4Validity.columns,List.length_map,
    min_eq_left (Nat.succ_le_of_lt X.here),Frame.m];omega

theorem original : phys StdM (src StdM x) = X.m := by rw [← X.orig,X.physical]

theorem word' : cols StdM x = code X.tree := by
  change StdM.right (get StdM (R5WFreeze.row StdM (src StdM x)) (slot StdM x)) = _
  rw [← X.orig,R5WFreeze.row,X.y,cellAt X.here,first_height _ _ (by rw [R4Validity.entries,List.length_map];exact X.lt)]
  simp only [R4Validity.entries,List.getElem_map,R4Validity.cell]

theorem shade_eq (B : Nat) : shade StdM x B = code (X.dyed B) := by
  rw [shade,palette,X.original,← X.orig,R5WFreeze.row,X.y,cellAt X.here,norm_std,
    first_height _ _ (by rw [entries_norm,List.length_map,R4Validity.entries,List.length_map];exact X.lt)]
  simp only [entries_norm,List.getElem_map,R4Validity.entries,R4Validity.cell,norm_enc];rfl

include X in
theorem prints (B : Nat) : Prints StdM (StdM.right x) B (phys StdM (src StdM x))
    (R5WKeys.expr StdM (cols StdM x)) (R5WKeys.expr StdM (shade StdM x B)) := by
  rw [X.word',X.shade_eq,X.original,dyed,code,code,← norm_enc]
  exact R5WTapes.height_std ..

theorem inner (l : k < X.tree.cols.length) :
    ∃ p, (parents X.E (X.node k))[0]? = some p ∧ X.m ≤ p := by
  have h := X.ctx'.current (List.getElem?_eq_getElem l)
  obtain ⟨q,H,ys,e,le⟩ := condI_col_D7 (e := X.e) X.src.2.1 h
  refine ⟨q,by rw [parents,node,h,e];rfl,?_⟩
  rw [show X.e.col.num 0 = X.m from X.ctx.number _] at le;exact le

theorem colour (d : Nat) {p : Nat} (h : (parents X.E (X.node k))[0]? = some p) :
    lead (normC d (ofNat C (get StdM (cols StdM x) k))) = freeze d p+1 := by
  have l : k < X.tree.cols.length := by
    have u := (Tree.mem_colAddrs_iff ..).mp (mem_colAddrs_of_parents h)
    simpa [Tree.colAt,node,X.ctx'.atF] using u
  rw [parents,node,X.ctx'.current (List.getElem?_eq_getElem l),Option.getD_some] at h
  rw [lead,X.word',cellAt l,ofNat_encode,entries_norm,R4Validity.entries]
  generalize X.tree.cols[k] = c at h ⊢
  cases c with
  | nil => contradiction
  | cons v vs =>
    have a : v.1 = p := Option.some.inj h
    simp only [List.map_cons,List.head?_cons,Option.map_some,Option.getD_some,R4Validity.cell,a,Nat.add_sub_cancel]
end Layer

theorem layer_exists {u : Nat} (h : Valid StdM m u x) : Nonempty (Layer x) := by
  obtain ⟨A,e⟩ := realized_std h.1
  have l := h.2
  rw [← e,R5WFreeze.row,A.y,cellAt A.here,len_col,R4Validity.entries,List.length_map] at l
  exact ⟨A,e,l⟩

structure Slice (x B : Nat) extends Layer x where
  beginAt : Begin StdM x
  bound : Cap StdM (src StdM x) (StdM.right x) B

namespace Slice
variable (X : Slice x B)
abbrev n (_X : Slice x B) := size StdM x
abbrev d (_X : Slice x B) := off StdM x
abbrev atI (_X : Slice x B) (i : Nat) := numAt StdM x i
abbrev len (X : Slice x B) := X.tree.cols.length
abbrev last (i : Nat) := stop X.E (X.node (X.atI i))

theorem width : R5WLetterRows.width StdM (StdM.left x) = X.len := by
  change R5WInternal.len StdM (cols StdM x) = _;rw [X.word',length]

theorem width' : R5WInternal.len StdM (cols StdM x) = X.len := X.width

theorem low : X.d ≤ X.len := X.beginAt.1.trans_eq X.width'

theorem sees (l : k < X.len) : R5WLetterRows.scan.sees StdM (StdM.left x) k ↔
    X.d ≤ k ∧ (parents X.E (X.node k))[0]? = some X.m := by
  have eq : R5WLetterRows.scan.sees StdM (StdM.left x) k ↔ off StdM x ≤ k ∧
      Parent StdM (get StdM (cols StdM x) k) StdM.zero (phys StdM (src StdM x)) := by
    simp only [R5WBlocks.Scan.sees,R5WLetterRows.scan,StdM.left_pair,StdM.right_pair,not_lt]
  rw [eq,X.word',X.original,cellAt l,parent_std (X.ctx'.current (List.getElem?_eq_getElem l))];rfl

theorem lim (hi : i < X.n) : X.atI i < X.len :=
  (R5WLetterRows.scan.pos_spec StdM R5WLetterRows.width hi).1.trans_eq X.width

theorem seen (hi : i < X.n) : X.d ≤ X.atI i ∧ (parents X.E (X.node (X.atI i)))[0]? = some X.m :=
  (X.sees (X.lim hi)).mp (R5WLetterRows.scan.pos_spec StdM R5WLetterRows.width hi).2.1

theorem enum (l : k < X.len) (h : X.d ≤ k) (p : (parents X.E (X.node k))[0]? = some X.m) :
    ∃ j < X.n, X.atI j = k := by
  have a := (X.sees l).mpr ⟨h,p⟩
  have b := l.trans_eq X.width.symm
  exact ⟨_,R5WLetterRows.scan.strict StdM a b,R5WLetterRows.scan.invert StdM R5WLetterRows.width b a⟩

theorem strict (l : i < j) (hj : j < X.n) : X.atI i < X.atI j := R5WLetterRows.strict StdM l hj

theorem outside (h : X.n ≤ i) : X.atI i = X.len := by
  unfold n size R5WLetterRows.count at h
  rw [atI,numAt,R5WLetterRows.pos,R5WBlocks.Scan.pos,dif_neg h.not_gt,X.width]

theorem initial : X.atI 0 = X.d := by
  rcases X.low.eq_or_lt with eq|l
  · by_cases p : 0 < X.n
    · exact (eq.not_lt ((X.seen p).1.trans_lt (X.lim p))).elim
    rw [X.outside (not_lt.mp p),eq]
  have h := X.beginAt.2.2.1 (l.trans_eq X.width'.symm)
  rw [X.original,X.word',cellAt l,parent_std (X.ctx'.current (List.getElem?_eq_getElem l))] at h
  obtain ⟨j,hj,p⟩ := X.enum l le_rfl h
  rcases (Nat.zero_le j).eq_or_lt with e|e
  · rw [e,p]
  exact ((X.seen (e.trans hj)).1.not_gt ((X.strict e hj).trans_eq p)).elim

theorem next (h : i < X.n) : X.atI i < X.atI (i+1) ∧ X.atI (i+1) ≤ X.len := by
  rcases lt_or_ge (i+1) X.n with t|t
  · exact ⟨X.strict (Nat.lt_succ_self _) t,(X.lim t).le⟩
  rw [X.outside t];exact ⟨X.lim h,le_rfl⟩

theorem inner (h : i < X.n) (a : X.atI i < k) (b : k < X.atI (i+1)) :
    ∃ p, (parents X.E (X.node k))[0]? = some p ∧ X.line.length + X.atI i ≤ p := by
  have l := b.trans_le (X.next h).2
  obtain ⟨p,e,lo⟩ := X.toLayer.inner l
  have lt : X.m < p := by
    refine lo.lt_of_ne ?_
    rintro rfl
    obtain ⟨u,t,eq⟩ := X.enum l ((X.seen h).1.trans a.le) e
    rcases lt_trichotomy i u with f|rfl|f
    · rcases (show i+1 ≤ u from f).eq_or_lt with g|g
      · rw [g,eq] at b;exact b.false
      exact b.not_ge ((X.strict g t).le.trans_eq eq)
    · exact a.ne eq
    exact a.not_ge (eq.symm.trans_le (X.strict f h).le)
  refine ⟨p,e,?_⟩
  let r := p-X.line.length
  have eq : X.line.length+r = p := Nat.add_sub_of_le (by rw [X.base'];exact lt)
  have rk : r < k := by
    have t := parent_lt_num X.src.1 e
    rw [Layer.node,X.ctx'.number,← eq] at t;omega
  by_contra! bad
  have ra : r < X.atI i := by omega
  have onS : (X.node k).OnStack (X.node r) := .inr ⟨rfl,rk⟩
  have edge : up X.E (X.node k) = some (X.node r) := by
    unfold R5KRank.up
    rw [e,Option.bind_some]
    exact (ColAddr.resolve_spec ..).mpr ⟨onS,by rw [Layer.node,X.ctx'.number];exact eq⟩
  have g : X.node k ∈ blockCols X.E (X.node r) := block_mem.mpr ⟨mem X.ctx' l,.single edge⟩
  obtain ⟨q,f,big⟩ := (window X.src X.ctx' (rk.trans l) l rk.le).mpr ((row_iff X.src).mp g).2
    _ (Nat.lt_succ_of_lt a) ra
  have same := Option.some.inj (f.symm.trans (X.seen h).2)
  omega

theorem inside (h : i < X.n) : X.atI i+k < X.last i ↔ X.atI i+k < X.atI (i+1) := by
  constructor
  · intro l
    have g : X.node (X.atI i+k) ∈ blockCols X.E (X.node (X.atI i)) :=
      (row_iff X.src).mpr ⟨Nat.le_add_right _ _,l⟩
    have t : X.atI i+k < X.len := by
      have a := (Tree.mem_colAddrs_iff ..).mp (block_mem.mp g).1
      simpa [Tree.colAt,Layer.node,X.ctx'.atF,len] using a
    rcases lt_or_ge (i+1) X.n with u|u
    · by_contra! no
      obtain ⟨p,e,lo⟩ := (window X.src X.ctx' (X.lim h) t (Nat.le_add_right _ _)).mpr l _
        (Nat.lt_succ_of_le no) (X.next h).1
      have := Option.some.inj (e.symm.trans (X.seen u).2)
      rw [X.base'] at lo;omega
    rw [X.outside u];exact t
  intro l
  exact (window X.src X.ctx' (X.lim h) (l.trans_le (X.next h).2) (Nat.le_add_right _ _)).mp
    fun _ b a => X.inner h a (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ b) l)

abbrev start (i : Nat) := X.atI i - X.d
abbrev paint (k : Nat) := normC (X.tone B) (ofNat C (get StdM (cols StdM x) (X.d+k)))
def row : R5WBodies.Row Nat C := ⟨X.n,X.len-X.d,X.start,fun i => X.start (i+1),X.paint⟩

theorem begin_eq (h : i < X.n) : X.d + X.start i = X.atI i := Nat.add_sub_of_le (X.seen h).1

theorem end_eq (h : i < X.n) : X.d + X.start (i+1) = X.atI (i+1) :=
  Nat.add_sub_of_le ((X.seen h).1.trans (X.next h).1.le)

theorem layout : Layout 0 Nat.succ (fun c => lead c - (B+1)) X.row := by
  refine ⟨?_,fun _ => rfl,?_,?_,?_,?_⟩
  · change X.start 0 = 0;rw [start,X.initial,Nat.sub_self]
  · change X.start X.n = _;rw [start,X.outside le_rfl];rfl
  · intro i h
    change X.start i < X.start (i+1) ∧ X.start (i+1) ≤ X.len - X.d
    have := X.begin_eq h
    have := X.end_eq h
    have := X.next h
    omega
  · intro i h
    change lead (X.paint (X.start i)) - (B+1) = 0
    rw [paint,X.begin_eq h,X.colour _ (X.seen h).2,Layer.tone,freeze_spec];simp
  intro i h k l u
  change X.start i < k at l
  change k < X.start (i+1) at u
  have := X.begin_eq h
  have := X.end_eq h
  obtain ⟨p,e,b⟩ := X.inner (k := X.d+k) h (by omega) (by omega)
  rw [X.base'] at b
  change 0 < lead (X.paint k) - (B+1)
  rw [paint,X.colour _ e,Layer.tone,freeze_spec,if_neg (by omega)];omega
end Slice
end
end R5WLetterOrder.Divide
