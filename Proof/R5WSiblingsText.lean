import R5WBlocksBook
import R5WBodiesSibling

/-! The standard root scan reads exactly an actual first-parent slice. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WSiblings
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5WBodies R4Validity
open R5WBlocks (active roots sees_iff Inside start_in tag)
open R5WInternal R5WCode TBMS.Native TBMSY.BTBMS.NER Encodable
open scoped R5WBlocks.Standard R5WCode
noncomputable section
variable {E : Forest} {i j : Nat}

abbrev code (E : Forest) := encode (enc E)
abbrev record (E : Forest) (i : Nat) := StdM.pair (code E) i

theorem length (E : Forest) : len StdM (code E) = E.cols.length := by
  rw [code,len_expr,columns,List.length_map]

theorem get_outer (E : Forest) (i : Nat) : E.colAt (outer i) = E.cols[i]? := by
  cases E; rfl

theorem root_iff (h : i < E.cols.length) :
    roots.sees StdM (code E) i ↔ E.colAt (outer i) = some [] := by
  have l : i < (enc E).columns.length := by rw [columns,List.length_map];exact h
  rw [sees_iff,code,get_expr _ _ l,len_col,get_outer,List.getElem?_eq_getElem h]
  simp only [columns,List.getElem_map,entries,List.length_map,Option.some.injEq]
  exact List.length_eq_zero_iff

theorem active_iff (src : InL E) (ei : E.colAt (outer i) = some []) (k : Nat) :
    active StdM (record E i) k ↔ i + k < stop E (outer i) := by
  have li : i < E.cols.length := (List.getElem?_eq_some_iff.mp ((get_outer E i).symm.trans ei)).1
  have hit := (root_iff li).mpr ei
  have ma := (Tree.mem_colAddrs_iff ..).mpr (show (E.colAt (outer i)).isSome by rw [ei];rfl)
  have lo : i < stop E (outer i) := row_stop src ma
  rw [active,record,StdM.left_pair,StdM.right_pair,add_std]
  change Inside StdM (code E) (roots.count StdM (code E) i) (i+k) ↔ _
  constructor
  · intro h
    by_contra! bad
    have l := h.1
    rw [length] at l
    have ls := bad.trans_lt l
    have mem := (Tree.mem_colAddrs_iff E (outer (stop E (outer i)))).mpr (by
      rw [get_outer,List.getElem?_eq_getElem ls];rfl)
    have inc := roots.strict StdM ((root_iff ls).mpr (endEmpty src ei mem))
      (show stop E (outer i) < StdM.S (i+k) from Nat.lt_succ_of_le bad)
    have be := roots.mono StdM (code E) (show StdM.S i ≤ stop E (outer i) from lo)
    rw [roots.step StdM,if_pos hit] at be
    exact ((be.trans_lt inc).ne h.2.symm)
  induction k with
  | zero => exact fun _ => start_in StdM (by rw [length];exact li) hit rfl
  | succ k ih =>
    intro l
    have mem : outer (i+k+1) ∈ blockCols E (outer i) :=
      (row_iff src).mpr ⟨show i ≤ i+k+1 by omega,l⟩
    obtain ⟨mc,u⟩ := block_mem.mp mem
    have lc : i+k+1 < E.cols.length := by
      have v := (Tree.mem_colAddrs_iff ..).mp mc
      rw [get_outer] at v
      obtain ⟨_,hv⟩ := Option.isSome_iff_exists.mp v
      exact (List.getElem?_eq_some_iff.mp hv).1
    have no : ¬ roots.sees StdM (code E) (i+k+1) := by
      intro h
      have e := (root_iff lc).mp h
      rcases Relation.ReflTransGen.cases_head u with eq|⟨_,edge,_⟩
      · have a := congrArg ColAddr.col eq; simp [outer] at a;omega
      simp [R5KRank.up,Scan.parents,e] at edge
    refine ⟨by rw [length];exact lc,?_⟩
    rw [← Nat.add_assoc,tag,roots.step StdM,if_neg no]
    exact (ih (by omega)).2

/-- Every reference, including those in attached heights, lies at or above the empty root. -/
theorem slice_support (src : InL E) (ei : E.colAt (outer i) = some [])
    (e : EntryAddr) (x : Cell) (h : (slice E (outer i)).entryAt e = some x) : i ≤ x.1 := by
  have bound (c : ColAddr) (n : Nat) (mem : c ∈ blockCols E (outer i))
      (atC : E.entryAt ⟨c,n⟩ = some x) : i ≤ x.1 := by
    have p : (Scan.parents E c)[n]? = some x.1 := by rw [parents_getElem?,atC]; rfl
    have a := closed_support src mem p (by rw [Scan.resp_eq_parents];simp [Scan.parents,ei])
      (by intro eq;subst c;simp [Scan.parents,ei] at p)
    simpa [outer,ColAddr.num] using a
  obtain ⟨⟨π,j⟩,n⟩ := e
  have node : slice E (outer i) = .node (slice E (outer i)).cols := by cases slice E (outer i);rfl
  rw [node] at h
  cases π with
  | nil =>
    rw [entryAt_nil_D3] at h
    obtain ⟨t,ht,slot⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨mem,atC⟩ := (slice_row src _ _).mp ht
    exact bound _ n mem (by rw [Tree.entryAt];simp only [atC,Option.bind_some];exact slot)
  | cons b π =>
    obtain ⟨r,s⟩ := b
    rw [entryAt_cons_D3] at h
    obtain ⟨t,ht,sub⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,slot⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨mem,atC⟩ := (slice_row src _ _).mp hu
    change E.colAt (outer (i+r)) = some u at atC
    rw [get_outer] at atC
    let c : ColAddr := ⟨(i+r,s)::π,j⟩
    have atX : E.entryAt ⟨c,n⟩ = some x := by
      have eq : E = .node E.cols := by cases E; rfl
      conv_lhs => rw [eq]
      rw [entryAt_cons_D3,atC,Option.bind_some,slot,Option.bind_some];exact sub
    obtain ⟨v,hv,_⟩ := Tree.colAt_of_entryAt atX
    have mc := (Tree.mem_colAddrs_iff E c).mpr (by rw [hv];rfl)
    exact bound c n ((inner_iff (a := outer i) (j := i+r) (m := s) (xs := π) src rfl mc).mpr
      ((row_iff src).mp mem)) atX

open TBMSY.BTBMS.NER.Raw

theorem lift_enc (i d : Nat) (X : Forest)
    (h : ∀ e x, X.entryAt e = some x → i ≤ x.1) :
    Raw.raise 0 d (enc X) = Raw.raise (i+1) d (enc X) := by
  match X with
  | .node cs =>
    apply Raw.Scope.cols_inj
    rw [raised_columns,raised_columns,columns,Tree.cols,List.map_map,List.map_map]
    refine List.map_congr_left fun c hc => ?_
    apply column_eq
    simp only [Function.comp_apply,raised_entries,entries,List.map_map]
    refine List.map_congr_left fun ⟨p,F⟩ hf => ?_
    obtain ⟨a,ha⟩ := List.mem_iff_getElem?.mp hc
    obtain ⟨b,hb⟩ := List.mem_iff_getElem?.mp hf
    have low : i ≤ p := h ⟨⟨[],a⟩,b⟩ (p,F) (by rw [entryAt_nil_D3,ha,Option.bind_some,hb])
    have sub : ∀ e x, F.entryAt e = some x → i ≤ x.1 := by
      rintro ⟨⟨π,j⟩,n⟩ x atX
      exact h ⟨⟨(a,b)::π,j⟩,n⟩ x (by rw [entryAt_cons_D3,ha,Option.bind_some,hb,Option.bind_some];exact atX)
    have eq : bump 0 d (p+1) = bump (i+1) d (p+1) := by unfold bump;split_ifs <;> omega
    simp only [Function.comp,cell,Raw.raised,eq,lift_enc i d F sub]
termination_by sizeOf X
decreasing_by
  have a := List.sizeOf_lt_of_mem hc
  have b := List.sizeOf_lt_of_mem hf
  simp at b ⊢; omega

open R5WBlocks.Standard (text)
abbrev C := TBMS.Native.Column

def pad (xs : List C) : Lex (Nat → WithBot C) := toLex fun k => xs[k]?

theorem text_eq (src : InL E) (ei : E.colAt (outer i) = some []) (b : Nat) :
    text b (record E i) = pad (enc (Scan.shift i (b-i) (slice E (outer i)))).columns := by
  rw [← raise_enc,← lift_enc i _ _ (slice_support src ei),raised_columns,columns]
  apply congrArg toLex
  funext k
  simp only [List.getElem?_map,active_iff src ei]
  cases h : (slice E (outer i)).cols[k]? with
  | none =>
    have no : ¬ i+k < stop E (outer i) := by
      intro l
      have m : outer (i+k) ∈ blockCols E (outer i) := (row_iff src).mpr ⟨Nat.le_add_right _ _,l⟩
      obtain ⟨t,atT⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff ..).mp (block_mem.mp m).1)
      have e := (slice_row (a := outer i) src k t).mpr ⟨m,atT⟩
      rw [h] at e;contradiction
    rw [if_neg no];rfl
  | some t =>
    obtain ⟨m,atT⟩ := (slice_row src _ _).mp h
    change E.colAt (outer (i+k)) = some t at atT
    rw [get_outer] at atT
    have l : i+k < stop E (outer i) := ((row_iff src).mp m).2
    have a := List.getElem?_eq_some_iff.mp atT
    have g : i+k < (enc E).columns.length := by rw [columns,List.length_map];exact a.1
    rw [if_pos l]
    simp only [R5WBlocks.Standard.read,R5WBlocks.Standard.base,R5WBlocks.Standard.rawCol,
      R5WBlocks.colAt,record,code,StdM.right_pair,StdM.left_pair,add_std,get_expr _ _ g,
      Denumerable.ofNat_encode,columns,List.getElem_map,a.2]
    rfl

theorem pad_lt {x y : List C} (h : pad x < pad y) :
    lexRun (x.map columnCmp) y = .lt := by
  obtain ⟨k,eq,lt⟩ := h
  change ∀ i, i < k → (x[i]? : WithBot C) = y[i]? at eq
  change @LT.lt (WithBot C) _ x[k]? y[k]? at lt
  induction k generalizing x y with
  | zero =>
    cases y with
    | nil => exact (not_lt_of_ge bot_le lt).elim
    | cons b ys =>
      cases x with
      | nil => rfl
      | cons a xs =>
        have l : columnCmp a b = .lt := WithBot.coe_lt_coe.mp
          (show (↑a : WithBot C) < ↑b from lt)
        rw [List.map_cons,lexRun,l]
  | succ k ih =>
    have e : x[0]? = y[0]? := eq 0 (Nat.succ_pos k)
    cases y with
    | nil => exact (not_lt_of_ge bot_le lt).elim
    | cons b ys =>
      cases x with
      | nil => contradiction
      | cons a xs =>
        obtain rfl : a = b := Option.some.inj e
        rw [List.map_cons,lexRun,(columnCmp_eq_iff _ _).mpr rfl]
        exact ih (x := xs) (y := ys) (fun i h => eq (i+1) (Nat.succ_lt_succ h)) lt

theorem pad_lt_iff (X Y : Forest) : pad (enc X).columns < pad (enc Y).columns ↔ X < Y := by
  have f (A B : Forest) (l : pad (enc A).columns < pad (enc B).columns) : A < B := by
    apply (R4Validity.lt_iff ..).mp
    rw [ExprLt,TBMS.Native.cmp,expr_comparators];exact pad_lt l
  refine ⟨f _ _,fun l => lt_of_not_ge ?_⟩
  intro rev
  rcases rev.eq_or_lt with e|v
  · have t : (enc Y).columns = (enc X).columns := by
      exact List.ext_getElem? (fun i => congrFun (congrArg ofLex e) i)
    exact l.ne' (enc_injective (Raw.Scope.cols_inj t))
  exact l.not_ge (f _ _ v).le

theorem moved {b : Nat} (l : i ≤ b) (X : Forest) :
    relKey b (Scan.shift i (b-i) X) = relKey i X := by
  have u := relKey_shift i (b-i) 1 i le_rfl X
  rw [kappa_fix _ _ _ _ le_rfl,Nat.one_mul,Nat.add_sub_of_le l] at u
  exact u

/-- Allow distinct forests and any common target base. -/
theorem text_lt_iff {F : Forest} (a : InL E) (c : InL F)
    (ei : E.colAt (outer i) = some []) (fj : F.colAt (outer j) = some [])
    {b : Nat} (hi : i ≤ b) (hj : j ≤ b) :
    text b (record E i) < text b (record F j) ↔
      relKey i (slice E (outer i)) < relKey j (slice F (outer j)) := by
  rw [text_eq a ei,text_eq c fj,pad_lt_iff,← relKey_lt_iff b,moved hi,moved hj]

theorem text_le_iff {F : Forest} (a : InL E) (c : InL F)
    (ei : E.colAt (outer i) = some []) (fj : F.colAt (outer j) = some [])
    {b : Nat} (hi : i ≤ b) (hj : j ≤ b) :
    text b (record E i) ≤ text b (record F j) ↔
      relKey i (slice E (outer i)) ≤ relKey j (slice F (outer j)) := by
  rw [← not_lt,← not_lt]
  exact not_congr (text_lt_iff c a fj ei hj hi)

theorem text_pair (s : IsStd E) (ei : E.colAt (outer i) = some [])
    (ej : E.colAt (outer j) = some []) (l : i ≤ j) :
    text (i+j) (record E j) ≤ text (i+j) (record E i) := by
  apply (text_le_iff (std_inL s) (std_inL s) ej ei (by omega) (by omega)).mpr
  simpa [complete,outer,ColAddr.num] using outerPair s ei ej l

theorem siblings (m : Nat) : R5WBlocks.Siblings m := by
  intro x path
  obtain ⟨E,rfl,s,_⟩ := R5WColors.descendants path
  intro i j a b l p q
  have root (u : Nat) (hu : u < (enc E).columns.length) (e : (enc E).columns[u].entries = []) :
      E.colAt (outer u) = some [] := by
    apply (root_iff (by rw [columns,List.length_map] at hu;exact hu)).mp
    rw [sees_iff,code,get_expr _ _ hu,len_col,e];rfl
  exact text_pair s (root _ a p) (root _ b q) l.le

theorem outer_lt_iff {F : Forest} {m : Nat} (D : Decoder m) (a : InL E) (c : InL F)
    (ei : E.colAt (outer i) = some []) (fj : F.colAt (outer j) = some []) :
    R5WBlocks.OuterLT StdM D (record E i) (record F j) ↔
      relKey i (slice E (outer i)) < relKey j (slice F (outer j)) := by
  have l := (List.getElem?_eq_some_iff.mp ((get_outer F j).symm.trans fj)).1
  have root : R5WBlocks.Standard.Root (record F j) :=
    ⟨by rw [R5WBlocks.Standard.base,record,StdM.left_pair,StdM.right_pair,length];exact l,
      (root_iff l).mpr fj⟩
  exact (R5WBlocks.Standard.lt_text D _ _ (i+j) root (by
    simp only [R5WBlocks.Standard.base,record,StdM.right_pair];exact le_rfl)).trans
    (text_lt_iff a c ei fj (by omega) (by omega))

/-- At any actual block boundary, a first parent in the block would extend it. -/
theorem boundary (s : IsStd E) {a c : ColAddr} (ma : a ∈ E.colAddrs) (mc : c ∈ E.colAddrs)
    (same : c.path = a.path) (next : c.col = stop E a) :
    relKey (c.num 0) (slice E c) ≤ relKey (a.num 0) (slice E a) := by
  apply adjacent s ma mc same next
  intro q first
  by_contra! low
  have src := std_inL s
  have lt := parent_lt_num src.1 first
  let k := q - a.num 0
  let t : ColAddr := ⟨a.path,a.col+k⟩
  have l : a.col+k < c.col := by simp only [ColAddr.num,same] at lt low;unfold k ColAddr.num;omega
  have u : t ∈ blockCols E a := (row_iff src).mpr ⟨Nat.le_add_right _ _,l.trans_eq next⟩
  have res : c.resolve 0 q = some t := (ColAddr.resolve_spec ..).mpr
    ⟨.inr ⟨same.symm,l⟩,by simp only [t,k,ColAddr.num] at *;omega⟩
  have p : R5KRank.up E c = some t := by rw [R5KRank.up,first,Option.bind_some,res]
  have m := block_mem.mpr ⟨mc,show Under E a c from .head p (block_mem.mp u).2⟩
  have v : (⟨a.path,c.col⟩ : ColAddr) ∈ blockCols E a := by rw [← same];exact m
  exact next.not_lt ((row_iff src).mp v).2

/-- On the same physical row, skip complete intermediate blocks. -/
theorem row_pair (s : IsStd E) {a c : ColAddr} (ma : a ∈ E.colAddrs) (mc : c ∈ E.colAddrs)
    (same : c.path = a.path) (l : a.col < c.col)
    (low : ∀ q, (Scan.parents E c)[0]? = some q → q < a.num 0) :
    relKey (c.num 0) (slice E c) ≤ relKey (a.num 0) (slice E a) := by
  have src := std_inL s
  have hi : stop E a ≤ c.col := by
    by_contra! bad
    have u : (⟨a.path,c.col⟩ : ColAddr) ∈ blockCols E a := (row_iff src).mpr ⟨l.le,bad⟩
    rw [← same] at u
    have t : Under E a c := (block_mem.mp u).2
    rcases Relation.ReflTransGen.cases_head t with eq|⟨p,h,v⟩
    · exact l.ne (congrArg ColAddr.col eq.symm)
    obtain ⟨q,first,res⟩ := Option.bind_eq_some_iff.mp h
    exact (low q first).not_ge ((Under.le v).trans_eq (ColAddr.resolve_num res))
  rcases hi.eq_or_lt with eq|lt
  · exact boundary s ma mc same eq.symm
  let t : ColAddr := ⟨a.path,stop E a⟩
  have mt := (Tree.mem_colAddrs_iff E t).mpr (onStack_colAt ((Tree.mem_colAddrs_iff ..).mp mc)
    (.inr ⟨same.symm,lt⟩))
  have pos := row_stop src ma
  have step : a.num 0 ≤ t.num 0 := by simp only [ColAddr.num,t];omega
  exact (row_pair s mt mc same lt (fun q f => (low q f).trans_le step)).trans
    (boundary s ma mt rfl rfl)
termination_by c.col-a.col
decreasing_by omega

theorem descendant {m : Nat} {x : Expr}
    (p : Relation.TransGen Raw.Step x (WeakE.Fn m)) :
    ∃ E, enc E = x ∧ IsStd E ∧ R5WColors.Bounded (m+1) E ∧
      (∀ a c : ColAddr, a ∈ E.colAddrs → c ∈ E.colAddrs → c.path = a.path → a.col < c.col →
        (Scan.parents E a)[0]? = (Scan.parents E c)[0]? →
        relKey (c.num 0) (slice E c) ≤ relKey (a.num 0) (slice E a)) ∧
      ∀ i j, E.colAt (outer i) = some [] → E.colAt (outer j) = some [] → i ≤ j →
        text (i+j) (StdM.pair (encode x) j) ≤ text (i+j) (StdM.pair (encode x) i) := by
  obtain ⟨E,rfl,s,b⟩ := R5WColors.descendants p
  refine ⟨E,rfl,s,b,?_,fun _ _ u v l => text_pair s u v l⟩
  intro a c ma mc same l eq
  exact row_pair s ma mc same l (fun _ q => parent_lt_num (std_inL s).1 (eq.trans q))

end
end R5WSiblings
