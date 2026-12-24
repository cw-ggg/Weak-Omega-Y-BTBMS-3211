import R4SearchInterface

/-! Termination by the current control parent, independent of the number of
    requests or the changing length of the shell. -/
set_option autoImplicit false
namespace WeakE.Cover.Search
open WordPrice LetterBridge TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open KCheck.UnderK.Second
open LetterHeight (Row letters physical survivors Good Legal)

variable {X Z : Segment} {i j u p x c y D : Nat} {s t P Q : Row} {w β v : List Letter}
  {a : Letter} {b : Expr}

/-- All requests and tails refer to X. The bare parent y is the induction parameter. -/
structure Stage (D : Nat) (X : Segment) (x c : Nat) (β : List Letter)
    (b : Expr) (y : Nat) (Q : Row) : Prop where
  read : Readable x Q
  ne : Q ≠ []
  last : EndsAt Q y
  small : ν (letters Q) < β
  high : ∀ p (q : Key D), Request X x c β p q → code q < ν (letters Q)
  low : Low D X x c β Q
  path : Relation.ReflTransGen Raw.Step (bareEnd b x y Q) X.val
  safe : Safe X b x Q
  earlier : y < x
  tail : Tail X β y c

theorem lower (write : WriteAt) (ctrl : Control X x c β) (base : Base X x b)
    (sh : Shape Z) (e : Z.val = b.snoc (physical x s)) (rs : Readable x s)
    (path : Relation.ReflTransGen Raw.Step Z.val X.val)
    (safe : Z = X ∨ Safe X b x (s.take i))
    (h : First s β i) (tail : Tail X β (s[i]'h.lt).1 c)
    (low : Low D X x c β (s.take (i+1))) :
    ∃ Q, Stage D X x c β b (s[i]'h.lt).1 Q := by
  let y := (s[i]'h.lt).1
  let a := (s[i]'h.lt).2
  let P := s.take i
  have eq : s.take (i+1) = P ++ [(y,a)] := List.take_succ_eq_append_getElem h.lt
  have rp := readable_prefix rs (List.take_prefix i s)
  have ra := readable_prefix rs (List.take_prefix (i+1) s)
  rw [eq] at ra low
  have lo : ν (letters P) < β := by rw [letters,List.map_take]; exact h.before
  have hi : β ≤ push (ν (letters P)) a := by
    have bound := h.atHead
    rw [letters,← List.map_take,eq,List.map_append,ν,List.foldl_append] at bound
    exact bound
  obtain ⟨v,ne,desc,ok,small,high⟩ := choose_tail D ctrl lo hi (desc_ν _) (good_price rp.good)
  let R := writeRow P y v
  have val : ν (letters R) = v.foldl push (ν (letters P)) := by
    rw [show R = writeRow P y v from rfl,letters_write,ν,List.foldl_append]; rfl
  have all : ∀ p (q : Key D), Request X x c β p q → code q < ν (letters R) := val.symm ▸ high
  have last := write_ends P y ne
  refine ⟨R,readable_write ra ne (fun z hz => (ok z hz).2),by simp [R,writeRow,ne],last,
    val.trans_lt small,all,low.rewrite (List.prefix_append _ _) last all,
    (write Z b x s i h.lt v sh base.size e rs ne desc ok).trans path,?_,
    rs.parent _ (List.getElem_mem h.lt),tail⟩
  rcases safe with rfl | safe
  · exact safe_write e rs h.lt ne ok
  · exact safe.extend (List.prefix_append _ _)

theorem safe_join (h : Safe X b x Q) (t : Row) : ExprLt (b.snoc (physical x (Q ++ t))) X.val := by
  have lt := h t []
  rw [Expr.ofColumns,List.foldl_append,show b.columns.foldl Expr.snoc .nil = b from Trim.recover b,
    List.foldl_cons,List.foldl_nil] at lt
  exact lt

theorem segment_join (shape : Shape X) (base : Base X x b) (safe : Safe X b x Q)
    (r : Readable x (Q ++ t)) (ne : Q ≠ [])
    (path : Relation.ReflTransGen Raw.Step (b.snoc (physical x (Q ++ t))) X.val) :
    ∃ Z : Segment, Z.val = b.snoc (physical x (Q ++ t)) ∧ Shape Z ∧ prior Z X := by
  have lt := safe_join safe t
  obtain ⟨n,g⟩ := X.property.1
  have below : ExprLt (b.snoc (physical x (Q ++ t))) E := by
    rcases X.property.2 with h | h
    · exact _root_.trans lt h
    · rwa [← h]
  refine ⟨⟨_,⟨n,path.trans g⟩,.inl below⟩,rfl,?_,lt⟩
  intro i d e
  change (b.columns ++ [physical x (Q ++ t)])[i]? = some d at e
  by_cases hi : i < x
  · rw [List.getElem?_append_left (by rw [base.size]; exact hi),base.keep i hi] at e
    exact shape i d e
  · have l := (List.getElem?_eq_some_iff.mp e).choose
    rw [List.length_append,List.length_singleton,base.size] at l
    have eq : i = x := by omega
    subst i
    rw [List.getElem?_append_right (by rw [base.size]),base.size,Nat.sub_self,
      List.getElem?_cons_zero,Option.some.injEq] at e
    subst d
    exact ⟨⟨_,r.read _ (List.prefix_refl _)⟩,fun _ => physical_ne (by simp [ne])⟩

theorem donor (shape : Shape X) (base : Base X x b) (yx : y < x) :
    ∃ s, Readable y s ∧ X.val.columns[y]? = some (physical y s) := by
  have lt : y < b.columns.length := by rwa [base.size]
  have e := (base.keep _ yx).symm.trans (List.getElem?_eq_getElem lt)
  obtain ⟨w,hw⟩ := (shape _ _ e).1
  obtain ⟨s,hd,_,r⟩ := decompose hw
  exact ⟨s,r,e.trans (congrArg some hd)⟩

/-- An actual [1] step, followed by zero-index truncations and the next write.
    The strict decrease uses the original donor parent. -/
theorem decrease (write : WriteAt) (shape : Shape X) (adj : LocalA X)
    (ctrl : Control X x c β) (base : Base X x b) (st : Stage D X x c β b y Q) (ne : y ≠ c) :
    ∃ z R, z < y ∧ Stage D X x c β b z R := by
  obtain ⟨s,rs,e⟩ := donor shape base st.earlier
  obtain ⟨j,hj,le,lt,tail,low⟩ := advance adj rs e ctrl.2.2.1 (tail_strict st.tail ne) st.small st.low
  have join := readable_join st.read st.ne rs st.earlier
  have raw := (native_advance shape base st.earlier e rs st.read).to_reflTransGen.trans st.path
  obtain ⟨Z,ez,sh,_⟩ := segment_join shape base st.safe join st.ne raw
  have pre : Q <+: (Q ++ survivors s Q).take j := by
    simpa only [List.take_left] using take_pre (Q ++ survivors s Q) le
  obtain ⟨R,next⟩ := lower write ctrl base sh ez join (ez.symm ▸ raw)
    (.inr (st.safe.extend pre)) hj tail low
  exact ⟨_,R,lt,next⟩

theorem finish (write : WriteAt) (shape : Shape X) (adj : LocalA X)
    (ctrl : Control X x c β) (base : Base X x b) (st : Stage D X x c β b y Q) :
    ∃ R, Prepared D X x c β b R := by
  induction y using Nat.strong_induction_on generalizing Q with
  | h y ih =>
    by_cases eq : y = c
    · subst y
      exact ⟨Q,base,st.read,st.ne,st.last,st.small,st.high,st.low,st.path,st.safe⟩
    · obtain ⟨z,R,lt,next⟩ := decrease write shape adj ctrl base st eq
      exact ih z lt next

theorem terminal (shape : Shape X) (len : X.val.columns.length = x+1) :
    ∃ b s, Base X x b ∧ X.val = b.snoc (physical x s) ∧ Readable x s ∧
      X.val.columns[x]? = some (physical x s) := by
  cases e : X.val with
  | nil => simp [e,Expr.columns] at len
  | snoc b d =>
    have size : b.columns.length = x := by simpa [e,Expr.columns] using len
    have last : X.val.columns[x]? = some d := by rw [e,← size]; exact List.getElem?_concat_length
    obtain ⟨w,r⟩ := (shape x d last).1
    obtain ⟨s,rfl,_,rs⟩ := decompose r
    refine ⟨b,s,⟨size,?_⟩,rfl,rs,?_⟩
    · intro i hi
      rw [e,Expr.columns,List.getElem?_append_left (by rwa [size])]
    · rwa [← e]

/-- Condition A is used on the original, shaped input only. -/
theorem prepare_local (D : Nat) (write : WriteAt) (shape : Shape X)
    (len : X.val.columns.length = x+1) (adj : LocalA X) (ctrl : Control X x c β) :
    ∃ b Q, Prepared D X x c β b Q := by
  obtain ⟨b,s,base,e,rs,row⟩ := terminal shape len
  obtain ⟨i,h,tail⟩ := greedy adj rs row ctrl.2.2.1 ctrl.2.2.2
  obtain ⟨Q,st⟩ := lower (D := D) write ctrl base shape e rs .refl (.inl rfl) h tail
    (low_first adj rs row h)
  exact ⟨b,finish write shape adj ctrl base st⟩

theorem prepare (D : Nat) (adj : ∀ X, Shape X → LocalA X) (write : WriteAt) : CanPrepare D :=
  fun X _ _ _ sh len _ ctrl => prepare_local D write sh len (adj X sh) ctrl

#print axioms decrease
#print axioms prepare_local
#print axioms prepare
end WeakE.Cover.Search
