import R4Cut
import R5ZChainZero

/-! 普通侧的任意字价。先确定须留下的最高价 δ，再沿原表贪心降父。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open TBMS.Native TBMSY.BTBMS.NER WordPrice LetterBridge WeakE.Cover WeakE.Cover.Search
open LetterHeight (Row letters physical survivors move)
open WeakE (Segment)
variable {X Z : Segment} {i j x c p y : ℕ} {s P Q : Row} {w β δ : List Letter} {a : Letter} {b : Expr}

structure Budget (x : ℕ) (δ β : List Letter) : Prop where
  desc : Desc β
  pos : β ≠ []
  last : ⊥ < β.getLast pos
  under : δ < β
  sorted : Desc δ
  legal : ∀ z ∈ δ, Valid x z

def Preserved (X : Segment) (x : ℕ) (δ : List Letter) (Q : Row) : Prop :=
  ∀ {w p}, w ≠ [] → w ≤ δ → Route X w x p → ∃ j, Qualifies Q j w ∧ Tail X w j p

theorem Preserved.extend (h : Preserved X x δ P) (e : P <+: Q) : Preserved X x δ Q := by
  intro w p ne le path
  obtain ⟨j,k,t⟩ := h ne le path
  exact ⟨_,qualifies_prefix k e,t⟩

theorem first (adj : LocalA X) (r : Readable x s) (e : X.val.columns[x]? = some (physical x s))
    (h : First s β i) (l : δ < β) : Preserved X x δ (s.take (i+1)) := by
  intro w p ne le path
  obtain ⟨j,k,t⟩ := greedy adj r e ne path
  have ji : j ≤ i := le_of_not_gt fun g =>
    k.before.not_ge (((le.trans l.le).trans h.atHead).trans (take_price_mono s g k.lt.le))
  exact ⟨_,qualifies_prefix (qualifies_take k.lt k.atHead) (take_pre s (Nat.succ_le_succ ji)),t⟩

theorem Preserved.replace (h : Preserved X x δ (P ++ [(y,a)])) (pre : P <+: Q)
    (last : EndsAt Q y) (high : δ ≤ ν (letters Q)) : Preserved X x δ Q := by
  intro w p ne le path
  obtain ⟨j,k,t⟩ := h ne le path
  refine ⟨j,?_,t⟩
  obtain ⟨i,hi,par,ok⟩ := row_index k
  rcases lt_or_ge i P.length with lt | ge
  · have hw := qualifies_take hi ok
    rw [List.take_append_of_le_length lt,List.getElem_append_left lt] at hw
    rw [List.getElem_append_left lt] at par
    rw [← par]
    exact qualifies_prefix hw ((List.take_prefix _ _).trans pre)
  have eq : i = P.length := by simp at hi;omega
  subst i
  simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero] at par
  subst j
  exact last.qualifies (le.trans high)

theorem suffix (f : Budget x δ β) (l : ν (letters P) < β) (r : β ≤ push (ν (letters P)) a)
    (m : Readable x P) : ∃ v, v ≠ [] ∧ Desc v ∧ (∀ z ∈ v, z < a ∧ Valid x z) ∧
      v.foldl push (ν (letters P)) < β ∧ δ ≤ v.foldl push (ν (letters P)) := by
  let t := max δ (ν (letters P))
  have d : Desc t ∧ ∀ z ∈ t, Valid x z := by
    rcases le_total δ (ν (letters P)) with h|h
    · rw [show t = _ from max_eq_right h];exact ⟨desc_ν _,good_price m.good⟩
    rw [show t = _ from max_eq_left h];exact ⟨f.sorted,f.legal⟩
  obtain ⟨lt,hi⟩ := between_min (fun _ => bot_le) f.desc f.pos f.last (show t < β from max_lt f.under l)
  obtain ⟨v,ne,dv,sv,low,u⟩ := exists_tail (desc_push d.1 _) ((le_max_right _ _).trans_lt lt) (hi.trans_le r)
  exact ⟨v,ne,dv,fun z k => ⟨low z k,push_valid d.2 (show Valid x ⊥ from trivial) z (sv.subset k)⟩,
    u.trans_lt hi,(le_max_left _ _).trans (lt.le.trans_eq u.symm)⟩

structure State (X : Segment) (x c : ℕ) (δ β : List Letter) (b : Expr) (y : ℕ) (Q : Row) : Prop where
  read : Readable x Q
  ne : Q ≠ []
  last : EndsAt Q y
  small : ν (letters Q) < β
  kept : Preserved X x δ Q
  path : Relation.ReflTransGen Raw.Step (bareEnd b x y Q) X.val
  safe : Safe X b x Q
  earlier : y < x
  rest : Tail X β y c

theorem write (f : Budget x δ β) (base : Base X x b)
    (sh : Shape Z) (e : Z.val = b.snoc (physical x s)) (rs : Readable x s)
    (path : Relation.ReflTransGen Raw.Step Z.val X.val)
    (safe : Z = X ∨ Safe X b x (s.take i))
    (h : First s β i) (tail : Tail X β (s[i]'h.lt).1 c)
    (low : Preserved X x δ (s.take (i+1))) :
    ∃ Q, State X x c δ β b (s[i]'h.lt).1 Q := by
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
  obtain ⟨v,ne,desc,ok,small,high⟩ := suffix f lo hi rp
  let R := writeRow P y v
  have val : ν (letters R) = v.foldl push (ν (letters P)) := by
    rw [show R = writeRow P y v from rfl,letters_write,ν,List.foldl_append]; rfl
  have last := write_ends P y ne
  refine ⟨R,readable_write ra ne (fun z hz => (ok z hz).2),by simp [R,writeRow,ne],last,
    val.trans_lt small,low.replace (List.prefix_append _ _) last (high.trans_eq val.symm),
    (Write.writeAt_direct Z b x s i h.lt v sh base.size e rs ne desc ok).trans path,?_,
    rs.parent _ (List.getElem_mem h.lt),tail⟩
  rcases safe with rfl | safe
  · exact safe_write e rs h.lt ne ok
  · exact safe.extend (List.prefix_append _ _)

theorem finish (f : Budget x δ β) (sh : Shape X) (base : Base X x b) (st : State X x c δ β b y Q) :
    ∃ R, State X x c δ β b c R := by
  induction y using Nat.strong_induction_on generalizing Q with
  | h y ih =>
    by_cases eq : y = c
    · subst y;exact ⟨_,st⟩
    obtain ⟨s,rs,e⟩ := donor sh base st.earlier
    obtain ⟨i,hi,tail⟩ := greedy (R4Adjacent.search_generated X sh) rs e f.pos (tail_strict st.rest eq)
    obtain ⟨j,hj,le,par⟩ := join_first hi st.small
    have join := readable_join st.read st.ne rs st.earlier
    have raw := (native_advance sh base st.earlier e rs st.read).to_reflTransGen.trans st.path
    obtain ⟨Z,ez,sz,_⟩ := segment_join sh base st.safe join st.ne raw
    have pre : Q <+: (Q ++ survivors s Q).take j := by
      simpa only [List.take_left] using take_pre (Q ++ survivors s Q) le
    obtain ⟨R,next⟩ := write (c:=c) f base sz ez join (ez.symm ▸ raw) (.inr (st.safe.extend pre)) hj
      (by rw [par];assumption) (Preserved.extend st.kept (pre.trans (take_pre _ (Nat.le_succ j))))
    exact ih ((Q ++ survivors s Q)[j]'hj.lt).1 (by rw [par];exact rs.parent _ (List.getElem_mem hi.lt)) next

theorem prepare (f : Budget x δ β) (sh : Shape X) (len : X.val.columns.length = x+1)
    (path : Route X β x c) : ∃ b Q, Base X x b ∧ State X x c δ β b c Q := by
  obtain ⟨b,s,base,e,rs,row⟩ := terminal sh len
  have adj := R4Adjacent.search_generated X sh
  obtain ⟨i,h,tail⟩ := greedy adj rs row f.pos path
  obtain ⟨Q,st⟩ := write f base sh e rs .refl (.inl rfl) h tail (first adj rs row h f.under)
  exact ⟨b,_,base,(finish f sh base st).choose_spec⟩
end R5ZChainArms
