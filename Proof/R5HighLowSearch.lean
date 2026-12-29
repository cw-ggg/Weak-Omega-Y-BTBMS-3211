import R5HighLowCut
import R4WriteDirect
import R4AdjacentGenerated

/-! 沿用 R4Search 的原生写入与相邻头定理。低边请求额外记录静态带。 -/
set_option autoImplicit false
namespace R5HighLow
open WeakE WeakE.Cover WeakE.Cover.Search
open WordPrice LetterBridge TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open LetterHeight (Row letters physical survivors Good Legal)

variable {X Z : Segment} {i j u p x c y D : Nat} {s t P Q : Row} {w β v R : List Letter}
  {a : Letter} {b : Expr}

def Need (X : Segment) (x c : Nat) (β : List Letter) (p : Nat) (q : Price D) : Prop :=
  c ≤ p ∧ Bound q p ∧ cost q < β ∧ Chain X q x p

def needs (D : Nat) (X : Segment) (x c : Nat) (β : List Letter) : Set (Nat × Price D) :=
  {r | Need X x c β r.1 r.2}

theorem finite_needs (D : Nat) (X : Segment) (x c : Nat) (β : List Letter) :
    (needs D X x c β).Finite := by
  let labels : Set (WithTop Nat) := insert ⊤ (WithTop.some '' Set.Iio x)
  have hf : labels.Finite := ((Set.finite_Iio x).image WithTop.some).insert _
  have keys : {q : Key D | ∀ i, q i ∈ labels}.Finite :=
    Set.Finite.pi' (t := fun _ : Fin (D+1) => labels) (fun _ => hf)
  apply ((Set.finite_Iio x).prod ((Set.finite_Iio x).prod keys)).subset
  rintro ⟨p,q⟩ ⟨_,bd,_,path⟩
  refine ⟨path.lt,bd.1.trans_lt path.lt, fun i => ?_⟩
  by_cases h : q.2 i = ⊤
  · exact .inl h
  obtain ⟨v,he⟩ := WithTop.ne_top_iff_exists.mp h
  exact .inr ⟨v,(bd.2 i v he.symm).trans_lt path.lt,he⟩

theorem price_for_all (D : Nat) (ctrl : Control X x c β) (lt : R < β)
    (desc : Desc R) (ok : ∀ z ∈ R, Valid x z) :
    ∃ δ : List Letter, R < δ ∧ δ < β ∧ Desc δ ∧ (∀ z ∈ δ, Valid x z) ∧
      ∀ p (q : Price D), Need X x c β p q → cost q < δ := by
  let U := (fun r : Nat × Price D => cost r.2) '' needs D X x c β
  have fin : U.Finite := (finite_needs D X x c β).image _
  obtain ⟨M,hM,hm⟩ := (fin.insert R).exists_maximalFor id _ ⟨R,Set.mem_insert _ _⟩
  have maxM : ∀ t ∈ insert R U, t ≤ M := by
    intro t ht
    exact le_of_not_gt fun h => h.not_ge (hm ht h.le)
  have data : M < β ∧ Desc M ∧ ∀ z ∈ M, Valid x z := by
    rcases hM with rfl | ⟨⟨p,q⟩,⟨_,bd,h,path⟩,rfl⟩
    · exact ⟨lt,desc,ok⟩
    · exact ⟨h,cost_desc _,fun a ha => (cost_valid bd path.lt a ha).2⟩
  have hn := ctrl.2.2.1
  have last : ⊥ < β.getLast hn := bot_lt_iff_ne_bot.mpr (ctrl.2.1 _ (List.getLast_mem hn)).1
  obtain ⟨lo,hi⟩ := between_min (fun _ => bot_le) ctrl.1 hn last data.1
  refine ⟨push M ⊥,(maxM R (Set.mem_insert _ _)).trans_lt lo,hi,desc_push data.2.1 _,
    push_valid data.2.2 trivial,fun p q h => ?_⟩
  exact (maxM _ (.inr ⟨(p,q),h,rfl⟩)).trans_lt lo

theorem tail_for_all (D : Nat) (ctrl : Control X x c β) (lt : R < β)
    (hi : β ≤ push R a) (desc : Desc R) (ok : ∀ z ∈ R, Valid x z) :
    ∃ v : List Letter, v ≠ [] ∧ Desc v ∧ (∀ z ∈ v, z < a ∧ Valid x z) ∧
      v.foldl push R < β ∧ ∀ p (q : Price D), Need X x c β p q → cost q < v.foldl push R := by
  obtain ⟨δ,lo,hδ,dδ,oδ,all⟩ := price_for_all D ctrl lt desc ok
  obtain ⟨v,ne,d,s,small,e⟩ := exists_tail dδ lo (hδ.trans_le hi)
  exact ⟨v,ne,d,fun z hz => ⟨small z hz,oδ z (s.subset hz)⟩,e.trans_lt hδ, e.symm ▸ all⟩

theorem tail_chain {q : Price D} (h : Tail X (cost q) i j) : i = j ∨ Chain X q i j := by
  induction h with
  | refl => exact .inl rfl
  | tail _ h ih =>
    right
    rcases ih with rfl | t
    · exact .one h
    · exact t.trans (.one h)

def Keeps (D : Nat) (X : Segment) (x c : Nat) (β : List Letter) (s : Row) : Prop :=
  ∀ p (q : Price D), Need X x c β p q →
    ∃ j, j < x ∧ Qualifies s j (cost q) ∧ (j = p ∨ Chain X q j p)

theorem Keeps.extend (low : Keeps D X x c β s) (pre : s <+: t) : Keeps D X x c β t := by
  intro p q req
  obtain ⟨j,l,h,d⟩ := low p q req
  exact ⟨j,l,qualifies_prefix h pre,d⟩

theorem keeps_first (adj : LocalA X) (rs : Readable x s)
    (e : X.val.columns[x]? = some (physical x s)) (h : First s β i) :
    Keeps D X x c β (s.take (i+1)) := by
  intro p q req
  obtain ⟨j,hj,tail⟩ := greedy adj rs e (cost_ne q) req.2.2.2.route
  have ji : j ≤ i := by
    apply le_of_not_gt
    intro l
    exact hj.before.not_ge ((req.2.2.1.le.trans h.atHead).trans (take_price_mono s l hj.lt.le))
  exact ⟨_,rs.parent _ (List.getElem_mem hj.lt),qualifies_prefix
    (qualifies_take hj.lt hj.atHead) (take_pre s (Nat.succ_le_succ ji)),tail_chain tail⟩

theorem Keeps.rewrite (low : Keeps D X x c β (P ++ [(y,a)])) (pre : P <+: Q)
    (last : EndsAt Q y) (high : ∀ p (q : Price D), Need X x c β p q → cost q < ν (letters Q)) :
    Keeps D X x c β Q := by
  intro p q req
  obtain ⟨j,l,h,d⟩ := low p q req
  refine ⟨j,l,?_,d⟩
  obtain ⟨i,hi,par,le⟩ := row_index h
  rcases lt_or_ge i P.length with lt | ge
  · have hw := qualifies_take hi le
    rw [List.take_append_of_le_length lt,List.getElem_append_left lt] at hw
    rw [List.getElem_append_left lt] at par
    rw [← par]
    exact qualifies_prefix hw ((List.take_prefix _ _).trans pre)
  · have eq : i = P.length := by simp at hi; omega
    subst i
    simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero] at par
    subst j
    exact last.qualifies (high _ _ req).le

theorem next_head (adj : LocalA X) (rs : Readable y s)
    (e : X.val.columns[y]? = some (physical y s)) (ne : β ≠ []) (path : Route X β y c)
    (small : ν (letters Q) < β) (low : Keeps D X x c β Q) :
    ∃ j, ∃ h : First (Q ++ survivors s Q) β j, Q.length ≤ j ∧
      ((Q ++ survivors s Q)[j]'h.lt).1 < y ∧ Tail X β ((Q ++ survivors s Q)[j]'h.lt).1 c ∧
      Keeps D X x c β ((Q ++ survivors s Q).take (j+1)) := by
  obtain ⟨i,hi,tail⟩ := greedy adj rs e ne path
  obtain ⟨j,hj,le,par⟩ := join_first hi small
  refine ⟨j,hj,le,?_,?_,low.extend ?_⟩
  · rw [par]; exact rs.parent _ (List.getElem_mem hi.lt)
  · rwa [par]
  · simpa only [List.take_left] using take_pre (Q ++ survivors s Q) (le.trans (Nat.le_succ j))

structure Pass (D : Nat) (X : Segment) (x c : Nat) (β : List Letter)
    (b : Expr) (y : Nat) (Q : Row) : Prop where
  read : Readable x Q
  ne : Q ≠ []
  last : EndsAt Q y
  small : ν (letters Q) < β
  high : ∀ p (q : Price D), Need X x c β p q → cost q < ν (letters Q)
  low : Keeps D X x c β Q
  path : Relation.ReflTransGen Raw.Step (bareEnd b x y Q) X.val
  safe : Safe X b x Q
  earlier : y < x
  tail : Tail X β y c

theorem reduce_at (write : WriteAt) (ctrl : Control X x c β) (base : Base X x b)
    (sh : Shape Z) (e : Z.val = b.snoc (physical x s)) (rs : Readable x s)
    (path : Relation.ReflTransGen Raw.Step Z.val X.val)
    (safe : Z = X ∨ Safe X b x (s.take i))
    (h : First s β i) (tail : Tail X β (s[i]'h.lt).1 c)
    (low : Keeps D X x c β (s.take (i+1))) :
    ∃ Q, Pass D X x c β b (s[i]'h.lt).1 Q := by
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
  obtain ⟨v,ne,desc,ok,small,high⟩ := tail_for_all D ctrl lo hi (desc_ν _) (good_price rp.good)
  let R := writeRow P y v
  have val : ν (letters R) = v.foldl push (ν (letters P)) := by
    rw [show R = writeRow P y v from rfl,letters_write,ν,List.foldl_append]; rfl
  have all : ∀ p (q : Price D), Need X x c β p q → cost q < ν (letters R) := val.symm ▸ high
  have last := write_ends P y ne
  refine ⟨R,readable_write ra ne (fun z hz => (ok z hz).2),by simp [R,writeRow,ne],last,
    val.trans_lt small,all,low.rewrite (List.prefix_append _ _) last all,
    (write Z b x s i h.lt v sh base.size e rs ne desc ok).trans path,?_,
    rs.parent _ (List.getElem_mem h.lt),tail⟩
  rcases safe with rfl | safe
  · exact safe_write e rs h.lt ne ok
  · exact safe.extend (List.prefix_append _ _)

theorem descend (write : WriteAt) (shape : Shape X) (adj : LocalA X)
    (ctrl : Control X x c β) (base : Base X x b) (st : Pass D X x c β b y Q) (ne : y ≠ c) :
    ∃ z R, z < y ∧ Pass D X x c β b z R := by
  obtain ⟨s,rs,e⟩ := donor shape base st.earlier
  obtain ⟨j,hj,le,lt,tail,low⟩ := next_head adj rs e ctrl.2.2.1 (tail_strict st.tail ne) st.small st.low
  have join := readable_join st.read st.ne rs st.earlier
  have raw := (native_advance shape base st.earlier e rs st.read).to_reflTransGen.trans st.path
  obtain ⟨Z,ez,sh,_⟩ := segment_join shape base st.safe join st.ne raw
  have pre : Q <+: (Q ++ survivors s Q).take j := by
    simpa only [List.take_left] using take_pre (Q ++ survivors s Q) le
  obtain ⟨R,next⟩ := reduce_at write ctrl base sh ez join (ez.symm ▸ raw)
    (.inr (st.safe.extend pre)) hj tail low
  exact ⟨_,R,lt,next⟩

theorem complete (write : WriteAt) (shape : Shape X) (adj : LocalA X)
    (ctrl : Control X x c β) (base : Base X x b) (st : Pass D X x c β b y Q) :
    ∃ R, Pass D X x c β b c R := by
  induction y using Nat.strong_induction_on generalizing Q with
  | h y ih =>
    by_cases eq : y = c
    · subst y
      exact ⟨Q,st⟩
    · obtain ⟨z,R,lt,next⟩ := descend write shape adj ctrl base st eq
      exact ih z lt next

theorem prepare_rows (D : Nat) (write : WriteAt) (shape : Shape X)
    (len : X.val.columns.length = x+1) (adj : LocalA X) (ctrl : Control X x c β) :
    ∃ b Q, Base X x b ∧ Pass D X x c β b c Q := by
  obtain ⟨b,s,base,e,rs,row⟩ := terminal shape len
  obtain ⟨i,h,tail⟩ := greedy adj rs row ctrl.2.2.1 ctrl.2.2.2
  obtain ⟨Q,st⟩ := reduce_at (D := D) write ctrl base shape e rs .refl (.inl rfl) h tail
    (keeps_first adj rs row h)
  obtain ⟨R,r⟩ := complete write shape adj ctrl base st
  exact ⟨b,R,base,r⟩

end R5HighLow
