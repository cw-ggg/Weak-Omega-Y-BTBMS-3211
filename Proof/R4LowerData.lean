import R4LowerShape
import R4PrefixHeads

/-! Correct parent bounds on the restored column and the first inner column.
Only the latter can contain a second pointer to the enclosing head itself. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R4Lower
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second LetterHeight
open WeakE.Cover (Reads)
open R4Prefix (Ctx Path generated)
open R4Prefix.Ctx (Below)

variable {u v j r z : Nat} {f : Frame} {c s : Column} {w : List Letter} {h : Expr}

structure Base (f : Frame) (u : Nat) : Prop extends Donors f u where
  prior : Earlier f.b
  read : ∃ w, Reads u f.P w
  parent : f.p ≤ u
  positive : 0 < f.p

def LowStart (u a : Nat) (h : Expr) : Prop :=
  ∃ c cs, h.columns = c :: cs ∧ (c = two a a ∨
    ∃ es, c.entries = (a,.nil) :: es ∧ Below (u+1) es)

def BoundedOut (u j : Nat) (s : Column) (z : Nat) (y : Expr) : Prop :=
  ∃ c cs h es, y.columns = (pile u j).columns ++ c :: cs ∧
    c.entries = s.entries ++ (z,h) :: es ∧ Below (u+1) es ∧
    (s = bare (u+1) → LowStart u (addr u j) h)

theorem first_read (r : Reads u c w) (ne : c ≠ .nil) :
    ∃ a es, c.entries = (u,height u a) :: es ∧ Legal u a ∧ Below (u+1) es := by
  induction r with
  | nil => exact (ne rfl).elim
  | @add c w p a _ hp fst ok ih =>
    rw [Column.entries,LetterBridge.height_eq]
    by_cases eq : c = .nil
    · rw [fst eq,eq]
      exact ⟨a,[],rfl,ok,by simp [Below]⟩
    obtain ⟨l,es,e,hl,bd⟩ := ih eq
    rw [e,List.cons_append]
    refine ⟨_,_,rfl,hl,?_⟩
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact bd _ h
    · obtain rfl := List.mem_singleton.mp h; exact Nat.succ_lt_succ hp

theorem low_height {a : Letter} (ok : Legal z a) (le : z ≤ u) (j : Nat) :
    LowStart u (addr u j) (raise (z+1) (addr u j-(z+1)) (height z a)) := by
  have ge : z+1 ≤ addr u j := by unfold addr; omega
  rw [raise_height,bump,if_neg (lt_irrefl _),move_fixed ok,show z+(addr u j-(z+1)) = addr u j-1 by omega]
  let t := addr u j-1
  have eq : t+1 = addr u j := by unfold t; omega
  rw [LowStart,height_cols,← eq]
  cases a using WithBot.recBotCoe with
  | bot => exact ⟨_,[],rfl,.inr ⟨[],rfl,by simp [Below]⟩⟩
  | coe p =>
    change ∃ _ _, cols (addr u j-1) (atom (ofLex p).1 (ofLex p).2) = _ ∧ _
    rw [cols_atom,stack]
    cases (ofLex p).1 with
    | succ i => rw [List.replicate_succ,List.cons_append]; exact ⟨_,_,rfl,.inl rfl⟩
    | zero =>
      have h : (ofLex p).2 = ⊤ ∨ (ofLex p).2 < (z : Label) := ok
      rcases h with h | h
      · rw [h]; exact ⟨_,[],rfl,.inl rfl⟩
      · obtain ⟨x,he⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
        rw [← he] at h ⊢
        have lt : x < z := WithTop.coe_lt_coe.mp h
        exact ⟨_,[],rfl,.inr ⟨[(x+1,.nil)],rfl,by simp [Below]; omega⟩⟩

theorem high_below {l : List Entry} (h : Below (z+1) l) (hu : z ≤ u) (d : Nat) :
    Below (u+1) (l.map (fun e => (e.1,raise (z+1) d e.2))) := by
  intro e he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  exact (h _ hq).trans_le (Nat.succ_le_succ hu)

theorem bounded_earlier (a : Base f u) (hs : Shell u s) (hz : 0 < z) (hu : z < u) (j : Nat) :
    ∃ y, Raw.fs (f.put (ctrl u j s z)) 1 = some (f.put y) ∧ BoundedOut u j s z y := by
  obtain ⟨c,idx,hc⟩ := a.early _ hz hu
  obtain ⟨⟨_,rd⟩,ne⟩ := a.prior _ _ idx
  obtain ⟨l,es,e,ok,bd⟩ := first_read rd (ne hz)
  let h := ctrl u j s z
  have ix : (f.put h).columns[z]? = some c := by
    rw [Frame.put,Expr.columns,List.getElem?_append_left (by rw [a.len]; exact hu),idx]
  refine ⟨_,fs_loop a.len hs hu.le ix (retain_all hs hc _ _) (outer_after a.len hu h)
    (.inl (by simp)) 1,?_⟩
  unfold BoundedOut
  rw [TBMSY.Band.list_columns,loop]
  simp only [prepend,mark,reduceCtorEq,if_false,Nat.zero_mul,Nat.zero_add,Nat.one_mul,
    ← raised_entries,fixedCol,e,List.map_cons]
  exact ⟨_,_,_,_,rfl,entries _,high_below bd hu.le _,fun _ => low_height ok hu.le j⟩

theorem bounded_prefix (a : Base f u) (hs : Shell u s) (hp : First f.P u)
    (j : Nat) :
    ∃ y, Raw.fs (f.put (ctrl u j s u)) 2 = some (f.put y) ∧ BoundedOut u j s u y := by
  have len := a.len
  let h := ctrl u j s u
  let c := f.P.snoc f.p h
  have idx : (f.put h).columns[u]? = some c := by rw [← len]; exact List.getElem?_concat_length
  have aft : Expr.ofColumns ((f.put h).columns.drop (u+1)) = .nil := by
    rw [List.drop_eq_nil_of_le (by simp [Frame.put, Expr.columns, len])]; rfl
  have hc : First c u := hp.snoc _ _
  have live : c.entries ≠ [] := by simp [c,Column.entries]
  refine ⟨_,fs_loop len hs le_rfl idx (retain_all hs hc _ _) aft (.inr live) 2,?_⟩
  obtain ⟨_,rd⟩ := a.read
  have ne : f.P ≠ .nil := by intro he; rw [he] at hp; obtain ⟨_,_,eq,_⟩ := hp; contradiction
  obtain ⟨l,es,e,ok,bd⟩ := first_read rd ne
  unfold BoundedOut
  rw [TBMSY.Band.list_columns,loop]
  simp only [prepend,mark,if_true,Nat.zero_mul,Nat.zero_add,Nat.one_mul,← raised_entries,fixedCol,
    insertHigh,listed,show c = f.P.snoc f.p h from rfl,e,List.map_cons,List.cons_append]
  refine ⟨_,[],_,_,rfl,entries _,?_,fun _ => low_height ok le_rfl j⟩
  intro v hv
  rcases List.mem_append.mp hv with hv|hv
  · exact high_below bd le_rfl _ v hv
  · obtain rfl := List.mem_singleton.mp hv; exact Nat.lt_succ_of_le a.parent

theorem bounded_empty (len : f.b.columns.length = u) (hs : Shell u s) (hp : f.P = .nil)
    (par : f.p = u) (j : Nat) :
    ∃ y, Raw.fs (f.put (ctrl u j s u)) 2 = some (f.put y) ∧ BoundedOut u j s u y := by
  let h := ctrl u j s u
  let m := mark u j s u
  let fresh := prepend m .nil [(u,h)] 1 []
  let g := Expr.ofColumns ((raise (u+1) (addr u j-(u+1)) (pile u j)).columns ++ fresh)
  obtain ⟨y,step,e⟩ := self_empty_exact len hs hp par j
  refine ⟨y,step,_,[],g,[],e,entries _,by simp [Below],?_⟩
  intro he
  have inc : bump (u+1) (addr u j-(u+1)) (u+1) = addr u j := by
    rw [bump, if_neg (lt_irrefl _)]; unfold addr; omega
  unfold LowStart g
  rw [TBMSY.Band.list_columns, raised_columns, pile, TBMSY.Band.list_columns,stack]
  cases j with
  | zero =>
    have ins' : insertHigh (u+1) (2*(addr u 0-(u+1))) 1 [] [(u,h)] = [(u,.nil)] := by
      change [(u,replace _ _ [] 0 (ctrl u 0 s u))] = _
      rw [ctrl,replace]; rfl
    simp only [List.replicate_zero, List.map_nil, List.nil_append, fresh,prepend,m,mark,
      if_true, Nat.one_mul, ins', he, bare, Column.entries,
      List.map_cons, List.cons_append,raised,inc,raise]
    exact ⟨_,[],rfl,.inr ⟨[(u,.nil)],rfl,by simp [Below]⟩⟩
  | succ j =>
    rw [List.replicate_succ,List.map_cons,List.cons_append]
    exact ⟨_,_,rfl,.inl (by simp [two,bare,raiseColumn,raise,inc])⟩

theorem bounded_lower (a : Base f u) (hs : Shell u s) (hz : 0 < z) (hu : z ≤ u) (j : Nat) :
    ∃ y, Raw.fs (f.put (ctrl u j s z)) (if z = u then 2 else 1) = some (f.put y) ∧
      BoundedOut u j s z y := by
  rcases hu.eq_or_lt with rfl | lt
  · rw [if_pos rfl]
    rcases a.last with ⟨hp,par⟩|hp
    · exact bounded_empty a.len hs hp par j
    · exact bounded_prefix a hs hp j
  · rw [if_neg lt.ne]; exact bounded_earlier a hs hz lt j

#print axioms bounded_lower
end R4Lower
