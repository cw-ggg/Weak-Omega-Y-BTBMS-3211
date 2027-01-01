import R5ZRaiseHighYSplit
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZRaiseHighY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5ZRaisedY R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameYFull R5ZTreeY R5ZRaiseGridY R5ZRaisedInsideY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a l : ℕ} {f g : ℕ → ℕ}
variable {w z pre post tail : Word} {ds : Blocks} {book : Books}

structure Child (s : Expr) (j e : ℕ) : Prop where
  pos : 2 < j
  peak : (code s).Peak j second 1
  live : j < e
  hold : ∀ i, j < i → i < e → (code s).Touch j i
  free : (code s).Free j (e-j)
  local_ok : Failure.Local ((code s).take e) j
  root : ∀ i, ¬(code s).Over 2 (j-2) i

theorem Child.returned (h : Input s) (c : Child s j e) (l : j ≤ x) (u : x < e)
    (v : (code s) second 1 x) : (code s).Return j x := by
  rcases l.eq_or_lt with rfl|l
  · intro _ _ _;exact Iff.rfl
  obtain ⟨g,k⟩ := c.hold _ l u
  have up : ∀ ⦃f i⦄, (code s) f i j → (code s) f i x := by
    intro f i w
    rcases (minG w).eq_or_lt with rfl|a
    · exact Table.trans w k (minG k)
    have b := ((above_min h.strong.toThin w a).antisymm (c.peak.high w).1)
    subst f
    have : i = 1 := by
      have := (c.peak.high w).2 rfl
      by_contra n;exact gap.ne (h.strong.cross (by omega : i < 1) (by have := c.pos;omega : 1 ≤ j) w).1.symm
    subst i;exact v
  intro f i a;refine ⟨fun z => up z,?_⟩
  intro w;by_contra n
  obtain ⟨_,_,_,_,q,b⟩ := code_order _ l a w n
  exact b (up q)

theorem Child.low (h : Input s) (c : Child s j e) (l : j ≤ x) (u : x < e) :
    ¬(code s) second 2 x := by
  intro y
  have k := (c.returned h l u (Table.trans (slot_four h.strong h.first).1 y) c.pos).mpr y
  exact lt_irrefl _ (c.peak.above k (by decide))

theorem Child.no_root (h : Input s) (c : Child s j e) (y : (code s).Over 2 d i)
    (v : Shortest s d) (l : j ≤ 2+d) (u : 2+d < e) : False := by
  rcases l.eq_or_lt with l|l
  · exact c.root i (by rw [show j-2=d by omega];exact y)
  exact no_split le_rfl y v c.pos l (c.returned h l.le u
    ((R5Z.Thin.over_return y Nat.one_lt_two).mp (slot_four h.strong h.first).1))

theorem Child.out (c : Child s j e) (a : j ≤ b) (k : b < e) (l : e ≤ x) : ¬(code s).Touch b x := by
  rintro ⟨_,z⟩
  exact c.free a (by have := c.live;omega) (by have := c.live;omega) z

theorem Child.inside (c : Child s j e) (y : (code s).Over r d i) (a : j ≤ r) (l : r < e) :
    r = j ∧ e ≤ r+d := by
  have p := y.start;have q := y.width
  have last : e ≤ r+d := by
    by_contra! w
    rcases lt_or_ge (i+d) e with u|u
    · exact c.local_ok a (y.change ((take_same _ _).restrict u))
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ e)
    obtain ⟨_,m⟩ := c.hold x (by omega) (by omega)
    obtain ⟨X,f,eq,bad⟩ := y.failed
    have k := f.carry (by omega : x < i+1) m
    rw [push_right (by omega : r ≤ x)] at k
    have low : j ≤ push r d j := (pushMono r d).le_apply
    have up : push r d j < x+d := by unfold push;split <;> omega
    rcases u.eq_or_lt with u|u
    · obtain rfl := Nat.add_right_cancel u
      obtain ⟨_,_,b,g,v,_⟩ := bad.1 up k (fun z => c.out low up le_rfl (touch z))
      exact c.out (low.trans b.le) g le_rfl (touch v)
    exact c.out low up le_rfl (touch ((eq u).mp k))
  refine ⟨?_,last⟩
  rcases a.eq_or_lt with a|a
  · exact a.symm
  obtain ⟨_,z⟩ := c.hold r a l
  exact (c.out le_rfl c.live last (touch ((R5Z.Thin.over_return y a).mp z))).elim

/-- 根返回到差二孩子首位时，实词后缀至多是预测词后缀。 -/
theorem root_safe (h : Input s) (j₀ : 2 < j) (p : (code s).Peak j second 1)
    (l : s.val.drop j ≤ (s.val.drop 2).map (· + (num s.val j-4))) (i : ℕ) : ¬(code s).Over 2 (j-2) i := by
  intro y
  have j' := Nat.add_sub_of_le j₀.le
  have p' : (code s).Peak (2+(j-2)) second 1 := by rwa [j']
  obtain ⟨t,m,n⟩ := exact_image h h p'
  rw [j'] at n
  have r := p.bound;rw [code_n] at r
  have a : Prediction (code s) (code t) 2 (j-2) := by
    refine ⟨by omega,by rw [code_n,j'];exact r,?_,?_,by rw [code_n];exact m⟩
    · rw [code_n,code_n,len,n,List.length_append,List.length_take,List.length_map,List.length_drop]
      unfold len at r ⊢;omega
    rw [j']
    have k := h.body j₀ r
    have eq : s.val.drop 2 = 4 :: s.val.drop 3 := by
      rw [List.drop_eq_getElem_cons (j₀.trans r),←val_num (j₀.trans r),h.four]
    have pr : s.val.take (j+1) = s.val.take j ++ [num s.val j] := by
      rw [List.take_succ_eq_append_getElem r,←val_num r]
    have b := code_front (s:=t) (t:=s) (front:=s.val.take (j+1))
      (tail:=(s.val.drop 3).map (· + (num s.val j-4)))
      (by rw [n,eq,pr,List.append_assoc,List.map_cons,show 4+(num s.val j-4)=num s.val j by omega];rfl)
      (List.take_append_drop _ _).symm
    rwa [List.length_take,min_eq_left r] at b
  have bad := a.fails.mp ⟨_,y⟩
  rw [n] at bad
  conv at bad => rhs;rw [←List.take_append_drop j s.val]
  exact l.not_gt ((R5Z.Thin.lex_left _ _ _).mp bad)

theorem make_child (h : Input s) (j₀ : 2 < pre.length) (p : (code s).Peak pre.length second 1)
    (v : Internal w) (eq : s.val = pre ++ w.map (· + m) ++ tail) (stop : R5ZZoneYRun.Stop (4+m) tail)
    (small : w < s.val.drop 2) : Child s pre.length (pre ++ w.map (· + m)).length := by
  obtain ⟨sh,t,et,ok⟩ := v
  have input := input_raw et sh
  obtain ⟨z,rfl,a⟩ := sh
  let c := (4::z).map (· + m)
  let e := (pre ++ c).length
  change s.val = pre ++ c ++ tail at eq
  have e₀ : pre.length < e := by simp [e,c]
  have e₁ : e ≤ len s := by rw [len,eq];simp [e]
  have val : num s.val pre.length = 4+m := at_append (by rw [eq,List.append_assoc];rfl :
    s.val = pre ++ (4+m)::(z.map (· + m) ++ tail))
  have rise : Above (4+m) (z.map (· + m)) := by
    intro i l;obtain ⟨x,u,rfl⟩ := List.mem_map.mp l;exact Nat.add_lt_add_right (a _ u) _
  have digit (i) (l : pre.length < i) (k : i < e) : 4+m < num s.val i := by
    rw [eq,num,List.getElem?_append_left k,List.getElem?_append_right l.le,
      List.getElem?_eq_getElem (by unfold e at k;rw [List.length_append] at k;omega)]
    have q : i-pre.length = i-pre.length-1+1 := by omega
    exact rise _ (List.mem_of_getElem? (by
      have b := List.getElem?_eq_getElem (show i-pre.length < c.length by unfold e at k;rw [List.length_append] at k;omega)
      conv at b => lhs;rw [q]
      exact b))
  refine ⟨j₀,p,e₀,?_,?_,?_,root_safe h j₀ p ?_⟩
  · intro i l k;exact under_digits l (k.trans_le e₁) (fun x t b => by rw [val];exact digit x t (b.trans_lt k))
  · change (code s).Free pre.length (e-pre.length)
    intro g i x l k u b
    rw [Nat.add_sub_of_le e₀.le] at k u
    have high : 4+m ≤ num s.val i := l.eq_or_lt.elim (fun t => t ▸ val.ge) (fun t => (digit _ t k).le)
    have low := larger ((code_order _).interval (touch b) k u)
    cases tail with
    | nil => rw [len,eq,List.append_nil] at e₁;have := bound b;rw [code_n,len,eq,List.append_nil] at this;unfold e at u;omega
    | cons => rw [at_append eq] at low;have := stop _ rfl;omega
  · have j' := Nat.add_sub_of_le j₀.le
    have p' : (code s).Peak (2+(pre.length-2)) second 1 := by rwa [j']
    obtain ⟨u,l,k⟩ := exact_image input h p'
    rw [j',val,show 4+m-4=m by omega,et,List.drop_succ_cons,List.drop_succ_cons,List.drop_zero] at k
    rw [show s.val.take pre.length = pre by rw [eq,List.append_assoc,List.take_left]] at k
    have same : code u = (code s).take e := by
      rw [←code_take];apply congrArg code;apply Subtype.ext
      change _ = s.val.take (pre ++ c).length;rw [eq,List.take_left];exact k
    have bt := input.strong.wide
    rw [←same,←j']
    exact ok.copy (z:=len t-1) (by rw [Nat.sub_add_cancel (by omega : 1 ≤ len t)];exact l)
      (by rw [code_n,len,k,List.length_append,List.length_map];unfold len;rw [et];simp;omega)
  rw [val,show 4+m-4=m by omega]
  have high : Above (4+m) ((s.val.drop 3).map (· + m)) := by
    intro i k;obtain ⟨x,u,rfl⟩ := List.mem_map.mp k
    obtain ⟨q,l,g⟩ := List.mem_drop_iff_getElem.mp u
    rw [Nat.add_comm] at l;rw [←g,←val_num l];exact Nat.add_lt_add_right (h.body (by omega) l) m
  have eq' : s.val.drop 2 = 4 :: s.val.drop 3 := by
    have l := h.strong.wide
    rw [List.drop_eq_getElem_cons l,←val_num l,h.four]
  rw [eq'] at small ⊢
  have cmp := extend_lt (w:=[]) stop high ((R5Z.Thin.lex_shift m _ _).mpr (List.lex_cons_iff.mp small))
  rw [List.append_nil] at cmp
  conv => lhs;rw [eq,List.append_assoc,List.drop_left]
  exact (show c ++ tail < _ from List.Lex.cons cmp).le
end R5ZRaiseHighY
