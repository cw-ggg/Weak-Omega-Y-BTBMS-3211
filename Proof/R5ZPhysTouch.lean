import R5ZPhysReduced

/-! 首次接触的严格前额。只在此前已经走完的实际列上记下无命中，
    记录被屏蔽的宿主号及真正达到过的最高额。 -/
set_option autoImplicit false
namespace R5Z.Phys.Protect
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT R5Z.Guard
variable {E : Forest} {c o : ColAddr} {g : Port} {m : Scope} {S : Stack} {B : List ℕ}
    {C : Column} {x i p q : ℕ} {R : Row Key} {W : List Key}

def Port.low (g : Port) := g.front ++ [g.lo]

theorem Port.lower_high (g : Port) : two < g.low := by
  rw [low,lo,floorLast]
  split
  · have pos : (Tree.empty : Key) < floorFee (degree g.upper - 1) g.x := by
      generalize degree g.upper - 1 = j
      cases j <;> rfl
    have upper (P : List Key) (b : Key) (gt : (Tree.empty : Key) < b) :
        two < P ++ [b] := by
      have bot (a : Key) : Tree.empty ≤ a := by
        cases a with
        | node C => cases C with
          | nil => exact le_rfl
          | cons _ _ => exact le_of_lt (by rfl)
      cases P with
      | nil => exact List.Lex.rel gt
      | cons a P =>
        rcases (bot a).eq_or_lt with e|e
        · apply List.cons_lt_cons_iff.mpr
          refine .inr ⟨e,?_⟩
          cases P with
          | nil => exact List.Lex.rel gt
          | cons a P =>
            rcases (bot a).eq_or_lt with u|u
            · exact List.cons_lt_cons_iff.mpr (.inr ⟨u,by cases P <;> exact List.Lex.nil⟩)
            exact List.Lex.rel u
        exact List.Lex.rel e
    exact upper _ _ pos
  exact g.high

def Contact (g : Port) (m : Scope) (R : Row Key) (i : ℕ) :=
  (∃ p, PhysBT.parent R i = some p ∧ m.live p = true) ∧ g.low ≤ due R i ∧ due R i ≤ g.s

def Excluded (g : Port) (m : Scope) (R : Row Key) := ∀ i, ¬ Contact g m R i

/-- 只记录早栈上的实际付款。若已达到下端且父有效，则该列被屏蔽或现已有效。 -/
structure Back (g : Port) (S : Stack) (m : Scope) (B : List ℕ) : Prop where
  len : S.length = m.z
  good : m.good g.x
  old : ∀ q < S.length, ∀ i p, PhysBT.parent (PhysBT.read S q) i = some p → p < q →
    m.live p = true → g.low ≤ due (PhysBT.read S q) i → q ∈ B ∨ m.live q = true

theorem Back.begin (l : S.length = g.x+1) : Back g S g.start [] := by
  refine ⟨l,g.first,?_⟩
  intro q t i p _ k live _
  simp only [Port.start,beq_iff_eq] at live;omega

theorem read_end (S : Stack) (C : Column) : PhysBT.read (S ++ [C]) S.length = priceRow S.length C := by
  rw [PhysBT.read,List.getElem?_append_right le_rfl,Nat.sub_self];rfl

theorem fires_of_contact (a : PhysBT.parent (priceRow m.z C) i = some p)
    (v : m.live p = true) (y : g.s < due (priceRow m.z C) i) : fires g m (tokens C) = true := by
  rw [PhysBT.parent,priceRow,List.getElem?_map] at a
  obtain ⟨d,w,rfl⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨b,r,rfl⟩ := Option.map_eq_some_iff.mp w
  refine fires_iff.mpr ⟨i,toLex b,by rw [tokens,List.getElem?_map,r];rfl,v,?_⟩
  have u : unpack (tokens C) = C := by simp [unpack,tokens,Function.comp_def]
  rw [u];exact y

theorem Back.enter (b : Back g S m B) (C : Column) : Back g (S ++ [C]) m.inner (S.length::B) := by
  refine ⟨by simp [Scope.inner,b.len],Scope.deeper b.good,?_⟩
  intro q l i p a k v t
  rw [List.length_append,List.length_singleton] at l
  rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|l
  · exact .inl List.mem_cons_self
  rw [PhysBT.read,List.getElem?_append_left l] at a t
  exact (b.old q l i p a k v t).imp_left (List.mem_cons_of_mem _)

theorem Back.after (b : Back g S m B) (d : Excluded g m (priceRow m.z C)) :
    Back g (S ++ [C]) (advance g m (tokens C)) B := by
  refine ⟨by simp [advance,b.len],advance_good b.good _,?_⟩
  intro q l i p a k v t
  rw [List.length_append,List.length_singleton] at l
  have e := b.len
  have old : m.live p = true := by simpa [advance,show p ≠ m.z by omega] using v
  rcases (Nat.le_of_lt_succ l).eq_or_lt with h|l
  · subst q
    rw [read_end,e] at a t
    have high : g.s < due (priceRow m.z C) i := lt_of_not_ge fun u => d i ⟨⟨p,a,old⟩,t,u⟩
    right
    simpa [advance,e] using fires_of_contact a old high
  rw [PhysBT.read,List.getElem?_append_left l] at a t
  simpa [advance,show q ≠ m.z by omega] using b.old q l i p a k old t

/-- 本次屏蔽的宿主在已入栈各列上只收到一裸或两裸。 -/
def Masks (S : Stack) (B : List ℕ) :=
  ∀ q < S.length, ∀ p ∈ B, p < q → HostShape p (S[q]?.getD [])

theorem high_back (n : Noninc W) (above : g.low ≤ W) (a : Back g S m B) (shape : Masks S B)
    (s : StackAt E c S) (v : CondV E) (t : GPath E c W q p) (live : m.live p = true)
    (off : q ∉ B) : m.live q = true := by
  induction t using Relation.ReflTransGen.head_induction_on with
  | refl => exact live
  | @head q z step _ ih =>
    obtain ⟨o,r,u⟩ := (read_edge _ _ _ _ _).mp step
    have lt := edge_lt v step
    have lim := (ColAddr.resolve_lt r).trans_eq s.len.symm
    rw [← s.earlier r,BT.g,rest,List.head?_drop] at u
    let i := pos (PhysBT.read S q) W
    have y : PhysBT.parent (PhysBT.read S q) i = some z := u
    obtain ⟨_,get,_⟩ := Option.map_eq_some_iff.mp u
    have hi : g.low < due (PhysBT.read S q) i := above.trans_lt ((cursor_spec _ _ n).2
      (by rw [keys_length];exact (List.getElem?_eq_some_iff.mp get).1))
    have unmasked : z ∉ B := fun member => (g.lower_high.trans hi).not_ge (host_due (shape q lim z member lt) y)
    exact (a.old q lim i z y lt (ih unmasked) hi.le).resolve_left off

theorem first_below (v : InL E) (s : StackAt E c S) (a : Back g S m B) (shape : Masks S B)
    (now : ∀ p ∈ B, HostShape p (raw E c)) (y : Contact g m (row E c) i)
    (earlier : ∀ j < i, ¬ Contact g m (row E c) j) : query E c i < g.low := by
  obtain ⟨⟨p,t,live⟩,_,u⟩ := y
  rw [parent_row] at t
  by_contra! above
  cases i with
  | zero => exact List.not_lt_nil _ (g.lower_high.trans_le above)
  | succ j =>
    have lt := (List.getElem?_eq_some_iff.mp t).1
    have h := List.getElem?_eq_getElem (Nat.lt_of_succ_lt lt)
    have path := v.2.2.2.1 c (mem_colAddrs_of_parents t) _ _ t
    rw [query_eq] at path
    have start : cutStart E c (j+1) = (parents E c)[j] := by simp [cutStart,h]
    change GPath E c (query E c (j+1)) (cutStart E c (j+1)) p at path
    rw [start] at path
    have k := (parent_row E c j).trans h
    have off : (parents E c)[j] ∉ B := fun m => (g.lower_high.trans_le above).not_ge (host_due (now _ m) k)
    have act := high_back (cutQuery_noninc _ _) above a shape s v.1 path live off
    exact earlier j (Nat.lt_succ_self _) ⟨⟨_,k,act⟩,above,(cutQuery_mono _ (Nat.le_succ _)).trans u⟩

end R5Z.Phys.Protect
