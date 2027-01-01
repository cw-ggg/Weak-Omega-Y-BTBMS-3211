import R5ZChainLeafCap

/-! 在 χ 所指紧前列实行原生底切。后缀供体可以保留任意多的额外头。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY.Payment
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5WReselectReview (Cut)
open R5PointAnchor (code child Live)
open R5TriProbe (R)
open Ordinal
noncomputable section
variable {x y z t : Cut} {b : Expr} {c : Column} {g i j : ℕ}

def chunk (i g : ℕ) (x : Cut) := (Cap.pair i g).snoc i (Height.J (i+1) x)

def bill (b : Expr) (g : ℕ) (x : Cut) :=
  b.snoc ((chunk b.columns.length g x).snoc b.columns.length .nil)

theorem shifted (h : g+1 < i) (x : Cut) (j : ℕ) :
    raiseColumn i j (chunk i g x) = chunk (i+j) g x := by
  have e : Cap.price i g = .snoc .nil ((R5PointAnchor.bare (i+1)).snoc (g+1) .nil) := rfl
  have m : Cap.price (i+j) g = .snoc .nil ((R5PointAnchor.bare (i+j+1)).snoc (g+1) .nil) := rfl
  simp [chunk,Cap.pair,e,m,raiseColumn,raise,R5PointAnchor.bare,bump,h,
    Height.shift x j (Nat.le_succ i),show i+1+j = i+j+1 by omega]

def Ready (z : Cut) (b : Expr) (g : ℕ) (x : Cut) := ∃ c : Column,
    code z = b.snoc c ∧ (chunk b.columns.length g x).entries <+: c.entries

theorem prepare (d : Ready z b g x) (l : R y < R x) :
    ∃ t : Cut, code t = bill b g y ∧ R t < R z := by
  obtain ⟨a,f,h⟩ := d
  have m := R5PointAnchor.gen z;rw [f] at m
  have w : R4Prefix.Path (Height.put b (Cap.pair b.columns.length g) b.columns.length x) (code z) := by
    rw [f];exact R4Prefix.heads m (by simp) h
  obtain ⟨v,r,s⟩ := R5PointAnchor.of_path w
  obtain ⟨u,a',q⟩ := Height.supply r l 1
  change code u = b.snoc ((chunk b.columns.length g y).snoc b.columns.length (Height.J (b.columns.length+1) y)) at a'
  have m' := R5PointAnchor.gen u;rw [a'] at m'
  have p : R4Prefix.Path (bill b g y) (code u) := by
    rw [a'];exact R4Prefix.head_bare m' (List.prefix_refl _)
  obtain ⟨t,k,o⟩ := R5PointAnchor.of_path p
  exact ⟨t,k,o.trans_lt (q.trans_le s)⟩

def unit (i : ℕ) (c : Column) (es : List Entry) (j : ℕ) := Column.ofEntries
  ((raiseColumn i j c).entries ++ es.map (fun a => (a.1,raise i (j+1) a.2)))

theorem chain (c : Column) (es : List Entry) (i j n : ℕ) :
    loop ⟨i,i+1,c,0,false⟩ (.snoc .nil (c.snoc i .nil)) es j n =
      (List.range' j n).map (unit i c es) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [loop,ih,List.range'_succ,List.map_cons]
    simp [prepend,replace,unit,raise,Expr.columns,TBMSY.Band.list_columns,raised_entries]

def extra (b : Expr) (c : Column) :=
  retain b.columns.length 1 (b.columns[b.columns.length-1]?.getD .nil).entries c.entries

theorem cut (p : 0 < b.columns.length) (c : Column) (n : ℕ) :
    Raw.fs (b.snoc (c.snoc b.columns.length .nil)) n = some (Expr.ofColumns
      (b.columns ++ (List.range n).map (unit b.columns.length c (extra b c)))) := by
  let i := b.columns.length
  let a := c.snoc i .nil
  have ok : ¬(i ≤ 0 ∨ 0+(b.snoc a).columns.length < i ∨ i+1 ≤ i) := by
    rw [Expr.columns,List.length_append];unfold i;omega
  have src : Expr.ofColumns ((b.snoc a).columns.drop i) = Expr.nil.snoc a := by
    apply Scope.cols_inj; rw [TBMSY.Band.list_columns,Expr.columns,List.drop_left];rfl
  have z : (b.snoc a).columns[i-1]? = b.columns[i-1]? := by
    rw [Expr.columns,List.getElem?_append_left (by unfold i;omega)]
  rw [Raw.fs,run,Nat.zero_add,locate]
  change splice 0 (b.snoc a) ⟨i,i+1,c,0,false⟩ n = _
  simp only [splice,ok,ite_false,Nat.sub_zero,Nat.add_sub_cancel_left,z,src]
  rw [if_neg (by simp),replace,fixed0,List.range_eq_range']
  exact congrArg (fun l => some (Expr.ofColumns (b.columns ++ l))) (chain c (extra b c) i 0 n)

def Spent (z : Cut) (b : Expr) (g : ℕ) (x : Cut) (n : ℕ) :=
  ∃ cs : List Column, code z = Expr.ofColumns (b.columns ++ cs) ∧ cs.length = n ∧
    ∀ j, j < n → ∃ c, cs[j]? = some c ∧ (chunk (b.columns.length+j) g x).entries <+: c.entries

theorem pay (d : Ready z b g x) (h : g+1 < b.columns.length) (l : R y < R x) (n : ℕ) :
    ∃ t : Cut, R t < R z ∧ Spent t b g y (n+1) := by
  obtain ⟨u,e,k⟩ := prepare d l
  let a := chunk b.columns.length g y
  let f := unit b.columns.length a (extra b a)
  have q : code (child u (n+1)) = Expr.ofColumns (b.columns ++ (List.range (n+1)).map f) := by
    apply R5PointAnchor.next_code;rw [e,bill];exact cut (by omega) _ _
  refine ⟨_,(R5PointAnchor.smaller (x:=u) (by simp [e,bill]) (n+1)).trans k,_,q,by simp,?_⟩
  intro j w
  refine ⟨f j,?_,?_⟩
  · rw [List.getElem?_map,List.getElem?_eq_getElem (by rw [List.length_range];exact w),List.getElem_range];rfl
  unfold f unit a;rw [TBMS.Geometry.entries_of_list,shifted h]
  exact List.prefix_append _ _

theorem restart {n : ℕ} (p : Spent z b g x (n+1)) : ∃ a,
    Ready z a g x ∧ a.columns.length = b.columns.length+n ∧ b.columns <+: a.columns := by
  obtain ⟨cs,w,l,k⟩ := p
  obtain ⟨v,f,o⟩ := k n (Nat.lt_succ_self _)
  obtain ⟨u,e⟩ := List.getElem?_eq_some_iff.mp f
  have q : cs = cs.take n ++ [v] := by
    rw [← e,← List.take_succ_eq_append_getElem u,List.take_of_length_le l.le]
  refine ⟨Expr.ofColumns (b.columns ++ cs.take n),⟨v,?_,by simpa [TBMSY.Band.list_columns,l] using o⟩,?_,?_⟩
  · apply Scope.cols_inj;rw [w,TBMSY.Band.list_columns,Expr.columns,TBMSY.Band.list_columns,List.append_assoc]
    exact congrArg (b.columns ++ ·) q
  · simp [TBMSY.Band.list_columns,l]
  rw [TBMSY.Band.list_columns];exact List.prefix_append _ _

theorem start {k : ℕ} (h : R x < R (child C k)) : ∃ t : Cut,
    R t < R (child C (k+4)) ∧ Ready t (Cap.prefixB (k+3)) (k+1) x := by
  have v := h.trans ((R5PointAnchor.increasing Cap.active) (by omega : k < k+3))
  obtain ⟨t,e,r⟩ := Cap.initialized (Nat.succ_pos k) (by omega : k+1 < k+3) v 0
  rw [Height.one,Height.put,Cap.size] at e
  refine ⟨t,r,_,e,?_⟩
  rw [Cap.size];exact List.prefix_refl _
end
end R5ZChain.HZY.Payment
