import R5HighEmbedRead
import R5HighEventsCuts

/-! 实价的两个切口在 Grid.actual 中的表格位置及读表公式。 -/
set_option autoImplicit false
namespace R5HighEmbed
open OmegaY.PTO.Gap Thin Reduct HeadClock.OldDef Function
open Aux (Keys)
open R5HighAux.Old
open R5HighEvents R5HighPay
noncomputable section
variable {K n r : ℕ} {B : Base}

def source (q : Fee K n B) : Time K B :=
  Sum.elim (Grid.bare K B) (fun p => (ofLex p).2) (ofLex q)

def table (q : Fee K n B) : Fin (n+6) :=
  Sum.elim (fun _ => 1) (fun p => R5HighUp.priceIndex (ofLex p).1) (ofLex q)

variable {live : Price B.H (n+1) K → Prop} {q : Fee K n B}

theorem position (a : (Grid.actual live).active q) (b : Bool) :
    ((Grid.actual live).cut a b).val =
      toLex (table q,encode B K (toLex (source q,b))) := by
  obtain ⟨i|p,rfl⟩ := toLex.surjective q <;> rfl

def atEvent (T : Oracle K (n+6) B) (e : (Grid.actual live).E) (x : Obj B) : Prop :=
  T (ofLex e.val).1 (ofLex e.val).2 x

theorem event_read (a : (Grid.actual live).active q) (b : Bool)
    (T : Oracle K (n+6) B) {s : Env B} {u : Keys K ℕ} (l : digits B (source q) = s ∘ u)
    (x : ℕ) : (read (table q) u b x).eval T s ↔ atEvent T ((Grid.actual live).cut a b) (s x) := by
  rw [read_eval _ b _ _ l,atEvent,position]
  rfl

theorem event_bound {X : Type} {Γ : Set (X → B.U)} {T : Obj B → Oracle K (n+6) B}
    (h : Stored B T) (b : Bool) {q : X → Fee K n B}
    (a : ∀ y, (Grid.actual live).active (q y)) (i : Fin (n+6)) (e : ∀ y, table (q y) = i)
    {x z : X → Obj B} (l : ∀ j, BoundedDef.Term Γ (fun y => (digits B (source (q y)) j).val))
    (p : BoundedDef.Term Γ (fun y => (x y).val))
    (w : BoundedDef.Term Γ (fun y => (z y).val)) :
    BoundedDef.Def B.V Γ (fun y => atEvent (T (z y)) ((Grid.actual live).cut (a y) b) (x y)) := by
  refine (read_bound h i b (t:=source ∘ q) (x:=x) (z:=z) l p w).congr ?_
  intro y
  rw [atEvent,position,e]
  rfl

/-- 仅需要语法容许读取的行号，语义上精确测试实事件严格先后。 -/
theorem event_earlier (a : (Grid.actual live).active q) (b : Bool)
    (T : Oracle K (n+6) B) {s : Env B} {u : Keys K ℕ} (l : digits B (source q) = s ∘ u)
    (x : ℕ) (e : (Grid.actual live).E) (j : Fin ((ofLex e.val).1.val+1))
    (f : R5HighAux.index (ofLex e.val).1 j = table q) :
    (read j u b x).eval (earlier T (ofLex e.val).1 (ofLex e.val).2) s ↔
      (Grid.actual live).cut a b < e ∧ atEvent T ((Grid.actual live).cut a b) (s x) := by
  rw [read_eval _ b _ _ l]
  change (R5HighAux.index (ofLex e.val).1 j = (ofLex e.val).1 →
    encode B K (toLex (source q,b)) < (ofLex e.val).2) ∧
    T (R5HighAux.index (ofLex e.val).1 j) _ _ ↔
    ((Grid.actual live).cut a b).val < e.val ∧ atEvent T _ _
  rw [atEvent,position,Prod.Lex.lt_iff,f,ofLex_toLex]
  refine and_congr ?_ Iff.rfl
  have le : table q ≤ (ofLex e.val).1 := by rw [← f]; exact Nat.le_of_lt_succ j.isLt
  constructor
  · intro h
    exact le.lt_or_eq.imp_right fun z => ⟨z,h z⟩
  rintro (lt|⟨_,h⟩) e'
  · exact (lt.ne e').elim
  exact h

theorem varying_bound {X : Type} {Γ : Set (X → B.U)} {T : Obj B → Oracle K (n+6) B}
    (h : Stored B T) (b : Bool) {q : X → Fee K n B}
    (a : ∀ y, (Grid.actual live).active (q y))
    (e : ∀ i, BoundedDef.Def B.V Γ (fun y => table (q y) = i))
    {x z : X → Obj B} (l : ∀ j, BoundedDef.Term Γ (fun y => (digits B (source (q y)) j).val))
    (p : BoundedDef.Term Γ (fun y => (x y).val))
    (w : BoundedDef.Term Γ (fun y => (z y).val)) :
    BoundedDef.Def B.V Γ (fun y => atEvent (T (z y)) ((Grid.actual live).cut (a y) b) (x y)) := by
  refine (BoundedDef.Def.any B.H.height (fun i =>
    (e i).and (read_bound h i b (t:=source ∘ q) (x:=x) (z:=z) l p w))).congr ?_
  intro y
  simp only [atEvent,position,ofLex_toLex,comp_apply,exists_eq_left']

/-- 纯空行单取末位的零基物理下标，其余位置由公式填旧零。 -/
def bareSlots (K k : ℕ) : Keys K ℕ := fun j => if j = Fin.last K then k.succ else 0

theorem bare_exists (K : ℕ) (i : Fin r) (k : ℕ) (b : Bool) (x : ℕ) :
    ∃ f : Code K r, ∀ {B : Base} (T : Oracle K r B) (s : Env B),
      f.eval T s ↔ ∃ j, num B j = s k ∧ T i (encode B K (toLex (Grid.bare K B j,b))) (s x) := by
  have a (j) : Term (Set.range slot) (slot j) := ⟨_,rfl⟩
  obtain ⟨p,h⟩ := pureCode K r (((zero_graph _).eq (a 0).graph).and (Def.isNum (a k.succ)))
  refine ⟨.ex (.both p (read i (bareSlots K k) b x.succ)),?_⟩
  intro B T s
  let z := HeadClock.obj B.H (HeadClock.zero B.H)
  change (∃ y, p.eval T (Hist.cons y s) ∧ (read i (bareSlots K k) b x.succ).eval T
    (Hist.cons y s)) ↔ _
  simp only [h]
  have eq (j) (e : num B j = s k) : digits B (Grid.bare K B j) = Hist.cons z s ∘ bareSlots K k := by
    funext l
    by_cases t : l = Fin.last K
    · simp only [digits,Grid.bare,comp_apply,bareSlots,ofLex_toLex,if_pos t]
      exact e
    simp only [digits,Grid.bare,comp_apply,bareSlots,ofLex_toLex,if_neg t]
    rfl
  constructor
  · rintro ⟨y,⟨e,j,l⟩,t⟩
    change z = y at e
    subst y
    exact ⟨j,l,(read_eval i b x.succ T (eq j l)).mp t⟩
  rintro ⟨j,l,t⟩
  exact ⟨z,⟨rfl,j,l⟩,(read_eval i b x.succ T (eq j l)).mpr t⟩

def bareRead (K : ℕ) (i : Fin r) (k : ℕ) (b : Bool) (x : ℕ) :=
  (bare_exists K i k b x).choose

theorem bare_eval (K : ℕ) (i : Fin r) {k : ℕ} (b : Bool) (x : ℕ) (T : Oracle K r B)
    {s : Env B} {j : Num B.V} (e : num B j = s k) :
    (bareRead K i k b x).eval T s ↔ T i (encode B K (toLex (Grid.bare K B j,b))) (s x) := by
  have inj : Injective (num B) := fun _ _ h => Subtype.ext (congrArg (fun y : Obj B => y.val) h)
  rw [bareRead,(bare_exists K i k b x).choose_spec,← e]
  simp only [inj.eq_iff,exists_eq_left]

theorem bare_event (b : Bool) (x : ℕ) (T : Oracle K (n+6) B)
    {k : ℕ} {s : Env B} {j : Num B.V} (e : num B j = s k)
    (a : (Grid.actual live).active (toLex (.inl j))) :
    (bareRead K 1 k b x).eval T s ↔ atEvent T ((Grid.actual live).cut a b) (s x) :=
  bare_eval K 1 b x T e

theorem solved_read (a : (Grid.actual live).active q) (b : Bool)
    {P : Tables K (n+6)} {T : Oracle K (n+6) B} {z : Obj B} (h : Solves P z T)
    {s : Env B} {u : Keys K ℕ} (l : digits B (source q) = s ∘ u) (x : ℕ) :
    (read (table q) u b x).eval T s ↔
      let v := (ofLex ((Grid.actual live).cut a b).val).2
      (P (table q)).eval (earlier T (table q) v) (inputs (digits B v) (s x) z) := by
  rw [read_eval _ b _ _ l,position]
  exact h _ _ _

end
end R5HighEmbed
