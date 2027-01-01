import R5ZFeeChain
import R5ZOYPrivate
/-! §7.1 私片计价。保留每棵重树低片的普通尾及纯普通片的全部幂指数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Z.Fee.Pieces
open OY
noncomputable section
scoped instance listBot {α : Type} : Bot (List α) := ⟨[]⟩
scoped instance listOrderBot {α : Type} [LinearOrder α] : OrderBot (List α) :=
  ⟨fun _ => Projection.nilLe _⟩

/-- γ 为同名头的内容，β 为树内低片，ν 为普通尾，在同一序表上解释。 -/
abbrev Tip (γ : Type) := Lex (ℕ × γ)
abbrev Tree (γ β : Type) := Private.Tree (Tip γ) β
abbrev Heavy (γ β ν : Type) := Lex (Tree γ β × Lex (List (Tree γ β) × ν))
abbrev Billed (γ β ν : Type) := Lex (Private.Price (Tip γ) β × ν)
abbrev Material (γ β ν : Type) := Lex (List (Heavy γ β ν) × List ν)
abbrev Packet (γ β ν : Type) := Lex (List (Billed γ β ν) × List ν)
variable {γ β ν : Type} [LinearOrder γ] [LinearOrder β] [OrderBot β] [LinearOrder ν]
  {a b : Heavy γ β ν} {V W : List (Heavy γ β ν)} {s t : Material γ β ν}

def head (a : Heavy γ β ν) := (ofLex a).1
def rest (a : Heavy γ β ν) := (ofLex (ofLex a).2).1
def ordinary (a : Heavy γ β ν) := (ofLex (ofLex a).2).2

def legal (a : Heavy γ β ν) := Desc (head a :: rest a)

def wrap (a : Heavy γ β ν) : Billed γ β ν :=
  toLex (Private.bill (head a) (rest a),ordinary a)

omit [LinearOrder ν] in
/-- 反拆第一棵只需同片的降序性，普通尾在重写中原样保留。 -/
theorem unbill (h : legal a) :
    let w := (ofLex (wrap a)).1
    Private.contract (ofLex w).1 (ofLex w).2 = head a :: rest a := Private.contract_bill h

theorem wrap_lt (h : legal a) (e : a < b) : wrap a < wrap b := by
  have c : head a < head b ∨ head a = head b ∧
      (rest a < rest b ∨ rest a = rest b ∧ ordinary a < ordinary b) := by
    rw [Prod.Lex.lt_iff] at e
    exact e.imp_right fun t => ⟨t.1,Prod.Lex.lt_iff.mp t.2⟩
  apply Prod.Lex.lt_iff.mpr
  change Private.bill (head a) (rest a) < Private.bill (head b) (rest b) ∨
    Private.bill (head a) (rest a) = Private.bill (head b) (rest b) ∧ ordinary a < ordinary b
  rcases c with x|⟨y,z|⟨z,u⟩⟩
  · left
    rw [Private.bill,Private.bill,Prod.Lex.lt_iff]
    rcases Prod.Lex.lt_iff.mp x with r|⟨r,v⟩
    · exact .inl r
    refine .inr ⟨r,?_⟩
    have nz : (ofLex (head b)).2 ≠ ⊥ := (bot_le.trans_lt v).ne'
    simp only [ofLex_toLex,if_neg nz]
    split
    · cases u : rest a with
      | nil => exact List.Lex.nil
      | cons v V =>
        have f : v ∈ rest a := by rw [u];exact List.mem_cons_self
        exact List.Lex.rel ((Desc.le h f).trans_lt x)
    exact List.Lex.rel x
  · left
    rw [y,Private.bill,Private.bill,Prod.Lex.lt_iff]
    refine .inr ⟨rfl,?_⟩
    simp only [ofLex_toLex]
    split
    · exact z
    exact List.Lex.cons z
  right;exact ⟨by rw [y,z],u⟩

theorem wrap_many (h : ∀ a ∈ V, legal a) (e : V < W) : V.map wrap < W.map wrap := by
  induction V generalizing W with
  | nil => cases W with
    | nil => exact (lt_irrefl _ e).elim
    | cons => exact List.Lex.nil
  | cons a V ih =>
    cases W with
    | nil => exact (List.not_lt_nil _ e).elim
    | cons b W =>
      rcases List.cons_lt_cons_iff.mp e with t|⟨rfl,t⟩
      · exact List.Lex.rel (wrap_lt (h _ List.mem_cons_self) t)
      exact List.Lex.cons (ih (fun _ u => h _ (List.mem_cons_of_mem _ u)) t)

def Legal (s : Material γ β ν) := ∀ a ∈ (ofLex s).1, legal a

variable [OrderBot ν]

def bill (s : Material γ β ν) : Packet γ β ν :=
  toLex ((ofLex s).1.map wrap, if (ofLex s).1 = [] then credit [⊥] (ofLex s).2 else (ofLex s).2)

omit [LinearOrder γ] in
/-- 无重树时最左的单位由第一枚正指数吸收，有限时保留。 -/
theorem ordinary_bill (v : List ν) :
    bill (toLex ([], v) : Material γ β ν) = toLex ([], credit [⊥] v) := by
  simp [bill]

theorem bill_strict (h : Legal s) (e : s < t) : bill s < bill t := by
  rw [Prod.Lex.lt_iff] at e ⊢
  rcases e with x|⟨x,y⟩
  · exact .inl (wrap_many h x)
  simp only [bill,ofLex_toLex,x]
  refine .inr ⟨trivial,?_⟩
  split
  · exact credit_strict _ y
  exact y

theorem bill_inj (h : Legal s) (g : Legal t) (e : bill s = bill t) : s = t :=
  le_antisymm (le_of_not_gt fun a => (bill_strict g a).ne e.symm)
    (le_of_not_gt fun a => (bill_strict h a).ne e)

theorem bill_pos (s : Material γ β ν) : ⊥ < bill s := by
  apply Prod.Lex.lt_iff.mpr
  rw [bill,ofLex_toLex]
  cases e : (ofLex s).1 with
  | nil =>
    right;refine ⟨rfl,?_⟩
    rw [if_pos rfl]
    have u := (credit_strict [⊥]).monotone (Projection.nilLe (ofLex s).2)
    rw [credit_nil] at u
    exact (List.nil_lt_cons _ _).trans_le u
  | cons => exact .inl List.Lex.nil

variable [OrderBot γ]

def high (i : ℕ) : Packet γ β ν :=
  toLex ([toLex (toLex (toLex (2*i,⊥),⊥),⊥)],⊥)

omit [OrderBot β] in
theorem high_pos (i : ℕ) : ⊥ < high (γ:=γ) (β:=β) (ν:=ν) i :=
  Prod.Lex.lt_iff.mpr (.inl List.Lex.nil)

omit [OrderBot β] in
theorem high_mono : StrictMono (high (γ:=γ) (β:=β) (ν:=ν)) := by
  intro i j e
  have h : (toLex (2*i,⊥) : Tip γ) < toLex (2*j,⊥) := Prod.Lex.lt_iff.mpr (.inl
    (show 2*i < 2*j by omega))
  exact Prod.Lex.lt_iff.mpr (.inl (List.Lex.rel
    (Prod.Lex.lt_iff.mpr (.inl (Prod.Lex.lt_iff.mpr (.inl h))))))

theorem from_low {U V : Type} [LinearOrder U] [LinearOrder V] [OrderBot V]
    {x : U} {y : Lex (U × V)} : toLex (x,⊥) ≤ y ↔ x ≤ (ofLex y).1 := by
  rw [Prod.Lex.le_iff]
  exact ⟨fun t => t.elim le_of_lt (fun p => p.1.le),
    fun t => t.eq_or_lt.elim (fun e => .inr ⟨e,bot_le⟩) Or.inl⟩

theorem from_single {U : Type} [LinearOrder U] {x y : U} {L : List U} :
    [x] ≤ y::L ↔ x ≤ y := by
  rw [consLe]
  exact ⟨fun t => t.elim le_of_lt (fun p => p.1.le),
    fun t => t.eq_or_lt.elim (fun e => .inr ⟨e,Projection.nilLe _⟩) Or.inl⟩

/-- 第一棵的真实次行名足以判定私价是否达到某个本名。 -/
theorem touches {i : ℕ} : high i ≤ bill s ↔
    ∃ a V, (ofLex s).1 = a :: V ∧ 2*i ≤ (ofLex (ofLex (head a)).1).1 := by
  unfold high
  rw [from_low,bill,ofLex_toLex]
  cases e : (ofLex s).1 with
  | nil => simp
  | cons a V =>
    rw [List.map_cons,from_single,from_low,from_low,from_low]
    simp [wrap,Private.bill]

/-- 与 graded_letters.price 相同，用首部的空双裸给出名界。 -/
def sheet (plus : ℕ → Prop) (actual : ℕ → Material γ β ν) : Sheet (Packet γ β ν) :=
  ⟨high,high_pos,high_mono,plus,fun f => bill (actual f)⟩

end
end R5Z.Fee.Pieces
