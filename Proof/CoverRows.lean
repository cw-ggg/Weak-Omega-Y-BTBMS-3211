import WeakWindow
import SourceEdges
import WordPrice
import OrdinalBridge.KMore.KTrim

/-! Ordinary outer rows, finite threshold paths and physical deletion. -/
set_option autoImplicit false
namespace WeakE.Cover
open OmegaY TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second

abbrev Key (D : Nat) := Keys.Key (D + 1) Nat
abbrev Letter := WithBot (Lex (Nat × WithTop Nat))
variable {D u p i j : Nat} {q r : Key D}

def code (q : Key D) : List Letter :=
  List.ofFn fun i : Fin (D + 1) => (↑(toLex (D - i.val, q i)) : Letter)

private theorem ofFn_lt {n : Nat} {f g : Fin n → Letter} (i : Fin n)
    (same : ∀ j, j < i → f j = g j) (lt : f i < g i) : List.ofFn f < List.ofFn g := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.cons_lt_cons_iff]
    cases i using Fin.cases with
    | zero => exact .inl lt
    | succ i => exact .inr ⟨same _ (Fin.succ_pos _), ih i (fun j hj => same _
        (Fin.succ_lt_succ_iff.mpr hj)) lt⟩

theorem code_strict : StrictMono (@code D) := by
  rintro a b ⟨i, h, l⟩
  refine ofFn_lt i (fun j hj => ?_) (WithBot.coe_lt_coe.mpr (Prod.Lex.right _ l))
  simp only [h j hj]

theorem code_desc (q : Key D) : WordPrice.Desc (code q) := by
  apply List.pairwise_ofFn.mpr
  intro a b lt
  exact (WithBot.coe_lt_coe.mpr (Prod.Lex.left _ _ (show D - b.val < D - a.val by omega))).le

/-- All indices in `code` and in paths are zero-based. The raw syntax is one-based. -/
def height (u : Nat) (a : Letter) : Expr :=
  Expr.ofColumns (WithBot.recBotCoe [bare (u+1)] (fun t =>
    List.replicate (ofLex t).1 (two (u+1) (u+1)) ++
      [two (u+1) ((ofLex t).2.untopD u + 1)]) a)

theorem height_pos (u : Nat) (t : Lex (Nat × WithTop Nat)) :
    height u ↑t = (Expr.ofColumns (List.replicate (ofLex t).1 (two (u+1) (u+1)))).snoc
      (two (u+1) ((ofLex t).2.untopD u + 1)) := by
  unfold height Expr.ofColumns
  change List.foldl _ _ (_ ++ [_]) = _
  rw [List.foldl_append]
  rfl

def Valid (u : Nat) (a : Letter) : Prop :=
  WithBot.recBotCoe True (fun t => (ofLex t).2 = ⊤ ∨ (ofLex t).2 < (u : WithTop Nat)) a

inductive Reads (u : Nat) : Column → List Letter → Prop
  | nil : Reads u .nil []
  | add {c w p a} (prev : Reads u c w) (parent : p < u) (first : c = .nil → p+1 = u)
      (ok : Valid u a) : Reads u (c.snoc (p+1) (height u a)) (w ++ [a])

def Shape (x : Segment) : Prop := ∀ i c, x.val.columns[i]? = some c →
  (∃ w, Reads i c w) ∧ (0 < i → c ≠ .nil)

/-- A single physical head in an outer column, charged at its prefix boundary. -/
def Head (x : Segment) (i p : Nat) (price : List Letter) : Prop :=
  p < i ∧ ∃ c shell w a, x.val.columns[i]? = some c ∧ Reads i shell w ∧ Valid i a ∧
    (shell.snoc (p+1) (height i a)).entries <+: c.entries ∧ price ≤ WordPrice.ν (w ++ [a])

def Hop (x : Segment) (i p : Nat) (q : Key D) : Prop := Head x i p (code q)

inductive Reach (x : Segment) (q : Key D) : Nat → Nat → Prop
  | one {i p : Nat} (h : Hop x i p q) : Reach x q i p
  | cons {i j p : Nat} (h : Hop x i j q) (tail : Reach x q j p) : Reach x q i p

variable {x y : Segment}

theorem Reach.route (h : Reach x q i p) :
    Relation.TransGen (fun s t => Head x s t (code q)) i p := by
  induction h with
  | one h => exact .single h
  | cons h _ ih => exact .head h ih

theorem Hop.weaken (h : Hop x i p q) (le : r ≤ q) : Hop x i p r := by
  obtain ⟨l,c,s,w,a,e,d,v,f,b⟩ := h
  exact ⟨l,c,s,w,a,e,d,v,f,(code_strict.monotone le).trans b⟩

theorem Reach.weaken (h : Reach x q i p) (le : r ≤ q) : Reach x r i p := by
  induction h with
  | one h => exact .one (h.weaken le)
  | cons h _ ih => exact .cons (h.weaken le) ih

theorem Reach.lt (h : Reach x q i p) : p < i := by
  induction h with
  | one h => exact h.1
  | cons h _ ih => exact ih.trans h.1

theorem Hop.copy (h : Hop x i p q) (e : y.val.columns[i]? = x.val.columns[i]?) : Hop y i p q := by
  obtain ⟨l,c,s,w,a,b,d,v,f,t⟩ := h
  exact ⟨l,c,s,w,a,e.trans b,d,v,f,t⟩

theorem Reach.copy (h : Reach x q i p) (e : ∀ j, j ≤ i → y.val.columns[j]? = x.val.columns[j]?) :
    Reach y q i p := by
  induction h with
  | one h => exact .one (h.copy (e _ le_rfl))
  | cons h _ ih => exact .cons (h.copy (e _ le_rfl)) (ih fun j l => e j (l.trans h.1.le))

private theorem erase_stack (u n : Nat) :
    Trim.Cut (u+1) n (Expr.ofColumns (List.replicate n (two (u+1) (u+1)))) .nil := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    unfold Expr.ofColumns
    rw [List.replicate_succ', List.foldl_append]
    exact .step (.ordinary _ _ _ (by omega) (by omega) (.inl (by simp [bare]))) ih

private theorem erase_height {a : Letter} {b : Expr} {c : Column}
    (parent : p < b.columns.length) (ok : Valid b.columns.length a)
    (prev : Relation.ReflTransGen Raw.Step b (b.snoc c)) :
    Relation.ReflTransGen Raw.Step b (b.snoc (c.snoc (p+1) (height b.columns.length a))) := by
  have bareEnd (s : Column) : Trim.Erase 0 (Trim.put b s (p+1) .nil) b :=
    .ordinary _ _ _ (by omega) (by omega) (.inr (by omega))
  cases a using WithBot.recBotCoe with
  | bot =>
    by_cases nc : c = .nil
    · subst c
      have strip := Trim.Erase.special (k := 0) b (p+1) .nil
      rw [Nat.zero_add] at strip
      exact walk_path ((Trim.Cut.one strip).add (.one (bareEnd _))).walk
    · apply prev.tail
      refine ⟨by simp, 0, ?_⟩
      change run 0 (b.snoc (c.snoc (p+1) (.snoc .nil (bare (b.columns.length+1))))) 0 = _
      simp [run, locate, bare, nc, TBMS.Floor.refine]
  | coe t =>
    let u := b.columns.length
    let z := (ofLex t).2
    have hz : z.untopD u ≤ u := by
      cases h : z using WithTop.recTopCoe with
      | top => simp
      | coe v =>
        change z = ⊤ ∨ z < (u : WithTop Nat) at ok
        rw [h] at ok
        rw [WithTop.untopD_coe]
        exact (WithTop.coe_lt_coe.mp (ok.resolve_left WithTop.coe_ne_top)).le
    unfold z at hz
    have s : Trim.Cut (u+1) ((ofLex t).1 + 1) (height u ↑t) .nil := by
      rw [height_pos]
      exact .step (.ordinary _ _ _ (by omega) (by omega) (.inl (by simp [bare]))) (erase_stack _ _)
    have s' : Trim.Cut (0 + b.columns.length + 1) ((ofLex t).1 + 1) (height u ↑t) .nil := by
      rw [Nat.zero_add]; exact s
    exact walk_path (((s'.inside b c (p+1)).add (.one (bareEnd _))).walk)

private theorem erase_column {b : Expr} {c : Column} {w : List Letter}
    (h : Reads b.columns.length c w) : Relation.ReflTransGen Raw.Step b (b.snoc c) := by
  induction h with
  | nil => exact .single ⟨by simp, 0, by rw [Raw.fs, run]⟩
  | add _ hp _ ok ih => exact erase_height hp ok ih

/-- The ordinary prefix is itself generated. Every erasure above uses index zero. -/
theorem delete (shape : Shape x) (ne : 0 < x.val.columns.length) :
    ∃ y, prior y x ∧ Shape y ∧ y.val.columns.length = x.val.columns.length - 1 ∧
      ∀ j, j < y.val.columns.length → y.val.columns[j]? = x.val.columns[j]? := by
  obtain ⟨v, gen, below⟩ := x
  cases v with
  | nil => exact absurd ne (Nat.lt_irrefl 0)
  | snoc b c =>
    have read : ∃ w, Reads b.columns.length c w := (shape _ c List.getElem?_concat_length).1
    obtain ⟨w, hw⟩ := read
    obtain ⟨n,h⟩ := gen
    have lt := prefix_lt_snoc b c
    have le : ExprLt b E := by
      rcases below with h' | h'
      · exact _root_.trans lt h'
      · exact h' ▸ lt
    refine ⟨⟨b, ⟨n, (erase_column hw).trans h⟩, .inl le⟩, lt, ?_, ?_, ?_⟩
    · intro j d eq
      change b.columns[j]? = some d at eq
      exact shape j d ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp eq).choose).trans eq)
    · simp [Expr.columns]
    · intro j hj
      exact (List.getElem?_append_left hj).symm

#print axioms code_strict
#print axioms height_pos
#print axioms code_desc
#print axioms Reach.route
#print axioms Reach.weaken
#print axioms Reach.copy
#print axioms delete
end WeakE.Cover
