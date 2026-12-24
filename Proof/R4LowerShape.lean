import R4LowerPath

/-! Recover all donor hypotheses from ordinary shaped rows. -/
set_option autoImplicit false
namespace R4Lower
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second LetterHeight
open WeakE.Cover (Reads Shape)
open Relation

variable {u p k : Nat} {b : Expr} {c P : Column} {w : List Letter} {l m : Letter}

theorem starts_height (u : Nat) (a : Letter) : Starts (height u a) (u+1) := by
  rw [Starts,height_cols]
  cases a using WithBot.recBotCoe with
  | bot => exact ⟨_,[],.nil,[],rfl,rfl⟩
  | coe t =>
    change ∃ _ _ _ _, cols u (atom (ofLex t).1 (ofLex t).2) = _ ∧ _
    rw [cols_atom,stack]
    cases (ofLex t).1 with
    | zero => exact ⟨_,[],.nil,[(value u (ofLex t).2+1,.nil)],rfl,rfl⟩
    | succ i =>
      rw [List.replicate_succ,List.cons_append]
      exact ⟨_,_,.nil,[(u+1,.nil)],rfl,rfl⟩

theorem reads_first (h : Reads u c w) (ne : c ≠ .nil) : First c u := by
  induction h with
  | nil => exact (ne rfl).elim
  | @add c w p a _ _ fst _ ih =>
    by_cases eq : c = .nil
    · rw [fst eq,eq,LetterBridge.height_eq]
      exact ⟨_,[],rfl,starts_height _ _⟩
    · exact (ih eq).snoc _ _

theorem reads_zero (h : Reads 0 c w) : c = .nil := by
  cases h with
  | nil => rfl
  | add _ hp => exact (Nat.not_lt_zero _ hp).elim

/-- Assumptions on every earlier column. They do not constrain the new height. -/
def Earlier (b : Expr) := ∀ i c, b.columns[i]? = some c →
  (∃ w, Reads i c w) ∧ (0 < i → c ≠ .nil)

theorem donors (e : Earlier b) (len : b.columns.length = u) (hp : p < u)
    (hP : Reads u P w) (fst : P = .nil → p+1 = u) : Donors ⟨b,P,p+1⟩ u := by
  refine ⟨len,by omega,?_,?_,?_⟩
  · have lt : 0 < b.columns.length := by omega
    have eq := List.getElem?_eq_getElem lt
    obtain ⟨_,h⟩ := (e 0 _ eq).1
    exact eq.trans (congrArg some (reads_zero h))
  · intro i hi hu
    have lt : i < b.columns.length := by omega
    have eq := List.getElem?_eq_getElem lt
    obtain ⟨⟨_,h⟩,ne⟩ := e i _ eq
    exact ⟨_,eq,reads_first h (ne hi)⟩
  · by_cases eq : P = .nil
    · exact .inl ⟨eq,fst eq⟩
    · exact .inr (reads_first hP eq)

theorem earlier_of_shape
    {X : WeakE.Segment} (shape : Shape X) (eq : X.val = b.snoc c) :
    Earlier b := by
  intro i a ha
  apply shape
  rw [eq,Expr.columns,List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).choose,ha]

theorem last_reads {h : Expr} (read : Reads u (P.snoc (p+1) h) w) :
    p < u ∧ (∃ v, Reads u P v) ∧ (P = .nil → p+1 = u) := by
  cases read with
  | add prev parent fst => exact ⟨parent,⟨_,prev⟩,fst⟩

/-- §3 on an arbitrary shaped last column. The only path input is generic
right truncation below the given initial expression. -/
theorem split_shape
    {X : WeakE.Segment} (shape : Shape X) (len : b.columns.length = u)
    (eq : X.val = b.snoc (P.snoc (p+1) (height u l)))
    (cap : Cap ⟨b,P,p+1⟩ X.val) (hl : Legal u l) (hm : Legal u m) (lt : m < l) (hk : 0 < k) :
    TransGen Raw.Step (b.snoc (TBMS.Floor.refine P (p+1) (List.replicate k (height u m)))) X.val := by
  have idx : X.val.columns[u]? = some (P.snoc (p+1) (height u l)) := by
    rw [eq,Expr.columns,← len]; exact List.getElem?_concat_length
  obtain ⟨_,read⟩ := (shape _ _ idx).1
  obtain ⟨hp,⟨_,hP⟩,fst⟩ := last_reads read
  rw [eq] at cap ⊢
  exact split (donors (earlier_of_shape shape eq) len hp hP fst) cap hl hm lt hk

#print axioms donors
#print axioms split_shape
end R4Lower
