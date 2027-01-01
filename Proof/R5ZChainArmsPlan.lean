import R5ZChainArmsWeak

/-! 图中只写列号与价字。允许经中介、降价和选取较少的要求。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open TBMS.Native TBMSY.BTBMS.NER WeakE.Cover WeakE.Cover.Search
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY.Zero (Aligned Arms Paid)
open WeakE (Segment)

abbrev Graph := List Letter → ℕ → ℕ → Prop
variable {X Y : Segment} {i j x c p y n k : ℕ} {w v β δ : List Letter}
  {r s : Graph} {T : Table}

def Models (X : Segment) (r : Graph) := ∀ ⦃w i j⦄, r w i j → Route X w i j

inductive Next (r : Graph) (x c n : ℕ) (δ : List Letter) : Graph where
  | lift {i j k : ℕ} {w : List Letter} (b : k ≤ n) (l : i < x) (m : Small w j) (h : r w i j) :
      Next r x c n δ (raisePrice x c k w) (slide x c k i) (slide x c k j)
  | seam {j k : ℕ} {w : List Letter} (b : k < n) (ne : w ≠ []) (m : Small w j) (e : w ≤ δ) (h : r w x j) :
      Next r x c n δ (raisePrice x c k w) (x+k*(x-c)) (slide x c k j)
  | cheaper {w v : List Letter} {i j : ℕ} (h : Next r x c n δ w i j) (l : v ≤ w) : Next r x c n δ v i j
  | via {w : List Letter} {i k j : ℕ} (h : Next r x c n δ w i k) (d : Next r x c n δ w k j) : Next r x c n δ w i j

theorem models_next (h : Models X r) (e : Response X Y x c n δ) : Models Y (Next r x c n δ) := by
  intro w i j p
  induction p with
  | lift b l m u => exact e.carry b l m (h u)
  | seam b ne m l u => exact e.join b ne m l (h u)
  | cheaper _ l ih => exact weaken ih l
  | via _ _ ih ik => exact ih.trans ik

def Below (r s : Graph) := ∀ ⦃w i j⦄, r w i j → s w i j

def Trim (r : Graph) (x : ℕ) : Graph := fun w i j => i < x ∧ r w i j

/-- 每个请求只用上一步的列号和价字演算，无普通表、普通路径或秩参数。 -/
def Follow (F : Table → Graph → Prop) (T : Table) (r : Graph) : Prop :=
    Paid T ∨ ((∀ {x}, T.n = x+1 → 4 ≤ x → ∃ s, Below s (Trim r (x-2)) ∧ F (T.take x) s) ∧
    (∀ {x g a}, T.n = x+1 → ∀ q : T.Peak x g a, 4 ≤ a → ∀ n, ∃ β δ s,
      Budget (x-2) δ β ∧ r β (x-2) (a-2) ∧ Below s (Next r (x-2) (a-2) (n+1) δ) ∧
        F (term q (n+1)) s))

def Schedule (T : Table) (r : Graph) :=
  ∃ F : Table → Graph → Prop, F T r ∧ ∀ ⦃U s⦄, F U s → Follow F U s

theorem unfold_schedule (p : Schedule T r) : Follow Schedule T r := by
  obtain ⟨F,h,v⟩ := p
  rcases v h with q|⟨u,k⟩
  · exact .inl q
  right;constructor
  · intro x l a;obtain ⟨s,o,w⟩ := u l a;exact ⟨s,o,F,w,v⟩
  intro x g a l q t n
  obtain ⟨β,δ,s,b,d,y,w⟩ := k l q t n;exact ⟨β,δ,s,b,d,y,F,w,v⟩

def Feasible (T : Table) (b : Expr) := ¬ Paid T ∧ ∃ X : Segment, X.val = b ∧ Shape X ∧
  ∃ r, Models X r ∧ Schedule T r

theorem enter (p : Schedule T r) (s : Shape X) (w : Models X r) : Paid T ∨ Feasible T X.val := by
  by_cases h : Paid T
  · exact .inl h
  exact .inr ⟨h,X,rfl,s,r,w,p⟩

theorem suffix_cols (h : Response X Y x c n δ) :
    ∃ cs, cs.length = n*(x-c) ∧ Y.val = Expr.ofColumns (X.val.columns.take x ++ cs) := by
  have l := h.size
  have e : Y.val.columns.take x = X.val.columns.take x := by
    apply List.ext_getElem?
    intro i;rw [List.getElem?_take,List.getElem?_take];split
    · exact h.keep i (by omega)
    rfl
  refine ⟨Y.val.columns.drop x,by rw [List.length_drop];omega,?_⟩
  rw [← e,List.take_append_drop,KCheck.UnderK.Second.Trim.recover]
end R5ZChainArms
