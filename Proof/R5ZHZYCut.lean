import R5ZHZYCutAdvance

/-! 普通图接口的合取写法。 -/
set_option autoImplicit false
namespace R5ZHZYCut
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
variable {x c u p : ℕ} {E : Expr} {v : Word}

def Allowed (x : ℕ) (v : Word) := (∃ i q, q < x ∧ v = dyn i q) ∨ (∃ m r, 0 < m ∧ v = high m r)

theorem Allowed.key (h : Allowed x v) : Key x v := by
  rcases h with ⟨i,q,l,rfl⟩|h
  · exact .inl ⟨i,q,0,l,by simp⟩
  exact .inr h

def Rows (E : Expr) := ∀ u C, E.columns[u]? = some C →
  ∃ s, (Good u s ∧ Front u s) ∧ C = physical u s

def Edge (E : Expr) (v : Word) (u p : ℕ) := ∃ s,
  (Good u s ∧ Front u s) ∧ E.columns[u]? = some (physical u s) ∧ Hit s v p
abbrev Route (E : Expr) (v : Word) := Relation.ReflTransGen (Edge E v)

theorem rows_iff : Rows E ↔ Shape E := by
  constructor
  · intro h u C e
    obtain ⟨s,⟨ok,f⟩,t⟩ := h u C e
    exact ⟨s,⟨ok,f⟩,t⟩
  intro h u C e
  obtain ⟨s,⟨ok,f⟩,t⟩ := h u C e
  exact ⟨s,⟨ok,f⟩,t⟩

theorem route_iff : Route E v u p ↔ Path E v u p := by
  constructor <;> intro h <;> refine Relation.ReflTransGen.mono ?_ _ _ h <;>
    rintro i j ⟨s,⟨ok,f⟩,e,t⟩ <;> exact ⟨s,⟨ok,f⟩,e,t⟩

def CutLaw : Prop := ∀ {E : Expr} {x c n : ℕ} {β : Word}, Generated E → Rows E →
  E.columns.length = x+1 → c < x → Allowed x β → Route E β x c → 0 < n →
  ∃ F, Relation.TransGen Raw.Step F E ∧ Rows F ∧ F.columns.length = x+n*(x-c) ∧
    (∀ b, b ≤ n → ∀ u, u < x → ∀ w p, Route E w u p →
      Route F (rename x c b w) (slide x c b u) (slide x c b p)) ∧
    (∀ b, b < n → ∀ w, Allowed x w → w < β → ∀ p, Route E w x p →
      Route F (rename x c b w) (slide x c b x) (slide x c b p))

theorem law : CutLaw := by
  intro E x c n β g sh len left h path pos
  obtain ⟨F,r⟩ := cut g (rows_iff.mp sh) len left h.key (route_iff.mp path) pos
  exact ⟨F,r.down,rows_iff.mpr r.shape,r.len,
    fun b hb u hu v p l => route_iff.mpr (r.copy b hb u hu v p (route_iff.mp l)),
    fun b hb v key lt p l => route_iff.mpr (r.low b hb v key.key lt p (route_iff.mp l))⟩
end R5ZHZYCut
