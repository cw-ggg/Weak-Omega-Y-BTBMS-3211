import R5ZFirst
import R5ZChargeOrder
/-! §11.1 同一低片内，给定高叶首次截断由向左紧邻位置的重标确定。 -/
set_option autoImplicit false
namespace R5Z.Charge
variable {α : Type}

noncomputable def rename (f : ℕ → ℕ) : Layer α → Layer α :=
  Layer.rec (motive := fun _ => Layer α) Layer.low (fun h _ _ a b => .tree (f h) a b)

def mark (n : ℕ) (i : ℕ) : Bool := i == n+1
def retreat (n : ℕ) (i : ℕ) := if mark n i then n else i

theorem trace_tree (h : ℕ) (u v : Layer α) :
    trace (.tree h u v) = h :: (trace u ++ trace v) := rfl

theorem rename_tree (f : ℕ → ℕ) (h : ℕ) (u v : Layer α) :
    rename f (.tree h u v) = .tree (f h) (rename f u) (rename f v) := rfl

theorem untouched {n : ℕ} {t : Layer α} (p : trim (mark n) t = none) :
    rename (retreat n) t = t := by
  induction t with
  | low => rfl
  | tree h u v iu iv =>
    rw [trim_tree,trimStep.eq_def] at p
    split at p
    · contradiction
    next g =>
      split at p
      · contradiction
      next a =>
        have b := Option.map_eq_none_iff.mp p
        rw [rename_tree,iu a,iv b,retreat,if_neg g]

theorem reached {n : ℕ} {t w : Layer α} (p : trim (mark n) t = some w) :
    n ∈ trace (rename (retreat n) t) := by
  induction t generalizing w with
  | low => contradiction
  | tree h u v iu iv =>
    rw [trim_tree,trimStep.eq_def] at p
    rw [rename_tree,trace_tree]
    split at p
    · next g => rw [retreat,if_pos g];exact List.mem_cons_self
    split at p
    · next x e => exact List.mem_cons_of_mem _ (List.mem_append_left _ (iu e))
    obtain ⟨_,e,_⟩ := Option.map_eq_some_iff.mp p
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (iv e))

namespace Table
variable {T : Table α} {h k n : ℕ} {u v t w : Layer α}

theorem treeLex : T.Lex (.tree h u v) (.tree k t w) ↔
    h < k ∨ h = k ∧ (T.Lex u t ∨ u = t ∧ T.Lex v w) := by
  constructor
  · intro e
    cases e with
    | head e => exact .inl e
    | kids e => exact .inr ⟨rfl,.inl e⟩
    | rest e => exact .inr ⟨rfl,.inr ⟨rfl,e⟩⟩
  rintro (e|⟨rfl,e|⟨rfl,e⟩⟩)
  · exact .head e
  · exact .kids e
  exact .rest e

theorem not_emptyLex (T : Table α) (u : Layer α) : ¬ T.Lex u (.low []) := by
  intro e
  cases e with
  | low e => rw [T.zero] at e; exact e.not_ge bot_le

theorem left_gap (T : Table α) (b : Layer α) (a : n ∉ trace b)
    (p : trim (mark n) u = some w) : T.Lex b w ↔ T.Lex b (rename (retreat n) u) := by
  induction u generalizing b w with
  | low => contradiction
  | tree h u v iu iv =>
    rw [rename_tree,retreat]
    rw [trim_tree,trimStep.eq_def] at p
    cases b with
    | low =>
      split at p
      · cases p;exact iff_of_true .enter .enter
      split at p
      · cases p;exact iff_of_true .enter .enter
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp p
      exact iff_of_true .enter .enter
    | tree k s r =>
      rw [trace_tree] at a
      simp only [List.mem_cons,List.mem_append,not_or] at a
      split at p
      · next f =>
        cases p
        rw [if_pos f,treeLex,treeLex]
        have e : h = n+1 := eq_of_beq f
        have q : k ≠ n := Ne.symm a.1
        simp [not_emptyLex,q,e,show k < n+1 ↔ k < n by omega]
      next f =>
        rw [if_neg f]
        split at p
        · next x g =>
          cases p
          have q : s ≠ rename (retreat n) u := fun eq => a.2.1 (eq.symm ▸ reached g)
          simp [treeLex,not_emptyLex,q,iu s a.2.1 g]
        next g =>
          obtain ⟨x,e,rfl⟩ := Option.map_eq_some_iff.mp p
          rw [treeLex,treeLex,untouched g,iv r a.2.2 e]

/-- (11.2) 的两次检验。只要两个首截各有原像、像，且这两个检验对象
不占用预留的空位。重标在具体这对整片上存在就够。 -/
theorem transport {β : Type} {T' : Table β} {x x' : Layer α} {y y' : Layer β}
    (p : trim (mark n) x = some x') (q : trim (mark n) y = some y')
    (P : Layer α → Layer β → Prop)
    (lex : ∀ {a b c d}, P a b → P c d → (T.Lex a c ↔ T'.Lex b d))
    (renamed : P (rename (retreat n) x) (rename (retreat n) y))
    (u : Layer α) (v : Layer β) (pu : P u y') (pv : P x' v)
    (hu : n ∉ trace u) (hv : n ∉ trace v) (hx : n ∉ trace x') (hy : n ∉ trace y')
    (unique : Function.Injective T'.old) : v = y' := by
  have lx : T.Lex u x' ↔ T'.Lex y' v := lex pu pv
  have irr {γ : Type} (S : Table γ) (a : Layer γ) : ¬ S.Lex a a := by
    induction a with
    | low l => intro w; cases w with | low e => exact lt_irrefl _ e
    | tree h s r is ir => simp [treeLex,is,ir]
  have na : ¬ T'.Lex y' v := by
    intro r
    have e := (lex pu renamed).mp ((T.left_gap u hu p).mp (lx.mpr r))
    exact irr T' y' ((T'.left_gap y' hy q).mpr e)
  have nb : ¬ T'.Lex v y' := by
    intro r
    have e := (lex pv renamed).mpr ((T'.left_gap v hv q).mp r)
    exact irr T x' ((T.left_gap x' hx p).mpr e)
  exact ((total unique v y').resolve_left nb).resolve_right na

end Table
end R5Z.Charge
