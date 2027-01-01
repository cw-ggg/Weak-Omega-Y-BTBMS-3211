import R5ZCantorQueryRun
/-! Finite hypotheses about a single supplied letter or a pair, before any word is decoded. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Cantor.Queries
open Ordinal hiding zero
open scoped Ordinal
variable {α β : Type} {q : Queries α} {r : Queries β} {N : Names α} {M : Names β}
variable {f : α → Option β} {ds es : List α} {g : BlockMap α β}

structure On (N : Names α) (M : Names β) (f : α → Option β) (xs : List α) : Prop where
  values : ∀ x ∈ xs, Fixed N x ∧ ∃ y, f x = some y ∧ Fixed M y
  lt : ∀ x ∈ xs, ∀ y ∈ xs, N.score x < N.score y →
    ∀ a b, f x = some a → f y = some b → M.score a < M.score b

theorem On.sub (h : On N M f ds) (b : es ⊆ ds) : On N M f es :=
  ⟨fun _ k => h.values _ (b k),fun _ k _ l => h.lt _ (b k) _ (b l)⟩

variable [LinearOrder α] [LinearOrder β]
variable {S : α → Prop} {T : β → Prop} {read : List α → α} {load : List β → β}

structure BlockLaw (q : Queries α) (N : Names α) (S : α → Prop)
    (r : Queries β) (M : Names β) (T : β → Prop) (g : BlockMap α β) : Prop where
  valid : ∀ d, S d → ∀ f, On N M f (q.support d) →
    ∃ b, q.applyBlock g f d = some b ∧ T b ∧
      ∀ y ∈ r.support b, ∃ x ∈ q.support d, f x = some y
  lt : ∀ d e, S d → S e → d < e → ∀ f, On N M f (q.support d ++ q.support e) →
    ∀ a b, q.applyBlock g f d = some a → q.applyBlock g f e = some b → a < b

structure Earlier (N : Names α) (M : Names β) (f : α → Option β) (u : α) : Prop where
  values : ∀ x, Fixed N x → N.score x < N.score u → ∃ y, f x = some y ∧ Fixed M y
  lt : ∀ x y, Fixed N x → Fixed N y → N.score x < N.score y → N.score y < N.score u →
    ∀ a b, f x = some a → f y = some b → M.score a < M.score b

variable {x u : α} {d : α} {a b : β}

omit [LinearOrder α] [LinearOrder β] in
theorem Earlier.on (h : Earlier N M f u)
    (v : ∀ y ∈ ds, Fixed N y ∧ N.score y < N.score u) : On N M f ds := by
  refine ⟨fun y l => ⟨(v _ l).1,h.values y (v _ l).1 (v _ l).2⟩,?_⟩
  intro y l z m e
  exact h.lt y z (v _ l).1 (v _ m).1 e (v _ m).2

omit [LinearOrder α] in
theorem support_below (k : q.Step N) (h : Fixed N x) (l : N.score x ≤ N.score u)
    (m : d ∈ q.blocks x) : ∀ y ∈ q.support d, Fixed N y ∧ N.score y < N.score u := by
  intro y n
  obtain ⟨v,r,_⟩ := k h d m y n
  exact ⟨v,r.trans_le l⟩

theorem strict_list {as bs : List β} {k : α → Option β} (h : ds < es)
    (p : ds.mapM k = some as) (s : es.mapM k = some bs)
    (mon : ∀ d ∈ ds, ∀ e ∈ es, d < e → ∀ x y, k d = some x → k e = some y → x < y) :
    as < bs := by
  have a := Table.map_iff.mp p
  have b := Table.map_iff.mp s
  clear p s
  unfold Table.Parallel at a b
  change List.Lex (· < ·) ds es at h
  induction h generalizing as bs with
  | nil => cases a; cases b;exact List.Lex.nil
  | rel l =>
    cases a with
    | cons i _ =>
      cases b with
      | cons j _ => exact List.Lex.rel (mon _ List.mem_cons_self _ List.mem_cons_self l _ _ i j)
  | cons _ ih =>
    cases a with
    | cons i p =>
      cases b with
      | cons j r =>
        obtain rfl := Option.some.inj (i.symm.trans j)
        exact List.Lex.cons (ih (fun _ m _ n => mon _ (.tail _ m) _ (.tail _ n)) p r)

end R5Z.Cantor.Queries
