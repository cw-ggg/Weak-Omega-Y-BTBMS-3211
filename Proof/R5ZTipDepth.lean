import R5ZTipDepthNative

namespace R5ZTipDepth
open R5ZTipStruct R5Z.Cantor.Queries
open R5Z.Cantor.Named (Books)
variable {X Y : Type} {A : LiftRun X} {D : LiftRun Y} {P : Machine X Y}
  {H : X → Prop} {x : X} {J : X → Y → Prop}

/-- 仅对给定调用处的回调表要求逐项成功。 -/
def Results (J : X → Y → Prop) (f : X → Option Y) (l : List X) :=
  ∀ d ∈ l, ∃ y, f d = some y ∧ J d y

/-- 一层的成功条件。升层运算中旧名、递归字典、低尾与字母树均由上游处理。 -/
structure Assembly (A : LiftRun X) (D : LiftRun Y) (P : Machine X Y) (H : X → Prop)
    (J : X → Y → Prop) : Prop where
  read : ∀ x, H x → A.stable x = true → ∃ l, P.read x = some l
  forest : ∀ x, H x → A.stable x = true → ∀ l, P.read x = some l →
    ∀ f, Results J f (inner P x) → ∃ log out,
      resolveTrees P.src P.dst ⟨A.site.c.changeSmall D.site.c,f⟩ x (P.fuel x l) l = some (log,out) ∧
      ∃ y, P.write out = some y ∧ D.stable y = true ∧ J x y
  lower : ∀ x, H x → A.stable x = false → ∀ b w, A.raise x = some (b,w) →
    ∀ f, Results J f (upper A b w) → ∀ t : Books Y Y × List Y, A.transfer D f b w = some t →
      ∃ y, D.lower t.1 t.2 = some y ∧ J x y

theorem returns_value (q : Closed A D P H) (a : Assembly A D P H J) (v : H x)
    (i : Acc (Edge A P) x) : ∃ y, limit A D P x = some y ∧ J x y := by
  induction i with
  | intro x _ ih =>
    have r : Results J (limit A D P) (children A P x) := fun _ m => ih _ m (valid q v m)
    cases t : A.stable x with
    | true =>
      rw [stable t] at r
      obtain ⟨l,e⟩ := a.read x v t
      obtain ⟨_,_,go,y,k,s,j⟩ := a.forest x v t l e _ r
      refine ⟨_,?_,j⟩
      rw [equation,step,LiftRun.step,if_pos t,Option.filter_eq_some_iff]
      exact ⟨by rw [resolve,e,Option.bind_some,go,Option.bind_some];exact k,s⟩
    | false =>
      obtain ⟨b,w,e⟩ := q.drop.raise x v t
      rw [raised t e] at r
      obtain ⟨z,k⟩ := (q.toLift.domain v t e (limit A D P)).mpr fun h m =>
        (r h m).imp fun _ i => i.1
      obtain ⟨y,g,j⟩ := a.lower x v t b w e _ r z k
      refine ⟨_,?_,j⟩
      rw [equation,step,LiftRun.step,if_neg (by simp [t]),e,Option.bind_some,LiftRun.act,k,
        Option.bind_some,g]

theorem eventually (q : Closed A D P H) (a : Assembly A D P H J) (v : H x)
    (i : Acc (Edge A P) x) : ∃ y n, J x y ∧ ∀ k ≥ n, run A D P k x = some y := by
  obtain ⟨y,r,j⟩ := returns_value q a v i
  obtain ⟨n,k⟩ := success.mp r
  exact ⟨y,n,j,fun _ l => grow l k⟩

/-- 即使没有下降，任何方程解也必须包含已成功的计算。 -/
theorem least {f : X → Option Y} (rule : ∀ z, f z = step A D P f z)
    {y : Y} (h : limit A D P x = some y) : f x = some y := by
  obtain ⟨_,e⟩ := success.mp h
  exact (unique rule (finite.mp ⟨_,necessary e⟩)).trans h
end R5ZTipDepth
