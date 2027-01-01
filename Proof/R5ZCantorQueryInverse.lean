import R5ZCantorQuerySuccess
/-! One-sided recovery on the finite support of a single letter is enough to
    invert the entire recursive algorithm in that direction. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Queries
variable {α β : Type} {q : Queries α} {r : Queries β} {N : Names α} {M : Names β}
variable {S : α → Prop} {T : β → Prop} {read : List α → α} {load : List β → β}
variable {g : BlockMap α β} {j : BlockMap β α} {x : α} {y : β}

def Retract (q : Queries α) (N : Names α) (S : α → Prop) (r : Queries β) (M : Names β)
    (g : BlockMap α β) (j : BlockMap β α) :=
  ∀ d, S d → ∀ f, On N M f (q.support d) → ∀ b, q.applyBlock g f d = some b →
    ∀ k : β → Option α, (∀ u ∈ q.support d, ∀ v, f u = some v → k v = some u) →
    r.applyBlock j k b = some d

variable [LinearOrder α] [LinearOrder β]
namespace BlockLaw
variable (a : q.Alphabet N S read) (b : r.Alphabet M T load) (z : q.BlockLaw N S r M T g)
include a b z

theorem back (back : Retract q N S r M g j) (h : Fixed N x) :
    ∀ y, q.convert g load x = some y → r.convert j read y = some x := by
  refine a.step.induct (P:=fun t => ∀ s, q.convert g load t = some s →
    r.convert j read s = some t) ?_ h
  intro t u ih s e
  obtain ⟨w,k,l,p⟩ := (z.success a b u).done
  obtain rfl := Option.some.inj (e.symm.trans k)
  have g' : r.prepare j (r.convert j read) s = some (q.blocks t) := by
    refine Table.reverse_map p ?_
    intro d m v o
    apply back _ ((a.valid u).2.1 _ m) _ _ _ o
    · exact fun y n => ih y (List.mem_flatMap.mpr ⟨_,m,n⟩)
    exact z.on_table a b _ (fun _ n => (a.step u _ m _ n).1)
  rw [b.step.equation j read l,g',Option.map_some,a.back t u]

/-- The fixed-point spectrum of each domain is downward closed among fixed points. -/
theorem dominates (h : Fixed N x) :
    ∀ t, q.convert g load x = some t → N.score x ≤ M.score t := by
  induction x using (InvImage.wf N.score wellFounded_lt).induction with
  | h x ih =>
    intro t e
    obtain ⟨w,k,l,_⟩ := (z.success a b h).done
    obtain rfl := Option.some.inj (e.symm.trans k)
    apply le_of_not_gt
    intro s
    obtain ⟨p,rfl,_⟩ := N.fixed h
    obtain ⟨v,j⟩ := N.initial p (M.score t) (s.le.trans (N.read p).le)
    have val := (N.read v).trans j
    have u : Fixed N (N.raw v) := by rw [Fixed,val];exact l
    have d := val.trans_lt s
    obtain ⟨y,o,_⟩ := (z.success a b u).done
    have lt := (z.success a b h).strict _ u d _ _ o e
    exact (ih _ d u y o).not_gt (lt.trans_eq val.symm)

theorem equal (z' : r.BlockLaw M T q N S j) (inv : Retract q N S r M g j)
    (h : Fixed N x) (e : q.convert g load x = some y) : N.score x = M.score y := by
  obtain ⟨w,k,l,_⟩ := (z.success a b h).done
  obtain rfl := Option.some.inj (e.symm.trans k)
  exact le_antisymm (z.dominates a b h _ e) (z'.dominates b a l _ (z.back a b inv h _ e))

end BlockLaw
end R5Z.Cantor.Queries
