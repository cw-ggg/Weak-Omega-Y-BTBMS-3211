import R5ZCantorLiftThird
/-! A bound on the root head bounds every head. A final head with empty
    support can be appended to a pair of restricted alphabets. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Cantor.Queries.LiftRun
open Named (heads)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : Site α} {D : Site β} {N : Names α} {M : Names β}
variable {S H : α → Prop} {T J : β → Prop} {x : α} {y : β}

def Capped (A : Site α) (S : α → Prop) (x : α) (d : α) :=
  S d ∧ ∀ h ∈ heads (A.tree d), h ≤ x

def ClosedHead (H : α → Prop) (x d : α) := H d ∧ d ≤ x

theorem cap_source (a : A.Source N S H) : A.Source N (Capped A S x) (ClosedHead H x) where
  ready := a.ready
  raw := a.raw
  one _ v := a.one _ v.1
  good _ v := a.good _ v.1
  real _ v h i := ⟨a.real _ v.1 h i,v.2 h i⟩
  recover _ v := a.recover _ v.1
  order _ _ v w := a.order _ _ v.1 w.1

theorem cap_graft (a : A.Graft N S H) : A.Graft N (Capped A S x) (ClosedHead H x) := by
  intro t one k n v
  obtain ⟨u,b⟩ := a _ one (fun h i => (k h i).1) n v
  exact ⟨⟨u,by rw [b];exact fun h i => (k h i).2⟩,b⟩

theorem cap_cut (a : A.Source N S H) (x : α) : SupplyCut S (Capped A S x) := by
  refine ⟨fun _ k => k.1,?_⟩
  intro d e v w l
  have z := (a.order _ _ v w.1).mp l
  have o := (a.good d v).ordered _ List.mem_cons_self
  obtain ⟨b,t,p⟩ := a.one _ v
  obtain ⟨c,u,q⟩ := a.one _ w.1
  have k := w.2
  rw [p,q] at z
  rw [q] at k
  have j : b ≤ c := by cases z with
    | head h => exact h.le
    | kids _ => exact le_rfl
    | rest _ => exact le_rfl
  have m := j.trans (k c List.mem_cons_self)
  refine ⟨v,?_⟩
  rw [p] at o ⊢
  intro h i
  change h ∈ b :: (heads t ++ []) at i
  rw [List.append_nil] at i
  cases o with
  | node _ _ cap _ =>
    rcases List.mem_cons.mp i with rfl|r
    · exact m
    exact (cap _ r).trans m

variable {q : Queries α} {r : Queries β} {g : BlockMap α β} {j : BlockMap β α}

theorem cap_law (p : q.BlockLaw N S r M T g)
    (l : ∀ d, S d ↔ H d ∧ d < x) (m : ∀ e, T e ↔ J e ∧ e < y)
    (v : J y) (z : r.support y = []) (e : ∀ f, q.applyBlock g f x = some y) :
    q.BlockLaw N (ClosedHead H x) r M (ClosedHead J y) g where
  valid d h f t := by
    rcases h.2.eq_or_lt with rfl|k
    · exact ⟨_,e f,⟨v,le_rfl⟩,by rw [z];simp⟩
    obtain ⟨b,w,s,i⟩ := p.valid d ((l d).mpr ⟨h.1,k⟩) f t
    exact ⟨b,w,⟨((m b).mp s).1,((m b).mp s).2.le⟩,i⟩
  lt d u h i k f t b c a w := by
    have s := (l d).mpr ⟨h.1,k.trans_le i.2⟩
    rcases i.2.eq_or_lt with rfl|b'
    · obtain rfl := Option.some.inj (w.symm.trans (e f))
      obtain ⟨b',a',p',_⟩ := p.valid _ s f (t.sub (fun _ h' => List.mem_append_left _ h'))
      obtain rfl := Option.some.inj (a'.symm.trans a)
      exact ((m _).mp p').2
    exact p.lt _ _ s ((l u).mpr ⟨i.1,b'⟩) k f t b c a w

theorem cap_pair (p : q.Pair N S r M T g j)
    (l : ∀ d, S d ↔ H d ∧ d < x) (m : ∀ e, T e ↔ J e ∧ e < y)
    (u : H x) (v : J y) (a : q.support x = []) (b : r.support y = [])
    (e : ∀ f, q.applyBlock g f x = some y) (i : ∀ f, r.applyBlock j f y = some x) :
    q.Pair N (ClosedHead H x) r M (ClosedHead J y) g j := by
  refine ⟨cap_law p.left l m v b e,cap_law p.right m l u a i,?_⟩
  intro d h f t c w s k
  rcases h.2.eq_or_lt with rfl|z
  · obtain rfl := Option.some.inj (w.symm.trans (e f));exact i _
  exact p.recover _ ((l d).mpr ⟨h.1,z⟩) _ t _ w s k
end R5Z.Cantor.Queries.LiftRun
