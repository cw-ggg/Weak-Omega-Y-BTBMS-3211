import R5ZCantorSiteLaw
/-! One-sided inversion on the actual real heads recovers all supplied letters. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.Site
open Named (height heads values Admissible books Books Respect Undo Equivalent Before)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : Site α} {B : Site β} {N : Names α} {M : Names β}
variable {S H : α → Prop} {T J : β → Prop} {d : α} {y : β}
variable {f : α → Option β} {g : BlockMap α β} {k : β → Option α} {u : BlockMap β α}
variable (a : A.Source N S H) (b : B.Source M T J) (p : A.Support S) (q : B.Support T)
variable (i : B.Graft M T J) (j : A.Empty B) (z : BlockLaw A.q N H B.q M J g)
include a b p q i j z

theorem reverse (r : Retract A.q N H B.q M g u) :
    Retract A.q N S B.q M (A.letter B g) (B.letter A u) := by
  intro d v f h y m k e
  obtain ⟨t,x,c⟩ := one_sent a b p z v h
  obtain ⟨w,l,s⟩ := place a b p q i j z v h x c
  rw [a.apply_on p v h,x,Option.map_some] at m
  obtain rfl := Option.some.inj m
  let y := B.pack (A.size d) t
  have l' : ∀ z ∈ B.q.support y, ∃ h, k z = some h := by
    intro u n
    obtain ⟨p,h,t⟩ := s u n
    exact ⟨p,e p h _ t⟩
  have dat := a.data p (ds:=[d]) (n:=A.size d) (by simp [v]) (by simp)
  obtain ⟨hi,lo⟩ := dat.returned (f:=f) (by simpa using h) r (k:=k) (by simpa [Undo] using e)
  have b' := Books.back c.paired hi lo
  have ret := c.common.reverse.direct b.ready.toCorrect a.ready.toCorrect b' c.good.depth
  have d' : B.direct A u k (A.size d) t = some (A.tree d) := by
    change [t].mapM (B.direct A u k (A.size d)) = some [A.tree d] at ret
    cases eq : B.direct A u k (A.size d) t <;> simp [eq] at ret
    exact ret ▸ rfl
  have len : height t ≤ B.size y := l ▸ b.height_le w
  obtain ⟨us,l₁,l₂⟩ := c.common.shared
  have size : height (A.tree d) ≤ B.size y :=
    Named.all_height l₂.all l₁.all (n:=B.size y) (by simpa using len) _ List.mem_cons_self
  rw [b.apply q w l',l,steady len (c.good.depth _ List.mem_cons_self),d',Option.map_some,a.recover _ v _ size]

omit z in
theorem pair (o : A.Graft N S H) (l : B.Empty A) (h : Pair A.q N H B.q M J g u) :
    Pair A.q N S B.q M T (A.letter B g) (B.letter A u) :=
  ⟨law a b p q i j h.left,law b a q p o l h.right,reverse a b p q i j h.left h.recover⟩
end R5Z.Cantor.Queries.Site
