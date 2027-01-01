import R5ZCantorLiftLeaves
/-! An actual transfer is checked using only its own finite call set. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books heads Rising)
variable {α β : Type} [LinearOrder α] [LinearOrder β] {A : LiftRun α} {D : LiftRun β}
variable {N : Names α} {M : Names β} {S H : α → Prop} {T J : β → Prop}
variable {b : Books α α} {w : List α} {c : Books β β} {v : List β} {f : α → Option β}

structure Checks (A : LiftRun α) (D : LiftRun β) (J : β → Prop) (f : α → Option β)
    (b : Books α α) (w : List α) : Prop where
  real : ∀ x, A.Calls b w x → ∀ y, f x = some y → J y ∧ Linked A D x y
  lt : ∀ x, A.Calls b w x → ∀ z, A.Calls b w z → x < z →
    ∀ y t, f x = some y → f z = some t → y < t

def Rows (A : LiftRun α) (D : LiftRun β) (N : Names α) (M : Names β)
    (T : β → Prop) (f : α → Option β) (w : List α) :=
  ∀ x ∈ w, ∀ y, A.finite D f x = some y → T y ∧ Row A D N M f x y

theorem rows (a : A.site.Source N S H) (d : D.site.Source M T J)
    (p : A.site.Support S) (i : D.site.Graft M T J) (e : A.site.Empty D.site)
    (s : A.Cover N S H b w) (k : A.Checks D J f b w) : Rows A D N M T f w := by
  intro x m y t
  have u : ∀ h ∈ heads (A.site.tree x), A.Calls b w h := fun _ g => .inr ⟨_,m,g⟩
  exact graft a d i e (s.supply _ m) (s.tails a p m) (fun h l j n => k.lt h (u _ l) j (u _ n))
    (fun h l z r => (k.real h (u _ l) z r).1) t

theorem Rows.rising (a : A.site.Source N S H) (d : D.site.Source M T J)
    (p : A.site.Support S) (s : A.Cover N S H b w) (k : A.Checks D J f b w)
    (r : Rows A D N M T f w) : Rising (A.finite D f) w := by
  intro x l z n h y t e g
  have q : ∀ j ∈ heads (A.site.tree x) ++ heads (A.site.tree z), A.Calls b w j := by
    intro j m
    rcases List.mem_append.mp m with o|o
    · exact .inr ⟨_,l,o⟩
    exact .inr ⟨_,n,o⟩
  obtain ⟨j,o⟩ := r _ l _ e
  obtain ⟨j',o'⟩ := r _ n _ g
  exact o.lt a d (s.supply _ l) (s.supply _ n) j j' (s.tails a p l) (s.tails a p n) o'
    (fun x mx z mz => k.lt _ (q x mx) _ (q z mz)) h

theorem Rows.full (a : A.site.Source N S H) (d : D.site.Source M T J)
    (p : A.site.Support S) (q : D.site.Support T) (s : A.Cover N S H b w)
    (k : A.Checks D J f b w) (r : Rows A D N M T f w)
    (m : w.mapM (A.finite D f) = some v) (z : β) : z ∈ v.flatMap D.site.q.support ↔
    ∃ j < b.old.length + b.high.length, z = D.site.c.tag j := by
  have l : ∀ x ∈ w, ∀ y, A.finite D f x = some y →
      (z ∈ D.site.q.support y ↔ ∃ u ∈ A.site.q.support x, A.site.c.moveSmall D.site.c u = some z) := by
    intro x n y e
    obtain ⟨j,t⟩ := r _ n _ e
    exact t.support a d p q (s.supply _ n) j
      (fun _ i _ g => (k.real _ (.inr ⟨_,n,i⟩) _ g).2) z
  constructor
  · intro u
    obtain ⟨y,o,j⟩ := List.mem_flatMap.mp u
    obtain ⟨x,n,g⟩ := Table.memberRight (Table.map_iff.mp m) o
    obtain ⟨h,i,t⟩ := (l _ n _ g).mp j
    obtain ⟨a',b',rfl⟩ := (s.full _).mp (List.mem_flatMap.mpr ⟨_,n,i⟩)
    exact ⟨_,b',Option.some.inj (t.symm.trans (a.ready.toCorrect.move_tag _ _))⟩
  rintro ⟨j,o,rfl⟩
  obtain ⟨x,n,i⟩ := List.mem_flatMap.mp ((s.full _).mpr ⟨_,o,rfl⟩)
  obtain ⟨y,u,g⟩ := Table.memberLeft (Table.map_iff.mp m) n
  exact List.mem_flatMap.mpr ⟨_,u,(l _ n _ g).mpr ⟨_,i,a.ready.toCorrect.move_tag _ _⟩⟩
end R5Z.Cantor.Queries.LiftRun
