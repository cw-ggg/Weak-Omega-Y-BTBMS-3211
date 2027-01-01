import R5ZCantorSite
/-! The finite table passed to one call of `letter` is exactly enough for
    the transport operations on its actual tree. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Queries.Site
open Named (height heads values Admissible Before Ordered mapAt)
variable {α β : Type} {A : Site α} {B : Site β} {N : Names α} {M : Names β}
variable {S H : α → Prop} {T J : β → Prop} {d e : α} {s : Named α α} {t : Named β β}
variable {f : α → Option β} {g : BlockMap α β} {m n : ℕ}

theorem steady (l : height s ≤ n) (u : height s ≤ m) :
    A.direct B g f n s = A.direct B g f m s :=
  direct_same l u (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

theorem Single.out (o : A.Single s) (e : A.c.move B.c f A.empty = some B.empty)
    (k : A.direct B g f n s = some t) : B.Single t := by
  obtain ⟨h,z,rfl⟩ := o
  cases n with
  | zero => contradiction
  | succ n =>
    change (A.q.applyBlock g f h).bind (fun v => (A.direct B g f n z).bind fun y =>
      (A.direct B g f n (.tail A.empty)).bind fun r => some (.node v y r)) = some t at k
    simp only [Option.bind_eq_some_iff] at k
    obtain ⟨a,_,b,_,r,q,u⟩ := k
    cases n with
    | zero => contradiction
    | succ n =>
      change (A.c.move B.c f A.empty).map Named.tail = some r at q
      rw [e,Option.map_some] at q
      obtain rfl := Option.some.inj q
      exact ⟨_,_,(Option.some.inj u).symm⟩

variable [LinearOrder α]

theorem Source.height_le (a : A.Source N S H) (v : S d) : height (A.tree d) ≤ A.size d :=
  (a.good d v).depth _ List.mem_cons_self

theorem Support.head (p : A.Support S) (v : S d) {h : α} (m : h ∈ heads (A.tree d)) :
    A.q.support h ⊆ A.q.support d := fun _ k => (p _ v _).mpr (.inr ⟨_,m,k⟩)

theorem Support.low (p : A.Support S) (v : S d) :
    A.c.directory (values (A.tree d)) ⊆ A.q.support d := fun _ k => (p _ v _).mpr (.inl k)

theorem Source.lookup (a : A.Source N S H) (p : A.Support S) (v : S d)
    {ys : List β} (l : (A.q.support d).mapM f = some ys) :
    A.letter B g d ys = (A.direct B g f (A.size d) (A.tree d)).map (B.pack (A.size d)) := by
  apply congrArg (Option.map (B.pack (A.size d)))
  apply direct_same (a.height_le v) (a.height_le v)
  · exact fun h m x k => lookup_map l (p.head v m k)
  intro w i x k
  exact lookup_map l (p.low v (Table.inside.mpr ⟨_,List.mem_map_of_mem i,k⟩))

theorem Source.apply (a : A.Source N S H) (p : A.Support S) (v : S d)
    (l : ∀ x ∈ A.q.support d, ∃ y, f x = some y) :
    A.q.applyBlock (A.letter B g) f d =
      (A.direct B g f (A.size d) (A.tree d)).map (B.pack (A.size d)) := by
  obtain ⟨ys,k⟩ := Table.map_all.mpr l
  rw [applyBlock,k,Option.bind_some,a.lookup p v k]

theorem Source.apply_on (a : A.Source N S H) (p : A.Support S) (v : S d)
    (l : On N M f (A.q.support d)) :
    A.q.applyBlock (A.letter B g) f d =
      (A.direct B g f (A.size d) (A.tree d)).map (B.pack (A.size d)) :=
  a.apply p v fun x i => by obtain ⟨_,k,_⟩ := (l.values x i).2;exact ⟨_,k⟩
end R5Z.Cantor.Queries.Site
