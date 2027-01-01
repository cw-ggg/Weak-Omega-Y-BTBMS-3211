import R5ZCantorTreeMap
/-! Failure of the direct tree map occurs exactly at a queried high head or an old leaf. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Cantor.Named
variable {H J α β : Type} {n : ℕ} {s : Named H α} {ts : List (Named H α)}
variable {f : H → Option J} {g : α → Option β}

theorem map_domain (b : height s ≤ n) : (∃ t, mapAt f g n s = some t) ↔
    (∀ h ∈ heads s, ∃ j, f h = some j) ∧ ∀ x ∈ values s, ∃ y, g x = some y := by
  induction s generalizing n with
  | tail x =>
    change 1 ≤ n at b
    cases n with
    | zero => omega
    | succ =>
      change (∃ t : Named J β, (g x).map Named.tail = some t) ↔
        (∀ h ∈ ([] : List H), ∃ j, f h = some j) ∧ ∀ z ∈ [x], ∃ y, g z = some y
      cases z : g x <;> simp [z]
  | node h l r a c =>
    change max (height l) (height r) + 1 ≤ n at b
    cases n with
    | zero => omega
    | succ n =>
      have left := a (n:=n) (by omega)
      have right := c (n:=n) (by omega)
      change (∃ t, mapStep f g (mapAt f g n) (.node h l r) = some t) ↔
        (∀ i ∈ h :: (heads l ++ heads r), ∃ j, f i = some j) ∧
        ∀ x ∈ values l ++ values r, ∃ y, g x = some y
      rw [List.forall_mem_cons,List.forall_mem_append,List.forall_mem_append]
      constructor
      · rintro ⟨t,k⟩
        change (f h).bind (fun y => (mapAt f g n l).bind fun a =>
          (mapAt f g n r).bind fun b => some (.node y a b)) = some t at k
        simp only [Option.bind_eq_some_iff] at k
        obtain ⟨j,i,y,d,z,u,_⟩ := k
        have p := left.mp ⟨_,d⟩
        have q := right.mp ⟨_,u⟩
        exact ⟨⟨⟨_,i⟩,p.1,q.1⟩,p.2,q.2⟩
      rintro ⟨⟨⟨j,i⟩,p,q⟩,x,y⟩
      obtain ⟨_,d⟩ := left.mpr ⟨p,x⟩
      obtain ⟨_,u⟩ := right.mpr ⟨q,y⟩
      simp [mapStep,i,d,u]

def Books.translate (f : H → Option J) (g : α → Option β) (w : Books H α) := do
  let high ← w.high.mapM f
  let old ← w.old.mapM g
  return Books.mk high old

theorem Books.translated {w : Books H α} {v : Books J β} : w.translate f g = some v ↔
    w.high.mapM f = some v.high ∧ w.old.mapM g = some v.old := by
  cases v
  simp [Books.translate,Option.bind_eq_some_iff]

variable [LinearOrder H] [LinearOrder α] {N : Names α} {C : Codec α} {D : Codec β}

def across (C : Codec α) (D : Codec β) (f : H → Option J) (g : α → Option β)
    (n : ℕ) (ts : List (Named H α)) :=
  ((books C n ts).translate f g).bind fun v => switchTo C D v n ts

theorem domain (p : C.Ready N) (s : Input N n ts) :
    (∃ rs, ts.mapM (mapAt f (C.move D g) n) = some rs) ↔
    ∃ v, (books C n ts).translate f g = some v := by
  have v := covers p s
  have h : (∃ a, (books C n ts).high.mapM f = some a) ↔
      ∀ t ∈ ts, ∀ x ∈ heads t, ∃ y, f x = some y := by
    rw [Table.map_all]
    simp only [v.high,List.mem_flatMap]
    constructor
    · exact fun a t m x r => a x ⟨t,m,r⟩
    rintro a x ⟨t,m,r⟩
    exact a t m x r
  have l : (∃ a, (books C n ts).old.mapM g = some a) ↔
      ∀ t ∈ ts, ∀ x ∈ values t, ∃ y, C.move D g x = some y := by
    rw [v.old,← Codec.move_iff (D:=D),Table.map_all]
    simp only [List.mem_flatMap]
    constructor
    · exact fun a t m x r => a x ⟨t,m,r⟩
    rintro a x ⟨t,m,r⟩
    exact a t m x r
  have u : (∃ z, (books C n ts).translate f g = some z) ↔
      (∃ a, (books C n ts).high.mapM f = some a) ∧ ∃ a, (books C n ts).old.mapM g = some a := by
    simp only [Books.translated]
    exact ⟨fun ⟨z,k,j⟩ => ⟨⟨_,k⟩,_,j⟩,fun ⟨⟨a,k⟩,b,j⟩ => ⟨⟨a,b⟩,k,j⟩⟩
  rw [Table.map_all,u,h,l]
  simp only [← forall_and]
  exact forall_congr' fun t => forall_congr' fun m => map_domain (s.depth t m)

end R5Z.Cantor.Named
