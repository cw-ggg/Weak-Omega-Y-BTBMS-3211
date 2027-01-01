import R5ZCantorSwitch
/-! The list algorithm agrees with application at each head and each genuine low leaf. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer Valid budget table)
variable {H J α β : Type} [LinearOrder H] [LinearOrder J] [LinearOrder α] [LinearOrder β]
variable {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
variable {w : Books H α} {v : Books J β} {u : Layer} {ts : List (Named H α)}
variable {rs : List (Named J β)} {n : ℕ} {s : Named H α} {t : Named J β}
variable {f : H → Option J} {g : α → Option β}

def mapStep (f : H → Option J) (k : α → Option β)
    (prev : Named H α → Option (Named J β)) : Named H α → Option (Named J β)
  | .tail x => (k x).map .tail
  | .node h l r => do
    let y ← f h
    let a ← prev l
    let b ← prev r
    return .node y a b

def mapAt (f : H → Option J) (k : α → Option β) : ℕ → Named H α → Option (Named J β) :=
  Nat.rec (motive := fun _ => Named H α → Option (Named J β)) (fun _ => none)
    (fun _ => mapStep f k)

omit [LinearOrder H] [LinearOrder J] in
theorem old_map (p : C.Correct N) (q : D.Correct M) (o : Table.Valid N.score w.old)
    (z : Table.Valid M.score v.old) (l : Table.Parallel g w.old v.old)
    {a b : Small.Label} {x : N.point} {y : M.point}
    (u : Table.compress w.old (C.read (N.raw x)) = some a)
    (r : Table.compress v.old (D.read (M.raw y)) = some b)
    (j : parts a.term = parts b.term) : C.move D g (N.raw x) = some (M.raw y) := by
  have e : a.term = b.term := by
    rw [← (Table.compressed o (p.read x).1 u).1.rebuild,j,(Table.compressed z (q.read y).1 r).1.rebuild]
  have k := Across.change u
  rw [e] at k
  apply q.apply_move
  apply (k.compose (Across.change r).reverse).sub
  rintro i j ⟨t,h,b⟩
  obtain ⟨y,a,c⟩ := Table.column l ((Table.lookup o.order).mp h)
  exact c.trans (a.symm.trans ((Table.lookup z.order).mp b))

theorem Matched.map (p : C.Correct N) (q : D.Correct M) (r : Replacement N M w v)
    (h : Table.Parallel f w.high v.high) (g' : Table.Parallel g w.old v.old)
    (l : Matched C N w s u) (k : Matched D M v t u) (d : Named.height s ≤ n) :
    mapAt f (C.move D g) n s = some t := by
  induction s generalizing t u n with
  | tail x =>
    cases t with
    | node => obtain ⟨_,_,_,rfl,_⟩ := k.split; cases l.1
    | tail y =>
      change 1 ≤ n at d
      obtain ⟨z,b⟩ := l.2 _ (List.mem_singleton_self _)
      obtain ⟨a,c⟩ := k.2 _ (List.mem_singleton_self _)
      subst x y
      have aux {J β : Type} [LinearOrder J] [LinearOrder β] {D : Codec β} {v : Books J β}
          {x u} (e : Assigned D v (.tail x) u) :
          ∃ b, Table.compress v.old (D.read x) = some b ∧ u = .low (parts b.term) := by
        cases e with
        | tail j => exact ⟨_,j,rfl⟩
      obtain ⟨b,e,rfl⟩ := aux l.1
      obtain ⟨c,j,m⟩ := aux k.1
      cases n with
      | zero => omega
      | succ i =>
        change Option.map Named.tail (C.move D g (N.raw z)) = _
        rw [old_map p q r.old r.newOld g' e j (Charge.Layer.low.inj m)];rfl
  | node x a b left right =>
    obtain ⟨_,_,_,rfl,m,e,j⟩ := l.split
    cases t with
    | tail => cases k.1
    | node y c z =>
      obtain ⟨_,_,_,w,o,i,u⟩ := k.split
      cases w
      obtain ⟨_,f',v⟩ := Table.column h ((Table.lookup r.high).mp m)
      obtain rfl := Option.some.inj (f'.symm.trans ((Table.lookup r.newHigh).mp o))
      change max (Named.height a) (Named.height b) + 1 ≤ n at d
      cases n with
      | zero => omega
      | succ n =>
        change mapStep f (C.move D g) (mapAt f (C.move D g) n) (.node x a b) = _
        rw [mapStep,v,left e i (n:=n) (by omega),right j u (n:=n) (by omega)]
        rfl

end R5Z.Cantor.Named
