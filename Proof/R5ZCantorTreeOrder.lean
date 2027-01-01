import R5ZCantorSwap
/-! Compare any two positions from the same scan. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer Valid budget table)
variable {H J α β : Type} [LinearOrder H] [LinearOrder J] [LinearOrder α] [LinearOrder β]
variable {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
variable {w : Books H α} {v : Books J β} {ts : List (Named H α)}
variable {rs : List (Named J β)} {n : ℕ} {f : H → Option J} {g : α → Option β}

def Shared (C : Codec α) (N : Names α) (D : Codec β) (M : Names β)
    (w : Books H α) (v : Books J β) (s : Named H α) (t : Named J β) :=
  ∃ u, Matched C N w s u ∧ Matched D M v t u ∧ Valid w.old.length u

theorem Equivalent.shared_rows (k : Equivalent C N D M w v ts rs) (p : C.Correct N)
    (o : RawOrder N) (s : Admissible N n ts) : List.Forall₂ (Shared C N D M w v) ts rs := by
  obtain ⟨us,l,r⟩ := k.shared
  have a := l.fit p o s.depth s.ordered
  obtain ⟨u,x⟩ := List.forall₂_iff_get.mp l.all
  obtain ⟨t,y⟩ := List.forall₂_iff_get.mp r.all
  refine List.forall₂_iff_get.mpr ⟨u.trans t.symm,fun i j h => ?_⟩
  have b : i < us.length := by omega
  exact ⟨_,x i j b,y i h b,(a _ (List.getElem_mem b)).1⟩

variable {s t : Named H α} {x y : Named J β} {u : Layer}

theorem BookOrder.same (p : BookOrder C N w) (l : Matched C N w s u)
    (r : Matched C N w t u) : s = t := by
  have a := l.1.back p.correct p.old p.high l.2 (n:=budget u) le_rfl
  have b := r.1.back p.correct p.old p.high r.2 (n:=budget u) le_rfl
  exact Option.some.inj (a.symm.trans b)

theorem Shared.compare (p : BookOrder C N w) (q : BookOrder D M v)
    (z : w.old.length = v.old.length) (l : Shared C N D M w v s x) (r : Shared C N D M w v t y) :
    (Before s t ↔ Before x y) ∧ (s = t ↔ x = y) := by
  obtain ⟨a,b,c,d⟩ := l
  obtain ⟨e,h,i,j⟩ := r
  constructor
  · rw [p.order b h d j,q.order c i (z ▸ d) (z ▸ j),z]
  constructor
  · rintro rfl
    obtain rfl := b.unique h
    exact q.same c i
  rintro rfl
  obtain rfl := c.unique i
  exact p.same b h

theorem Equivalent.order (k : Equivalent C N D M w v ts rs) (p : C.Correct N) (q : D.Correct M)
    (a : RawOrder N) (b : RawOrder M) (s : Admissible N n ts) :
    ts.length = rs.length ∧ ∀ i j (l : i < ts.length) (m : j < ts.length)
      (r : i < rs.length) (o : j < rs.length),
      (Before ts[i] ts[j] ↔ Before rs[i] rs[j]) ∧ (ts[i] = ts[j] ↔ rs[i] = rs[j]) := by
  obtain ⟨_,x,y⟩ := k.shared
  obtain ⟨l,u⟩ := List.forall₂_iff_get.mp (k.shared_rows p a s)
  exact ⟨l,fun i j d e f g => Shared.compare ⟨p,a,x.valid,x.high_order⟩ ⟨q,b,y.valid,y.high_order⟩
    k.sizes (u i d f) (u j e g)⟩

end R5Z.Cantor.Named
