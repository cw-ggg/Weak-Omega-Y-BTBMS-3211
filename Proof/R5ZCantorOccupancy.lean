import R5ZCantorRebook
/-! Recover both sorted dictionaries from the joint support of the temporary labels. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer Valid budget oldLeaves)
variable {H J α β : Type} [LinearOrder H] [LinearOrder J] [LinearOrder α] [LinearOrder β]
variable {C : Codec α} {D : Codec β} {N : Names α} {M : Names β}
variable {w : Books H α} {v : Books J β} {us : List Layer} {ts : List (Named H α)}
variable {rs : List (Named J β)} {n : ℕ}

abbrev MatchAll (C : Codec α) (N : Names α) (w : Books H α) := List.Forall₂ (Matched C N w)

theorem Indexed.all (e : Indexed C N w ts us) : MatchAll C N w ts us := by
  obtain ⟨d,k⟩ := List.forall₂_iff_get.mp e.paired
  apply List.forall₂_iff_get.mpr
  exact ⟨d,fun i h l => ⟨k i h l,fun x m => e.native x
    (List.mem_flatMap.mpr ⟨_,List.getElem_mem h,m⟩)⟩⟩

theorem all_replace (p : C.Correct N) (q : D.Correct M) (r : Replacement N M w v)
    (k : MatchAll C N w ts us) : ∃ rs, MatchAll D M v rs us := by
  induction k with
  | nil => exact ⟨[],.nil⟩
  | cons e _ ih =>
    obtain ⟨t,m,_⟩ := Matched.replace p q r e
    obtain ⟨rs,h⟩ := ih
    exact ⟨t::rs,.cons m h⟩

theorem all_height (l : MatchAll C N w ts us) (k : MatchAll D M v rs us)
    (d : ∀ s ∈ ts, height s ≤ n) : ∀ t ∈ rs, height t ≤ n := by
  intro t m
  obtain ⟨u,h,e⟩ := Table.memberLeft k m
  obtain ⟨s,j,a⟩ := Table.memberRight l h
  exact (Matched.height e a).trans_le (d _ j)

theorem rebuild_index (p : C.Correct N) (o : Table.Valid N.score w.old)
    (a : w.high.Pairwise (· < ·)) (k : MatchAll C N w ts us)
    (hi : ∀ i < w.high.length, ∃ u ∈ us, i ∈ Charge.trace u)
    (lo : ∀ i < w.old.length, ∃ u ∈ us, i ∈ oldLeaves u) : Indexed C N w ts us := by
  have n : Codec.Native N (ts.flatMap values) := by
    intro x m
    obtain ⟨s,l,e⟩ := List.mem_flatMap.mp m
    obtain ⟨_,_,u⟩ := Table.memberLeft k l
    exact u.2 x e
  refine ⟨⟨a,?_,?_,o⟩,n,?_⟩
  · intro h
    constructor
    · intro m
      obtain ⟨i,g,b⟩ := List.mem_iff_getElem.mp m
      obtain ⟨u,j,y⟩ := hi i g
      obtain ⟨t,l,e⟩ := Table.memberRight k j
      obtain ⟨x,r,f⟩ := (e.1.high a i).mp y
      have eq : x = h := Option.some.inj (f.symm.trans (by rw [List.getElem?_eq_getElem g,b]))
      exact List.mem_flatMap.mpr ⟨_,l,eq ▸ r⟩
    intro m
    obtain ⟨s,l,e⟩ := List.mem_flatMap.mp m
    obtain ⟨u,_,b⟩ := Table.memberLeft k l
    have y : ∀ {s : Named H α} {u : Layer}, Assigned C w s u → heads s ⊆ w.high := by
      intro s u c
      induction c with
      | tail => exact List.nil_subset _
      | node g _ _ j t =>
        exact List.cons_subset.mpr ⟨List.mem_of_getElem? ((Table.lookup a).mp g),List.append_subset.mpr ⟨j,t⟩⟩
    exact y b.1 e
  · apply o.order.eq_of_mem_iff (Table.sorted _)
    intro x
    constructor
    · intro m
      obtain ⟨i,g,b⟩ := List.mem_iff_getElem.mp m
      obtain ⟨u,j,y⟩ := lo i g
      obtain ⟨t,l,e⟩ := Table.memberRight k j
      obtain ⟨z,h,c,r,f⟩ := (e.1.low p o e.2 i).mp y
      have eq : c = x := Option.some.inj (f.symm.trans (by rw [List.getElem?_eq_getElem g,b]))
      exact Table.inside.mpr ⟨_,List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_,l,h⟩),eq ▸ r⟩
    intro m
    obtain ⟨y,j,h⟩ := Table.inside.mp m
    obtain ⟨z,f,rfl⟩ := List.mem_map.mp j
    obtain ⟨s,l,e⟩ := List.mem_flatMap.mp f
    obtain ⟨_,_,b⟩ := Table.memberLeft k l
    have y : ∀ {s : Named H α} {u : Layer}, Assigned C w s u →
        ∀ z ∈ values s, leaves (C.read z).term ⊆ w.old := by
      intro s u c
      induction c with
      | tail d =>
        intro z r
        obtain rfl := List.mem_singleton.mp r
        exact fun _ t => Table.accepts_iff.mp ⟨_,d⟩ _ t
      | node _ _ _ h g => exact List.forall_mem_append.mpr ⟨h,g⟩
    exact y b.1 z e h
  obtain ⟨l,r⟩ := List.forall₂_iff_get.mp k
  exact List.forall₂_iff_get.mpr ⟨l,fun i h g => (r i h g).1⟩

end R5Z.Cantor.Named
