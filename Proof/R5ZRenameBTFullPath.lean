import R5ZRenameBTFullCut
set_option maxHeartbeats 2000000
namespace R5ZRenameBTFull
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun R5ZRenameBT
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

/-- 活动位置都解析到真正的保留列。宿主槽、先后次序及附高一致。 -/
def Bank (R : Forest → Forest → Prop) (E F : Forest) (c z : ColAddr) (u v : Forward) (g : ℕ → ℕ) :=
  ∀ p, Live u p → ∃ o w s t f n es,
    c.resolve 0 p = some o ∧ z.resolve 0 (g p) = some w ∧
    Before s t f u v g ∧ Place R E F o w s t f n es ∧ port (dst f es) = none ∧
    (∀ j, w.container z = some ⟨w,j⟩ → o.container c = some ⟨o,j⟩)

abbrev Trail (E : Forest) (c : ColAddr) (k : ℕ) := GPath E c (query E c k)

theorem Place.slot (l : Place R E F o w s t f n es) (a : Before s t f u v g) (i : ℕ) :
    (parents F w)[i]? = ((parents E o)[i]?).map g ∧
      ∀ p, (parents E o)[i]? = some p → Live u p := by
  simp only [parents,l.source,l.target,Option.getD_some,src,dst,List.getElem?_map,Option.map_map]
  cases e : es[i]? with
  | none => simp
  | some x =>
    have t := l.live x (List.mem_of_getElem? e)
    simp [a.eq _ t,a.live _ t]

theorem Place.len (l : Place R E F o w s t f n es) : (parents E o).length = (parents F w).length := by
  simp [parents,l.source,l.target,src,dst]

theorem step (ord : Preserves R) (h : Place R E F c z u v g m us)
    (b : Bank R E F c z u v g) (l : Live u p) (k : ℕ) :
    ∃ t : Option ℕ, (∀ a, t = some a → Live u a) ∧
      (∀ a, Edge E (actualKeys E) c ((query E c k).map (↑)) p a ↔ t = some a) ∧
      (∀ a, Edge F (actualKeys F) z ((query F z k).map (↑)) (g p) a ↔ t.map g = some a) := by
  obtain ⟨o,w,s,t,f,n,es,r,y,a,x,_⟩ := b p l
  obtain ⟨e,j⟩ := x.slot a (cursorAt E c o k)
  refine ⟨_,j,?_,?_⟩
  · intro q;rw [read_edge];simp only [r,Option.some.injEq,← read_g];simp [read_g]
  intro q;rw [read_edge,← e,cursor_at ord x h a];simp [cursorAt,y,read_g]

theorem forward (ord : Preserves R) (h : Place R E F c z u v g m us) (b : Bank R E F c z u v g)
    (l : Live u p) (path : Trail E c k p q) : Live u q ∧ Trail F z k (g p) (g q) := by
  induction path with
  | refl => exact ⟨l,.refl⟩
  | tail _ e ih =>
    obtain ⟨_,j,x,y⟩ := step ord h b ih.1 k
    have eq := (x _).mp e
    exact ⟨j _ eq,ih.2.tail ((y _).mpr (by rw [eq];rfl))⟩

theorem backward (ord : Preserves R) (h : Place R E F c z u v g m us) (b : Bank R E F c z u v g)
    (l : Live u p) (path : Trail F z k (g p) q) : ∃ i, Live u i ∧ Trail E c k p i ∧ g i = q := by
  induction path with
  | refl => exact ⟨_,l,.refl,rfl⟩
  | tail _ e ih =>
    obtain ⟨i,r,u,rfl⟩ := ih
    obtain ⟨_,j,x,y⟩ := step ord h b r k
    obtain ⟨v,t,rfl⟩ := Option.map_eq_some_iff.mp ((y _).mp e)
    exact ⟨_,j _ t,u.tail ((x _).mpr t),rfl⟩

theorem Place.begin (h : Place R E F c z u v g m us) (w : 0 < k) (l : k ≤ (parents F z).length) :
    Live u (cutStart E c k) ∧ cutStart F z k = g (cutStart E c k) := by
  obtain ⟨e,a⟩ := h.slot (Before.refl _ _ _) (k-1)
  have y := h.len
  have t := List.getElem?_eq_getElem (by omega : k-1 < (parents E c).length)
  rw [cutStart,cutStart,if_neg w.ne',if_neg w.ne',e,t]
  exact ⟨a _ t,rfl⟩
end R5ZRenameBTFull
