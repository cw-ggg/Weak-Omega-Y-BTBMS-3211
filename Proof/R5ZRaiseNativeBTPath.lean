import R5ZRaiseNativeBTKey
set_option maxHeartbeats 2200000
namespace R5ZRaiseNativeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRenameBTFull (Before cursorAt Trail)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

/-- 新正号对应的活动位置都解析到真正的保留列。宿主槽、先后次序及附高一致。 -/
def Bank (R : Layer → Forest → Prop) (E F : Forest) (c z : ColAddr) (u v : Forward) (g : ℕ → ℕ) :=
  ∀ p, Live u p → 0 < g p → ∃ o w s t f n es,
    c.resolve 0 p = some o ∧ z.resolve 0 (g p) = some w ∧
    Before s t f u v g ∧ Place R E F o w s t f n es ∧ port (dst f es) = none ∧
    (∀ j, w.container z = some ⟨w,j⟩ → o.container c = some ⟨o,j⟩)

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
    (b : Bank R E F c z u v g) (l : Live u p) (hp : 0 < g p) (k : ℕ) :
    ∃ t : Option ℕ, (∀ a, t = some a → Live u a) ∧
      (∀ a, Edge E (actualKeys E) c ((query E c k).map (↑)) p a ↔ t = some a) ∧
      (∀ a, Edge F (actualKeys F) z ((query F z k).map (↑)) (g p) a ↔ t.map g = some a) := by
  obtain ⟨o,w,s,t,f,n,es,r,y,a,x,_⟩ := b p l hp
  obtain ⟨e,j⟩ := x.slot a (cursorAt E c o k)
  refine ⟨_,j,?_,?_⟩
  · intro q;rw [read_edge];simp only [r,Option.some.injEq,← read_g];simp [read_g]
  intro q;rw [read_edge,← e,cursor_at ord x h a];simp [cursorAt,y,read_g]

theorem forward (ord : Preserves R) (h : Place R E F c z u v g m us) (b : Bank R E F c z u v g)
    (a : InL E) (one : Live u 1) (fix : g 1 = 0) (l : Live u p) (hq : 1 ≤ q) (path : Trail E c k p q) : Live u q ∧ Trail F z k (g p) (g q) := by
  induction path with
  | refl => exact ⟨l,.refl⟩
  | tail _ e ih =>
    have lt := hq.trans_lt (edge_lt a.1 e)
    specialize ih lt.le
    obtain ⟨_,j,x,y⟩ := step ord h b ih.1 (by rw [← fix];exact h.link.lt _ _ one ih.1 lt) k
    have eq := (x _).mp e
    exact ⟨j _ eq,ih.2.tail ((y _).mpr (by rw [eq];rfl))⟩

theorem backward (ord : Preserves R) (h : Place R E F c z u v g m us) (b : Bank R E F c z u v g)
    (vF : CondV F) (l : Live u p) (path : Trail F z k (g p) q) : ∃ i, Live u i ∧ Trail E c k p i ∧ g i = q := by
  induction path with
  | refl => exact ⟨_,l,.refl,rfl⟩
  | tail _ e ih =>
    obtain ⟨i,r,u,rfl⟩ := ih
    obtain ⟨_,j,x,y⟩ := step ord h b r ((Nat.zero_le _).trans_lt (edge_lt vF e)) k
    obtain ⟨v,t,rfl⟩ := Option.map_eq_some_iff.mp ((y _).mp e)
    exact ⟨_,j _ t,u.tail ((x _).mpr t),rfl⟩

theorem Place.begin (h : Place R E F c z u v g m us) (w : 0 < k) (l : k ≤ (parents F z).length) :
    Live u (cutStart E c k) ∧ cutStart F z k = g (cutStart E c k) := by
  obtain ⟨e,a⟩ := h.slot (Before.refl _ _ _) (k-1)
  have y := h.len
  have t := List.getElem?_eq_getElem (by omega : k-1 < (parents E c).length)
  rw [cutStart,cutStart,if_neg w.ne',if_neg w.ne',e,t]
  exact ⟨a _ t,rfl⟩

theorem bank_next (b : Bank R E F c z s t f) (a : Before s t f u v g) (x y : ColAddr)
    (p : ℕ) (l : Live s p) (hp : 0 < g p) : ∃ o w s' t' f' n es,
    (underCol c x).resolve 0 p = some o ∧ (underCol z y).resolve 0 (g p) = some w ∧
    Before s' t' f' u v g ∧ Place R E F o w s' t' f' n es ∧ port (dst f' es) = none ∧
    (∀ j, w.container (underCol z y) = some ⟨w,j⟩ → o.container (underCol c x) = some ⟨o,j⟩) := by
  obtain ⟨o,w,s',t',f',n,es,r,v,e,h,k,i⟩ := b p l (by rw [a.eq _ l] at hp;exact hp)
  have l₁ := (ColAddr.resolve_spec _ _ _ _).mp r
  have l₂ := (ColAddr.resolve_spec _ _ _ _).mp v
  refine ⟨o,w,s',t',f',n,es,(ColAddr.resolve_spec _ _ _ _).mpr
    ⟨(onStack_underCol _ _ _).mpr (.inl l₁.1),l₁.2⟩,?_,e.trans a,h,k,?_⟩
  · rw [a.eq _ l];exact (ColAddr.resolve_spec _ _ _ _).mpr ⟨(onStack_underCol _ _ _).mpr (.inl l₂.1),l₂.2⟩
  rw [container_underCol_of_onStack l₁.1,container_underCol_of_onStack l₂.1];exact i

theorem Bank.skip (b : Bank R E F c z s t f) (i j : ℕ) :
    Bank R E F (underCol c (outer i)) (underCol z (outer j)) (skip s i) (skip t j) f := by
  intro p h hp
  exact bank_next b ⟨by simp,by simp [R5ZZoneBTRun.skip],
    fun _ l => l.append _,fun _ _ => rfl⟩ _ _ p (unskip h) hp

theorem Bank.push (b : Bank R E F c z s t f) (l : Place R E F c z s t f n es)
    (k : port (dst f es) = none) {x : ColAddr}
    (h : x = outer 1 ∨ ∃ i, x = R5ZRenameBTFull.down i) : Bank R E F (underCol c x) (underCol z x)
      (s ++ [some n]) (t ++ [some n]) (extend s t f) := by
  have a : Before s t f (s ++ [some n]) (t ++ [some n]) (extend s t f) :=
    ⟨by simp,by simp,fun _ t => t.append _,fun _ h => if_pos h.lt⟩
  intro p u hp
  rcases u.split with e|rfl
  · exact bank_next b a _ _ _ e hp
  rw [extend,if_neg (lt_irrefl _)]
  refine ⟨c,z,s,t,f,n,es,?_,?_,a,l,k,?_⟩
  · rw [← l.old];rcases h with rfl|⟨i,rfl⟩
    · exact same_resolve _ (Nat.lt_succ_self _)
    exact EntryAddr.resolve_host (e:=⟨c,i⟩) (List.prefix_refl _)
  · rw [← l.new];rcases h with rfl|⟨i,rfl⟩
    · exact same_resolve _ (Nat.lt_succ_self _)
    exact EntryAddr.resolve_host (e:=⟨z,i⟩) (List.prefix_refl _)
  intro j r
  have g := ((ColAddr.container_spec _ _ _).mp r).2
  rcases h with rfl|⟨i,rfl⟩
  · have y := g.length_le;simp [EntryAddr.heightPath,underCol] at y
  have t : z.container (underCol z (R5ZRenameBTFull.down i)) = some ⟨z,i⟩ :=
    (ColAddr.container_spec _ _ _).mpr ⟨rfl,List.prefix_refl _⟩
  obtain rfl := congrArg EntryAddr.idx (Option.some.inj (t.symm.trans r))
  exact (ColAddr.container_spec _ _ _).mpr ⟨rfl,List.prefix_refl _⟩
end R5ZRaiseNativeBT
