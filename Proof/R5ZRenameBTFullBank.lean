import R5ZRenameBTFullPath
set_option maxHeartbeats 2000000
namespace R5ZRenameBTFull
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun R5ZRenameBT
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

abbrev down (i : ℕ) : ColAddr := ⟨[(0,i)],0⟩

theorem Before.trans {s' t' : Forward} {f' : ℕ → ℕ} (a : Before s t f u v g)
    (b : Before u v g s' t' f') : Before s t f s' t' f' :=
  ⟨a.left.trans b.left,a.right.trans b.right,fun _ h => b.live _ (a.live _ h),
    fun _ h => (b.eq _ (a.live _ h)).trans (a.eq _ h)⟩

theorem bank_next (b : Bank R E F c z s t f) (a : Before s t f u v g) (x y : ColAddr)
    (p : ℕ) (l : Live s p) : ∃ o w s' t' f' n es,
    (underCol c x).resolve 0 p = some o ∧ (underCol z y).resolve 0 (g p) = some w ∧
    Before s' t' f' u v g ∧ Place R E F o w s' t' f' n es ∧ port (dst f' es) = none ∧
    (∀ j, w.container (underCol z y) = some ⟨w,j⟩ → o.container (underCol c x) = some ⟨o,j⟩) := by
  obtain ⟨o,w,s',t',f',n,es,r,v,e,h,k,i⟩ := b p l
  have l₁ := (ColAddr.resolve_spec _ _ _ _).mp r
  have l₂ := (ColAddr.resolve_spec _ _ _ _).mp v
  refine ⟨o,w,s',t',f',n,es,(ColAddr.resolve_spec _ _ _ _).mpr
    ⟨(onStack_underCol _ _ _).mpr (.inl l₁.1),l₁.2⟩,?_,e.trans a,h,k,?_⟩
  · rw [a.eq _ l];exact (ColAddr.resolve_spec _ _ _ _).mpr ⟨(onStack_underCol _ _ _).mpr (.inl l₂.1),l₂.2⟩
  rw [container_underCol_of_onStack l₁.1,container_underCol_of_onStack l₂.1];exact i

theorem Bank.skip (b : Bank R E F c z s t f) (i j : ℕ) :
    Bank R E F (underCol c (outer i)) (underCol z (outer j)) (skip s i) (skip t j) f := by
  intro p h
  exact bank_next b ⟨by simp,by simp [R5ZZoneBTRun.skip],
    fun _ l => l.append _,fun _ _ => rfl⟩ _ _ p (unskip h)

theorem Bank.push (b : Bank R E F c z s t f) (l : Place R E F c z s t f n es)
    (k : port (dst f es) = none) {x : ColAddr}
    (h : x = outer 1 ∨ ∃ i, x = down i) : Bank R E F (underCol c x) (underCol z x)
      (s ++ [some n]) (t ++ [some n]) (extend s t f) := by
  have a : Before s t f (s ++ [some n]) (t ++ [some n]) (extend s t f) :=
    ⟨by simp,by simp,fun _ t => t.append _,fun _ h => if_pos h.lt⟩
  intro p u
  rcases u.split with e|rfl
  · exact bank_next b a _ _ _ e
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
  have t : z.container (underCol z (down i)) = some ⟨z,i⟩ :=
    (ColAddr.container_spec _ _ _).mpr ⟨rfl,List.prefix_refl _⟩
  obtain rfl := congrArg EntryAddr.idx (Option.some.inj (t.symm.trans r))
  exact (ColAddr.container_spec _ _ _).mpr ⟨rfl,List.prefix_refl _⟩
end R5ZRenameBTFull
