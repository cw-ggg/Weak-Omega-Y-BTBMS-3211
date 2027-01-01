import R5ZRaiseImageBTKeep
set_option maxHeartbeats 2300000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRaiseNativeBT (Place Height Bank key_cmp forest_cmp cursor_at suffix_cmp)
open R5ZRenameBTFull (Before cursorAt Trail Ticket Rule Law Head Lead Above Cover past past_num col_mem in_height in_return high_ticket base_step)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r a p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

-- 按 R5ZRaiseNativeBTPath 的 bank_next 传递双向宿主关系。
theorem mirror_next (b : Mirror R E F c z s t f) (a : Before s t f u v g) (x y : ColAddr)
    (p : ℕ) (l : Live s p) (hp : 0 < p) : ∃ o w s' t' f' n es,
    (underCol c x).resolve 0 p = some o ∧ (underCol z y).resolve 0 (g p) = some w ∧
    Before s' t' f' u v g ∧ Place R E F o w s' t' f' n es ∧ port (dst f' es) = none ∧
    (1 < p → trigger true (src es) = none ∧ ∀ e ∈ es, 0 < e.1) ∧
    (∀ j, w.container (underCol z y) = some ⟨w,j⟩ → o.container (underCol c x) = some ⟨o,j⟩) ∧
    (∀ j, o.container (underCol c x) = some ⟨o,j⟩ → w.container (underCol z y) = some ⟨w,j⟩) := by
  obtain ⟨o,w,s',t',f',n,es,r,v,e,h,k,gc,i⟩ := b p l hp
  have l₁ := (ColAddr.resolve_spec _ _ _ _).mp r
  have l₂ := (ColAddr.resolve_spec _ _ _ _).mp v
  refine ⟨o,w,s',t',f',n,es,(ColAddr.resolve_spec _ _ _ _).mpr
    ⟨(onStack_underCol _ _ _).mpr (.inl l₁.1),l₁.2⟩,?_,e.trans a,h,k,gc,?_⟩
  · rw [a.eq _ l];exact (ColAddr.resolve_spec _ _ _ _).mpr ⟨(onStack_underCol _ _ _).mpr (.inl l₂.1),l₂.2⟩
  rw [container_underCol_of_onStack l₁.1,container_underCol_of_onStack l₂.1];exact i

theorem Mirror.skip (b : Mirror R E F c z s t f) (i j : ℕ) :
    Mirror R E F (underCol c (outer i)) (underCol z (outer j)) (skip s i) (skip t j) f := by
  intro p h hp
  exact mirror_next b ⟨by simp,by simp [R5ZZoneBTRun.skip],
    fun _ l => l.append _,fun _ _ => rfl⟩ _ _ p (unskip h) hp

theorem Mirror.push (b : Mirror R E F c z s t f) (l : Place R E F c z s t f n es)
    (k : port (dst f es) = none) (gc : 1 < s.length → trigger true (src es) = none ∧ ∀ e ∈ es, 0 < e.1) {x : ColAddr}
    (h : x = outer 1 ∨ ∃ i, x = R5ZRenameBTFull.down i) : Mirror R E F (underCol c x) (underCol z x)
      (s ++ [some n]) (t ++ [some n]) (extend s t f) := by
  have a : Before s t f (s ++ [some n]) (t ++ [some n]) (extend s t f) :=
    ⟨by simp,by simp,fun _ t => t.append _,fun _ h => if_pos h.lt⟩
  intro p u hp
  rcases u.split with e|rfl
  · exact mirror_next b a _ _ _ e hp
  rw [extend,if_neg (lt_irrefl _)]
  refine ⟨c,z,s,t,f,n,es,?_,?_,a,l,k,gc,?_⟩
  · rw [← l.old];rcases h with rfl|⟨i,rfl⟩
    · exact same_resolve _ (Nat.lt_succ_self _)
    exact EntryAddr.resolve_host (e:=⟨c,i⟩) (List.prefix_refl _)
  · rw [← l.new];rcases h with rfl|⟨i,rfl⟩
    · exact same_resolve _ (Nat.lt_succ_self _)
    exact EntryAddr.resolve_host (e:=⟨z,i⟩) (List.prefix_refl _)
  have rel (a b : ColAddr) (j) (r : a.container (underCol a x) = some ⟨a,j⟩) :
      b.container (underCol b x) = some ⟨b,j⟩ := by
    have g := ((ColAddr.container_spec _ _ _).mp r).2
    rcases h with rfl|⟨i,rfl⟩
    · have y := g.length_le;simp [EntryAddr.heightPath,underCol] at y
    have t : a.container (underCol a (R5ZRenameBTFull.down i)) = some ⟨a,i⟩ :=
      (ColAddr.container_spec _ _ _).mpr ⟨rfl,List.prefix_refl _⟩
    obtain rfl := congrArg EntryAddr.idx (Option.some.inj (t.symm.trans r))
    exact (ColAddr.container_spec _ _ _).mpr ⟨rfl,List.prefix_refl _⟩
  exact ⟨rel _ _,rel _ _⟩

theorem route_direct (a : InL F) (b : Mirror R E F c z u v g) (h : Link u v g)
    (x : c.num 0 = u.length) (y : z.num 0 = v.length) (zero : Live u 0) (fix : g 0 = 0)
    (one : Live u 1) (same : g 1 = 1) (p : Live u (c.num 0-1)) (e : g (c.num 0-1) = z.num 0-1) :
    Route R E F c z u v g := by
  refine ⟨b,h,x,y,zero,fix,one,same,_,p,R5ZRenameBTFull.direct _,by rw [e];exact .refl,?_,?_⟩
  · intro q j;rw [e];have := parent_lt a.1 j;omega
  intro i o q _ path _;exact .inl path

theorem Route.push (a : InL F) (e : Route R E F c z s t f) (l : Place R E F c z s t f n es)
    (k : port (dst f es) = none) (gc : trigger true (src es) = none ∧ ∀ e ∈ es, 0 < e.1)
    {x : ColAddr} (h : x = outer 1 ∨ ∃ i, x = R5ZRenameBTFull.down i) :
    Route R E F (underCol c x) (underCol z x) (s ++ [some n]) (t ++ [some n]) (extend s t f) := by
  have nx : x.num 0 = 1 := by rcases h with rfl|⟨i,rfl⟩ <;> rfl
  refine route_direct a (e.bank.push l k (fun _ => gc) h) (l.link.push n) ?_ ?_
    (e.zero.append _) (by rw [extend,if_pos e.zero.lt,e.fix])
    (e.one.append _) (by rw [extend,if_pos e.one.lt,e.same]) ?_ ?_
  · simp [num_underCol,nx,l.old]
  · simp [num_underCol,nx,l.new]
  · rw [num_underCol,nx,l.old,Nat.add_sub_cancel];exact ⟨_,List.getElem?_concat_length⟩
  simp [num_underCol,nx,l.old,l.new,extend]
end R5ZRaiseImageBT
