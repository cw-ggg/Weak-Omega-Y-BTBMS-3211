import R5ZTipStructLocal

namespace R5ZTipStruct
variable {X Y : Type} [SizeOf X]

structure Valid (a : Codec X) (b : Codec Y) (f : Pass X Y) (g : Pass Y X)
    (p : Scope X) (q : Scope Y) (m n : ℕ) : Prop where
  tip : ∀ t, p.tip t → sizeOf t < n →
    Round p q f g (stage a b f m n).convertTip (stage b a g m n).convertTip
      (Tip.support a.leaves) (Tip.support b.leaves) t
  tree : ∀ t, p.tree t → sizeOf t < n →
    Round p q f g (stage a b f m n).cross (stage b a g m n).cross
      (Tree.support a.leaves) (Tree.support b.leaves) t
  packet : ∀ u, p.packet u → sizeOf u < n →
    Round p q f g (stage a b f m n).change (stage b a g m n).change
      (Packet.support a.leaves) (Packet.support b.leaves) u

variable {a : Codec X} {b : Codec Y} {f : Pass X Y} {g : Pass Y X}
  {p : Scope X} {q : Scope Y} {m n : ℕ}
  (law : Law a b f g p q m) (ih : Valid a b f g p q m n)
include law ih

theorem odd_step {j : ℕ} {c : List (ℕ × Packet X)} {h : List (Tree X)}
    (ok : p.tip (.odd j c h)) (lt : sizeOf (Tip.odd j c h) < n + 1) :
    Round p q f g (tipStep a b f m (stage a b f m n)) (tipStep b a g m (stage b a g m n))
      (Tip.support a.leaves) (Tip.support b.leaves) (.odd j c h) := by
  rw [Tip.odd.sizeOf_spec] at lt
  obtain ⟨u,d,h₁,h₂,cu,su,_⟩ := round_batch (l := c) fun r e =>
    round_price (a := a) (b := b) (ih.packet r.2 (law.charges ok r e) (by
      have t := List.sizeOf_lt_of_mem e
      cases r; rw [Prod.mk.sizeOf_spec] at t; dsimp; omega))
  obtain ⟨v,k,h₃,h₄,cv,sv,_⟩ := round_batch (l := h) fun t e =>
    ih.tree t (law.high ok t e) (by have := List.sizeOf_lt_of_mem e; omega)
  refine ⟨u ++ v,.odd j d k,?_,?_,cu.append cv,?_⟩
  · simp [tipStep,seq,h₁,h₃]
  · simp [tipStep,seq,h₂,h₄]
  · intro i; simp only [Tip.support,← List.flatMap_def,List.mem_append,su,sv]

theorem tree_step {t : Tip X} {l : Packet X}
    (ok : p.tree (.mk t l)) (lt : sizeOf (Tree.mk t l) < n + 1) :
    Round p q f g (crossStep (stage a b f m n)) (crossStep (stage b a g m n))
      (Tree.support a.leaves) (Tree.support b.leaves) (.mk t l) := by
  rw [Tree.mk.sizeOf_spec] at lt
  obtain ⟨u,d,h₁,h₂,cu,su⟩ := ih.tip t (law.tree ok).1 (by omega)
  obtain ⟨v,k,h₃,h₄,cv,sv⟩ := ih.packet l (law.tree ok).2 (by omega)
  refine ⟨u ++ v,.mk d k,?_,?_,cu.append cv,?_⟩
  · simp [crossStep,seq,h₁,h₃]
  · simp [crossStep,seq,h₂,h₄]
  · intro i; simp only [Tree.support,List.mem_append,su,sv]

theorem packet_step {kids : List (Tree X)} {x : X}
    (ok : p.packet (.mk kids x)) (lt : sizeOf (Packet.mk kids x) < n + 1) :
    Round p q f g (changeStep f (stage a b f m n)) (changeStep g (stage b a g m n))
      (Packet.support a.leaves) (Packet.support b.leaves) (.mk kids x) := by
  rw [Packet.mk.sizeOf_spec] at lt
  obtain ⟨u,d,h₁,h₂,cu,su,_⟩ := round_batch (l := kids) fun t e =>
    ih.tree t (law.kids ok t e) (by have := List.sizeOf_lt_of_mem e; omega)
  obtain ⟨y,h₃,h₄,sv⟩ := law.small ok
  refine ⟨u,.mk d y,?_,?_,cu,?_⟩
  · simp [changeStep,seq,h₁,h₃]
  · simp [changeStep,seq,h₂,h₄]
  · intro i; simp only [Packet.support,← List.flatMap_def,List.mem_append,su,sv]

/-- 同一 `m` 贯穿所有 atom。内头最后调用一次，换侧后的字典仍按原下标取名。 -/
theorem even_step {k : Grade} {x : X} {w : List (Packet X)}
    (ok : p.tip (.even k x w)) (lt : sizeOf (Tip.even k x w) < n + 1) :
    Round p q f g (tipStep a b f m (stage a b f m n)) (tipStep b a g m (stage b a g m n))
      (Tip.support a.leaves) (Tip.support b.leaves) (.even k x w) := by
  rw [Tip.even.sizeOf_spec] at lt
  obtain ⟨h,atoms,r,o,e⟩ := law.pack ok
  obtain ⟨u,names,h₁,h₂,cu,su,len⟩ := round_batch (l := atoms) fun t v =>
    ih.tip t (law.atom ok t ((r.cover t).mp v)) (by
      have := collect_small ((r.cover t).mp v); omega)
  obtain ⟨z,h₃,h₄,d,sv⟩ := law.head h e
  have range (i : ℕ) (l : m ≤ i) : i ∈ b.headLeaves z ↔ i < m + names.length := by
    rw [len,← sv i,r.high i l]
  have ord := batch_order (rel := q.less) h₁ o fun t et v ev l =>
    law.order ok t ((r.cover _).mp et) v ((r.cover _).mp ev) l n
  obtain ⟨y,v,s⟩ := law.unpack k z names d ord (batch_nodup h₂ r.unique) range
  refine ⟨u ++ [(h,z)],.even k y v,?_,?_,cu.append ?_,?_⟩
  · simp [tipStep,seq,r.read,h₁,h₃,s.write]
  · simp [tipStep,seq,s.read,h₂,h₄,r.write]
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨e,d,h₃,h₄⟩
  · intro i; rw [r.split,s.split,su,sv]

omit ih

theorem valid (n : ℕ) : Valid a b f g p q m n := by
  induction n with
  | zero => constructor <;> intros <;> omega
  | succ n prev =>
    constructor
    · rintro (_|⟨j,c,h⟩|⟨k,x,w⟩) ok lt
      · exact ⟨[],.dual,rfl,rfl,by simp [Calls],by simp [Tip.support]⟩
      · exact odd_step law prev ok lt
      · exact even_step law prev ok lt
    · rintro ⟨t,l⟩ ok lt; exact tree_step law prev ok lt
    · rintro ⟨kids,x⟩ ok lt; exact packet_step law prev ok lt

theorem round_forest {l : List (Tree X)} (ok : ∀ t ∈ l, p.tree t) (lt : sizeOf l < n) :
    Round p q f g (forest a b f m n) (forest b a g m n)
      (List.flatMap (Tree.support a.leaves)) (List.flatMap (Tree.support b.leaves)) l := by
  obtain ⟨u,r,h₁,h₂,c,s,_⟩ := round_batch (l := l) fun t v =>
    (valid law n).tree t (ok t v) ((List.sizeOf_lt_of_mem v).trans lt)
  exact ⟨u,r,h₁,h₂,c,s⟩

/-- 两端分别按各自总头的真实支撑取起点。 -/
theorem resolve_inverse {h : X} {z : Y} {l : List (Tree X)}
    (start : m = fresh (a.headLeaves h)) (same : ∀ i, i ∈ a.headLeaves h ↔ i ∈ b.headLeaves z)
    (ok : ∀ t ∈ l, p.tree t) (lt : sizeOf l < n) :
    Round p q f g (resolveTrees a b f h n) (resolveTrees b a g z n)
      (List.flatMap (Tree.support a.leaves)) (List.flatMap (Tree.support b.leaves)) l := by
  unfold resolveTrees
  rw [← fresh_eq same,← start]
  exact round_forest law ok lt

end R5ZTipStruct
