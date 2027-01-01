import R5ZTipExtendRename

namespace R5ZTipExtend
open R5Z.Cantor (Named)
open R5ZTipStruct (Tip Tree Packet)
open R5ZTipCompress (Shape push)
open R5ZTipOrder
variable {X : Type} [LinearOrder X] [SizeOf X] {A : Book X} {S : Side X}
  {t : Tip X} {a b : Packet X} {s r : Named ℕ X} {l : List (Tree X)} {x : X}

omit [LinearOrder X] [SizeOf X] in
theorem tree_valid (i : (Valid S).tip t) (j : (Valid S).packet a) :
    (Valid S).tree (.mk t a) := by
  obtain ⟨m,u⟩ := i
  obtain ⟨n,v⟩ := j
  exact ⟨max m n + 1,(mono S (le_max_left m n)).tip u,(mono S (le_max_right m n)).packet v⟩

theorem shape_valid (h : Shape A.cost a s) (i : Covered A.pool a) : (Valid A.side).packet a := by
  induction h with
  | tail => exact ⟨1,by intro _ e;cases e⟩
  | @node t a b s r _ _ ih jh =>
    rw [covered_push] at i
    obtain ⟨n,v⟩ := tree_valid (A.good _ i.1) (ih i.2.1)
    obtain ⟨m,u⟩ := jh i.2.2
    cases b with
    | mk l x =>
      cases m with
      | zero => exact False.elim u
      | succ m =>
        refine ⟨max n m + 1,?_⟩
        intro y e
        rcases List.mem_cons.mp e with rfl|e
        · exact (mono A.side (le_max_left n m)).tree v
        exact (mono A.side (le_max_right n m)).tree (u y e)

theorem top (h : Shape A.cost a s) (i : Covered A.pool a) (j : t ∈ A.pool)
    (q : ∀ k ∈ s.heads, k ≤ A.cost t) : Top A.side t a := by
  cases a with
  | mk l x =>
    intro u b e
    have m : u ∈ (Packet.mk l x).walk (fun k => [k]) (fun _ => []) := by
      rw [Packet.walk]
      exact List.mem_append_left _ (List.mem_flatten.mpr ⟨_,List.mem_map_of_mem e,by simp [Tree.walk]⟩)
    have k := key_same A.native.sound A.good (i m) j
    rw [← h.data.1] at q
    exact (q _ (List.mem_map_of_mem m)).lt_or_eq.imp k.1.mpr k.2.mpr

theorem before_all {u v : Tree X} (o : Sound S) (i : (Valid S).tree u)
    (j : (Valid S).packet (.mk (v::l) x)) (d : Desc S (v::l)) (p : trees S v u ∨ v = u) :
    Desc S (u::v::l) := by
  obtain ⟨n,h⟩ := j
  cases n with
  | zero => exact False.elim h
  | succ n =>
    refine List.pairwise_cons.mpr ⟨?_,d⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact p
    rcases (List.pairwise_cons.mp d).1 y m with q|rfl
    · rcases p with r|rfl
      · exact .inl (o.lines.tree.tr ⟨n,h _ (.tail _ m)⟩ ⟨n,h _ (.head _)⟩ i q r)
      exact .inl q
    exact p

theorem desc (h : Shape A.cost a s) (k : Shape A.cost (.mk l x) r)
    (i : Covered A.pool a) (j : Covered A.pool (.mk l x)) (m : t ∈ A.pool)
    (q : Named.Next (A.cost t) s r) (d : Desc A.side l) : Desc A.side (.mk t a :: l) := by
  have v := shape_valid k j
  generalize eq : Packet.mk l x = b at k j v
  cases k with
  | tail => cases eq;exact List.pairwise_singleton _ _
  | @node u b c z w g _ =>
    cases c;cases eq
    rw [covered_push] at j
    have f := key_same A.native.sound A.good j.1 m
    have e := shape_same A.native.sound A.good g h j.2.1 i
    apply before_all A.native.sound (tree_valid (A.good _ m) (shape_valid h i)) v d
    rw [tree_eq,Tree.mk.injEq]
    rcases q with q|⟨q,r|r⟩
    · exact .inl (.inl (f.1.mpr q))
    · exact .inr ⟨f.2.mpr q,e.2.mpr r⟩
    exact .inl (.inr ⟨f.2.mpr q,e.1.mpr r⟩)

/-- 读回的有序二叉片给出逐层同胞非增和直接子头上界。 -/
theorem low (h : Shape A.cost a s) (i : Covered A.pool a) (q : Named.Ordered s) :
    Low A.side a := by
  induction h with
  | tail => exact .mk .nil (by intro _ _ e;cases e) (by intro _ _ e;cases e)
  | @node t a b s r h k ih jh =>
    rw [covered_push] at i
    cases q with
    | node f g c n =>
      cases b
      cases jh i.2.2 g with
      | mk d kids cap =>
        refine .mk (desc h k i.2.1 i.2.2 i.1 n d) ?_ ?_
        · intro u v e
          rcases List.mem_cons.mp e with e|e
          · cases e;exact ih i.2.1 f
          exact kids _ _ e
        intro u v e
        rcases List.mem_cons.mp e with e|e
        · cases e;exact top h i.2.1 i.1 c
        exact cap _ _ e
end R5ZTipExtend
