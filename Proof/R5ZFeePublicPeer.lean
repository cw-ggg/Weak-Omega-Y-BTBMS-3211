import R5ZFeeNamedDue
/-! 在底父只能取 L 的主点后，同一早父付过 B 的两列使用相同的旧次行表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {r i x m q j d : ℕ} {A : Table}
    {h g b c H : Addr} {R : Receipts α} {M : Sheet α} {C : Cash α} {stop : ℕ → ℕ}
    {D : List (Slot α)}

theorem Anchors.peer (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x)
    (v : A h m x) (w : A g m j) (a : secondRow < h) (b : secondRow < g) : A publicRow 2 j := by
  obtain ⟨f,t⟩ := s.at_public o v a
  have e := (s.at_public o w b).1
  rcases t.eq_or_lt with rfl|l
  · exact Table.lower w (Loc.head _ _ _) e
  exact (Table.branch w l e).mpr ((Table.branch v l f).mp z)

theorem peer_name (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x)
    (v : A h m x) (w : A g m j) (a : secondRow < h) (b : secondRow < g)
    (l : i ≤ m) (e : i ∈ pathOf A j) : i ∈ pathOf A x := by
  rcases l.lt_or_eq with t|rfl
  · refine path_mem.mpr ⟨t.trans (Table.lt v),?_⟩
    rcases (path_mem.mp e).2 with rfl|⟨u,k⟩
    · exact .inl rfl
    exact .inr ⟨u,(Table.branch v t a.le).mpr ((Table.branch w t b.le).mp k)⟩
  exact (s.supplied o z v a).2

omit [OrderBot α] [LinearOrder α] in
theorem Named.peer (n : Named A j (m+1) D) (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x)
    (v : A h m x) (w : A g m j) (a : secondRow < h) (b : secondRow < g) : Named A x x D := by
  intro t u
  obtain ⟨y,l⟩ := n _ u
  have e := Nat.lt_succ_iff.mp y
  exact ⟨e.trans_lt (Table.lt v),peer_name s o z v w a b e l⟩

theorem Pieces.Issuer.shared (p : Pieces.Issuer A x m H) (d : Direct A x j)
    (l : SlotMax A j x ground) (v : A h i j) (w : ground < h) : i ≤ m := by
  rcases (d.2 ⟨_,v⟩).lt_or_eq with u|rfl
  · by_contra! y
    have n : ¬ A h i x := fun t => y.not_ge (p.direct.2 ⟨_,t⟩)
    obtain ⟨_,_,t,_,e,_⟩ := Table.order l.bit u v n
    exact (y.trans t).not_ge (p.direct.2 ⟨_,e⟩)
  exact (w.not_ge (l.high v)).elim

theorem own_named (p : Pieces.Issuer A x m H) (b g : Addr) (e : m ∈ pathOf A x) :
    Named A x x (privateBill R A x b g) := by
  rw [privateBill,whole_same p,account_hand]
  intro t u
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
  exact ⟨p.direct.1.left,e⟩
end
end R5Z.Fee
