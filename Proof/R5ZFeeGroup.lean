import R5ZFeeCeiling
/-! 紧后孩子首个同父段。在最大要求 g 前剥离它自己的自由组。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table
open Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {H h g : Addr}
  {r m u x i k : ℕ} {M : Sheet α}

theorem direct_paid (b : A g r (r+1)) : Pays (col A (r+1)) g r :=
  ⟨b,fun ⦃_⦄ y => Nat.lt_succ_iff.mp (Table.lt y)⟩

theorem at_child (v : A g r (r+1)) (l : h ≤ g) : A h h.q (r+1) ↔ A h r (r+1) := by
  refine ⟨fun b => Table.lower v ?_ l,Table.root⟩
  exact (Table.localize v (Nat.lt_succ_iff.mp (Table.lt b)) l).mpr b

theorem child_end (s : SlotMax A (r+1) r g) :
    block A r (r+1) = (front A (r+1) g).map Prod.fst ++ [g] := by
  apply List.Pairwise.eq_of_mem_iff (block_sorted _ _ _)
  · apply List.pairwise_append.mpr
    refine ⟨front_sorted _ _ _,by simp,fun b t u y => ?_⟩
    obtain rfl := List.mem_singleton.mp y
    exact (row_bit.mp t).2
  intro h
  rw [block_mem,List.mem_append,row_bit,List.mem_singleton]
  exact ⟨fun e => (s.high e.1).eq_or_lt.elim Or.inr (fun t => .inl ⟨Table.root e.1,t⟩),
    fun e => direct_paid (e.elim (fun y => (at_child s.bit y.2.le).mp y.1) (fun t => t ▸ s.bit))⟩

/-- 正次 g 实付时，它的首低位也在本父上。 -/
theorem low_paid (v : A g r (r+1)) (z : 0 < g.deg) :
    A (low g r) r (r+1) ∧ low g r < g ∧ (low g r).q = r ∧ (low g r).deg = 0 := by
  rcases (Table.loc v).atCol with w|⟨P,d,rfl,_⟩
  · rw [low.eq_def,if_pos (Table.lt w)]
    have l := Addr.tip_lt g r 0
    exact ⟨Table.lower v (Loc.after w ((Addr.permits_iff (Table.pos w)).mpr z)) l.le,l,rfl,rfl⟩
  rw [low.eq_def,Addr.q_tip,if_neg (lt_irrefl _)]
  have l := Addr.tip_right P r (show 0 < d from z)
  refine ⟨Table.lower v ?_ l.le,l,rfl,rfl⟩
  rcases (Table.loc v).prefix with rfl|w
  · exact Loc.head _ _ _
  exact Loc.after w ((Addr.permits_iff (Table.pos w)).mpr
    (Nat.zero_lt_of_lt ((Addr.permits_iff (Table.pos w)).mp (Table.valid v).2.2)))

theorem between (b : A g r (r+1)) (v : A h r (r+1)) (l : low g r ≤ h) (u : h < g) :
    h = low g r ∨ 0 < h.deg ∧ h.deg < g.deg := by
  have base : ∃ P, P.Valid ∧ P.size ≤ r ∧ low g r = P.tip r 0 ∧ (g = P ∨ g = P.tip r g.deg) := by
    rcases (Table.loc b).atCol with w|⟨P,n,rfl,_⟩
    · rw [low.eq_def,if_pos (Table.lt w)]
      exact ⟨_,Table.valid w,(Addr.size_eq (Table.pos w)).trans_le (Table.lt w),rfl,.inl rfl⟩
    rw [low.eq_def,Addr.q_tip,if_neg (lt_irrefl _)]
    exact ⟨_,(Table.valid b).1,(Table.valid b).2.1,rfl,.inr rfl⟩
  obtain ⟨P,vp,sp,e,z⟩ := base
  rw [e] at l ⊢
  have gp := z.elim Eq.le (fun t => t.trans_le (Addr.tip_lt _ _ _).le)
  have hp := u.trans_le gp
  rcases (Table.loc v).atCol with w|⟨T,d,rfl,_⟩
  · exact (l.not_gt (Addr.lt_tip (Table.valid w) ((Addr.size_eq (Table.pos w)).trans_le
      (Table.lt w)) hp 0)).elim
  have f := Table.valid v
  have eq := le_antisymm (le_of_not_gt fun y => hp.not_ge
    (Addr.lt_tip vp sp y d).le) (Addr.base_mono f.1 f.2.1 l)
  subst T
  by_cases t : d = 0
  · subst d; exact .inl rfl
  right;refine ⟨Nat.pos_of_ne_zero t,?_⟩
  rcases z with rfl|z
  · exact (Addr.permits_iff (Table.pos b)).mp f.2.2
  exact lt_of_not_ge fun t => u.not_ge (z.trans_le (t.eq_or_lt.elim
    (fun k => (congrArg (Addr.tip _ _) k).le) (fun k => (Addr.tip_right _ _ k).le)))

theorem current_main (s : SlotMax A (r+1) r g) (t : 0 < g.deg) :
    main A (r+1) (low g r) = some g := by
  have q := (low_paid s.bit t).2.2.1
  apply main_some.mpr
  refine ⟨⟨by rw [q];exact direct_paid s.bit,t,by rw [q]⟩,?_⟩
  intro h y
  have v := y.1.1
  rw [q] at v
  exact s.high v

theorem current_charge (M : Sheet α) (s : SlotMax A (r+1) r g) (t : 0 < g.deg) :
    chargedRow M A (r+1) (low g r) = M.issue A (r+1) (low g r) := by
  obtain ⟨_,_,u,y⟩ := low_paid s.bit t
  have c : cover A r (r+1) = some (r+1) := cover_some.mpr
    ⟨⟨⟨_,s.bit⟩,fun ⦃_⦄ b => Nat.lt_succ_iff.mp b.left⟩,.inl rfl⟩
  rw [chargedRow,Sheet.nominal,if_pos y,Sheet.old,u,c]

theorem group_split (M : Sheet α) (s : SlotMax A (r+1) r g) (t : 0 < g.deg) :
    ∃ V, before M A (r+1) g = before M A (r+1) (low g r) ++ M.issue A (r+1) (low g r) :: V ∧
      ∀ a ∈ V, a < pureFee g.deg := by
  obtain ⟨v,b,_⟩ := low_paid s.bit t
  let L := (front A (r+1) g).map Prod.fst
  have o : L.Pairwise (· < ·) := front_sorted _ _ _
  obtain ⟨X,Y,e⟩ := List.append_of_mem (show low g r ∈ L from row_bit.mpr ⟨Table.root v,b⟩)
  rw [e] at o
  obtain ⟨ox,oy,c⟩ := List.pairwise_append.mp o
  have y := (List.pairwise_cons.mp oy).1
  have eq : X = (front A (r+1) (low g r)).map Prod.fst := by
    apply ox.eq_of_mem_iff (front_sorted _ _ _)
    intro h
    rw [row_bit]
    constructor
    · intro m
      have w : h ∈ L := e ▸ (List.mem_append_left _ m)
      exact ⟨(row_bit.mp w).1,c _ m _ List.mem_cons_self⟩
    rintro ⟨u,k⟩
    have w : h ∈ L := row_bit.mpr ⟨u,k.trans b⟩
    rw [e] at w
    exact (List.mem_append.mp w).resolve_right (fun z => (List.mem_cons.mp z).elim k.ne
      (fun z => k.asymm (y _ z)))
  refine ⟨Y.map (chargedRow M A (r+1)),?_,?_⟩
  · change L.map _ = _
    rw [e,eq,List.map_append,List.map_cons,current_charge M s t];rfl
  intro a w
  obtain ⟨h,n,rfl⟩ := List.mem_map.mp w
  have k : h ∈ L := by rw [e];exact List.mem_append_right _ (List.mem_cons_of_mem _ n)
  obtain ⟨v,u⟩ := row_bit.mp k
  have m := ((between s.bit ((at_child s.bit u.le).mp v) (y _ n).le u).resolve_left (y _ n).ne')
  rw [chargedRow,Sheet.nominal,if_neg m.1.ne']
  exact Prod.Lex.lt_iff.mpr (.inl m.2)

theorem before_gross (M : Sheet α) (s : SlotMax A (r+1) r g) (t : 0 < g.deg) :
    reduce ((block A r (r+1)).map (chargedRow M A (r+1))) =
      credit (reduce (before M A (r+1) (low g r))) [pureFee g.deg] := by
  obtain ⟨V,e,y⟩ := group_split M s t
  rw [child_end s,List.map_append,List.map_singleton]
  change reduce (before M A (r+1) g ++ [_]) = _
  have eq : chargedRow M A (r+1) g = pureFee g.deg := if_neg t.ne'
  rw [eq,e,List.append_assoc,reduce_split,reduce_cap]
  exact List.forall_mem_cons.mpr ⟨by rw [Sheet.issue,current_main s t];exact private_lt t _,y⟩
end
end R5Z.Fee
