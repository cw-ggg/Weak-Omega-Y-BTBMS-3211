import R5ZFeeStarLoan
/-! 根自身无 CopyAt。若最高行已越过，首子不能被它吞掉。否则两根末行相同。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY Fee OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {x q d i j m n : ℕ} {g h H P : Addr}
local notation "μ" => push q d

def Collected (A : Table) (stop : ℕ → ℕ) (i x : ℕ) :=
  ∃ m H, LastPaid A i m H ∧ 0 < H.deg ∧ Full A stop i x H

theorem collected_at {stop : ℕ → ℕ} (p : LastPaid A i m H) :
    Collected A stop i x ↔ 0 < H.deg ∧ Full A stop i x H := by
  refine ⟨?_,fun e => ⟨m,H,p,e⟩⟩
  rintro ⟨_,_,k,e⟩
  rwa [← (k.unique p).2]

theorem no_collection {stop : ℕ → ℕ} (y : A g i x)
    (v : ∀ ⦃m h⦄, A h m i → h < g) : ¬ Collected A stop i x := by
  rintro ⟨m,H,p,_,_,r⟩
  obtain ⟨_,_,a,_,_,b⟩ := (owner_band p).mp r
  exact (v p.paid.1).not_ge ((a.high y).trans b)

theorem Window.entry (w : Window A B q d h) (k : A H m q) : B H m (q+d) :=
  (w.last.eq (Table.lt k)).mpr ((w.same w.last.earlier).mp k)

theorem Window.root_high (w : Window A B q d h) (p : LastPaid A q m H) (k : h < H) :
    LastPaid B (q+d) m H := by
  have l := w.last.earlier
  have z : ∀ ⦃j g⦄, q ≤ j → B g j (q+d) → g < H :=
    fun ⦃_ _⦄ a y => w.last.gap w.ord ((w.same.loc l).mp (Table.dest p.paid.1))
      (fun t => k.not_ge (w.top.high t)) a y
  refine ⟨⟨w.entry p.paid.1,?_⟩,?_⟩
  · intro j e
    rcases lt_or_ge j q with u|u
    · exact p.paid.2 ((w.same l).mpr ((w.last.eq u).mp e))
    exact (lt_irrefl _ (z u e)).elim
  intro j g e
  rcases lt_or_ge j q with u|u
  · exact p.high ((w.same l).mpr ((w.last.eq u).mp e))
  exact (z u e).le

theorem Window.root_move (w : Window A B q d h) (t : q < x) (k : x ≤ q+d)
    {stop stop' : ℕ → ℕ} (m : stop' (q+d) = stop q+d) :
    Collected B stop' (q+d) (x+d) ↔ Collected A stop q x := by
  have l := w.last.earlier
  have b := Nat.lt_succ_of_le k
  by_cases old : ∃ i H, LastPaid A q i H ∧ h < H
  · obtain ⟨i,H,p,u⟩ := old
    rw [collected_at p,collected_at (w.root_high p u),← full_move w.slide b t le_rfl m,
      early_map p.paid.1 (Table.lt p.paid.1)]
  by_cases a : Direct A q x
  · obtain ⟨g,y,e⟩ := w.over a k
    have low : ∀ ⦃i H⦄, A H i q → H < g := by
      intro i H o
      obtain ⟨_,_,p,u⟩ := lastPaid o
      exact u.trans_lt ((le_of_not_gt fun w => old ⟨_,_,p,w⟩).trans_lt e)
    have y' := w.slide.carry b y
    rw [push_at,push_right t.le] at y'
    refine iff_of_false (no_collection y' ?_) (no_collection y low)
    intro i H o
    apply lt_of_lt_of_le _ (Failure.raised g q d)
    rcases lt_or_ge i q with u|u
    · exact low ((w.same l).mpr ((w.last.eq u).mp o))
    exact w.last.gap w.ord ((w.same.loc l).mp (Table.loc y))
      (fun r => e.not_ge (w.top.high r)) u o
  have r := direct w.slide b t q
  rw [push_at] at r
  exact iff_of_false (fun ⟨_,_,_,_,_,o⟩ => a (r.mp o.1)) (fun ⟨_,_,_,_,_,o⟩ => a o.1)

theorem inner_move (s : A.Slide B q d n) (l : x < n) (k : q < i) (y : i < x)
    (c : CopyAt A B q d i) {stop stop' : ℕ → ℕ} (m : stop' (i+d) = stop i+d) :
    Collected B stop' (i+d) (x+d) ↔ Collected A stop i x := by
  obtain ⟨_,e⟩ := c.root
  obtain ⟨_,_,p,_⟩ := lastPaid e
  rw [collected_at p,collected_at ((peak_iff c).mpr p),Addr.deg_map,
    full_move s l (k.trans y) k.le m]

theorem no_first_loan (u : A.BelowCol q (q+1)) : ¬ Borrow A (q+1) := by
  rw [Borrow,Nat.add_sub_cancel]
  rintro ⟨i,_,_,_,⟨j,r,_⟩,a⟩
  have b := (a.1.2 u).trans_lt r.1.1.left
  exact b.not_ge (r.2.elim Eq.le (fun t => t.left.le))
end R5Z.Failure.FeeStar
