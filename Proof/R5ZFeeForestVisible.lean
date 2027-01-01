import R5ZFeeForestRanges
/-! 每个严格私片的直接树根都可见。在后副列，只要从首副列到其首后裔的返回通过。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {x y i j u v m f q d r : ℕ} {g h : Addr} {s : Symbol}

structure Place (A : Table) (m u v : ℕ) : Prop where
  block : RootRange A (records A u) u v
  base : 2 ≤ m
  before : m < u
  old : ∀ ⦃x⦄, u < x → x < v → A ground m x
  weak : ∀ ⦃x i g⦄, u < x → x < v → m ≤ i → i ≤ u → A g i x → g ≤ ground

theorem Place.direct (p : Place A m u v) (b : i < v) (e : Direct A u i) : SlotMax A i u ground := by
  obtain ⟨h,k⟩ := e.1
  have l := p.weak e.1.left b p.before.le le_rfl k
  rw [le_antisymm l (ground_le (Table.valid k))] at k
  exact ⟨k,fun ⦃_⦄ z => p.weak e.1.left b p.before.le le_rfl z⟩

theorem Place.visible (p : Place A m u v) (b : i < v) (e : Direct A u i)
    (plus : ℕ → Prop) (stop : ℕ → ℕ) : ¬ Skipped A u plus stop i := by
  have n : ∀ j h, ¬ Owner A j i h := by
    intro j h t
    obtain ⟨d,H,k,pos,_⟩ := owner_iff.mp t
    obtain rfl := le_antisymm (e.2 d.1) (d.2 e.1)
    have l := le_antisymm ((p.direct b e).high k.paid.1) (ground_le (Table.valid k.paid.1))
    rw [l] at pos
    exact lt_irrefl _ pos
  rintro ⟨j,z,rfl|a,_,t⟩
  · rcases t with ⟨_,_,_,_,_,t⟩|⟨_,_,_,_,_,_,t⟩
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at t
      exact n _ _ t
    exact n _ _ t
  exact z.not_ge (e.2 a)

theorem Place.sites (p : Place A m u v) (stop : ℕ → ℕ) :
    (bodySites A stop u v).filter (fun i => decide (Direct A u i)) = roots A u (u+1) v := by
  rw [bodySites,List.filter_filter,roots]
  apply List.filter_congr
  intro i t
  obtain ⟨l,b⟩ := List.mem_range'_1.mp t
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨And.left,fun y => ⟨y,p.visible (by omega) y _ _⟩⟩

theorem Place.start (p : Place A m u v) (b : u+1 < v) (stop : ℕ → ℕ) :
    (bodySites A stop u v).head? = some (u+1) := by
  have e : Direct A u (u+1) := ⟨(p.block.span _).mpr ⟨Nat.lt_succ_self _,b⟩,
    fun ⦃_⦄ t => Nat.lt_succ_iff.mp t.left⟩
  rw [bodySites,show v-(u+1)=v-(u+2)+1 by omega,List.range'_succ,List.filter_cons,
    if_pos (decide_eq_true (p.visible b e _ _))];rfl

/-- 同胞返回只需检查到后一棵真正底树退出前。 -/
def Clear (A : Table) (x y v : ℕ) := ∀ j, j + (y-x) < v → ¬ A.Over x (y-x) j

theorem later_signal (o : A.Ordered) (t : after A f < limit f m h) (p : Issuer A f m h)
    (a : RootRange A (mirror f m h) u v) (z : u+1 < v)
    (k : f+1 < u → ∀ j, j ≤ f+2 → ¬ A.Over (f+1) (u-(f+1)) j) :
    records A (u+1) < signal u m := by
  have b := ((mirror_iff p).mp a.starts).choose_spec.1
  have d := b.direct.1.left
  have w := a.bound
  have l := (test_two (by omega : f+2 < A.n) m h).mp t
  rcases (show f+1 ≤ u from d).eq_or_lt with rfl|r
  · exact (l.resolve_left a.starts.not_lt).2
  have y := record_before o r (fun ⦃_ _⦄ y => Nat.lt_succ_iff.mpr (b.direct.2 ⟨_,y⟩))
  obtain ⟨e,c⟩ := l.resolve_left (fun n => n.not_ge (a.starts.symm.trans_le y))
  obtain ⟨d',rfl⟩ := Nat.exists_eq_add_of_le r.le
  have eq := record_same (e.trans a.starts.symm)
  have rt : A.Return (f+1) (f+1+d') := fun _ _ _ => by rw [eq]
  have n := k r
  rw [Nat.add_sub_cancel_left] at n
  have v' := before_bad (L:=1) o rt (by omega) n
  rw [forecast,after_cons (by omega : f+1+d'+1 < A.n),after_cons (by omega : f+1+1 < A.n),
    List.map_cons,List.take_succ_cons] at v'
  have z' : records A (f+1+d'+1) ≤ (records A (f+1+1)).map (moved (f+1) d') :=
    (consLe.mp v').elim le_of_lt (fun w => w.1.le)
  apply z'.trans_lt
  have u := map_strict (moved_strict (f+1) d') c
  have m0 := p.direct.1.left.trans (Nat.lt_succ_self _)
  simpa only [signal,List.map_cons,List.map_nil,moved,entry,ofLex_toLex,push_left m0,push_at,
    ground_map (Nat.zero_lt_succ f)] using u

/-- 无需手动标识哪棵是可见的。 -/
theorem place (s : Anchors A) (o : A.Ordered) (p : Issuer A f m h)
    (t : after A f < limit f m h) (a : RootRange A (mirror f m h) u v)
    (k : u+1 < v → f+1 < u → ∀ j, j ≤ f+2 → ¬ A.Over (f+1) (u-(f+1)) j) :
    Place A m u v := by
  have v0 := ((mirror_iff p).mp a.starts).choose_spec.1
  have m0 := p.direct.1.left.trans v0.direct.1.left
  refine ⟨by rw [a.starts];exact a,(s.positive o p.last.paid.1 p.positive).2,m0,
    fun ⦃_⦄ l b => body_ground p a l b,?_⟩
  intro x i g l b y w c
  have z : u+1 < v := by omega
  obtain ⟨_,d⟩ := (a.span _).mpr ⟨l,b⟩
  have e := Table.lower d (Table.dest v0.lowChild.bit) (ground_le (Table.valid d))
  exact silent_inside o e m0 (later_signal o t p a z (k z)) y w c
end
end R5Z.Fee.Pieces.Forest
