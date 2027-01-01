import R5ZFeeStopCopy
/-! 实地址的组底与第一正次。继承组顶和自由正次取同一第一地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {x y i j m f : ℕ} {g h H P : Addr}

theorem real_base (v : A h m f) (u : 0 < h.deg) : ∃ P, P.Valid ∧ P.size ≤ m ∧
    low h m = P.tip m 0 ∧ raisedOne m h = initial P m ∧ h ≤ P ∧
    initial P m ≤ h ∧ A (initial P m) m f ∧ (initial P m).deg = 1 := by
  rcases (Table.loc v).atCol with b|⟨P,n,rfl,_⟩
  · have t := Table.lt b
    rw [low.eq_def,if_pos t,raisedOne.eq_def,if_pos t]
    refine ⟨h,Table.valid b,(Addr.size_eq (Table.pos b)).trans_le t,rfl,rfl,le_rfl,?_⟩
    rw [initial];split
    next e => exact ⟨le_rfl,v,e⟩
    next e =>
      have y := Addr.tip_lt h m 1
      exact ⟨y.le,Table.lower v (Loc.after b ((Addr.permits_iff (Table.pos b)).mpr (by omega))) y.le,rfl⟩
  have a : P.deg ≠ 1 := by
    rcases eq_or_ne P .sky with rfl|b
    · exact Nat.zero_ne_add_one _
    have c := (Addr.permits_iff b).mp (Table.valid v).2.2
    change 0 < n at u;omega
  have z : Loc A m (P.tip m 1) := by
    rcases (Table.loc v).prefix with rfl|b
    · exact Loc.head _ _ _
    have y := (Addr.permits_iff (Table.pos b)).mp (Table.valid v).2.2
    change 0 < n at u
    exact Loc.after b ((Addr.permits_iff (Table.pos b)).mpr (by omega))
  have t : P.tip m 1 ≤ P.tip m n := (show 1 ≤ n from u).eq_or_lt.elim
    (fun k => (congrArg (Addr.tip P m) k).le) (fun k => (Addr.tip_right _ _ k).le)
  refine ⟨P,(Table.valid v).1,(Table.valid v).2.1,?_,?_,(Addr.tip_lt _ _ _).le,?_⟩
  · simp [low]
  · simp [raisedOne,initial,a]
  rw [initial,if_neg a];exact ⟨t,Table.lower v z t,rfl⟩

theorem same_base (v : A h m f) (u : 0 < h.deg) (w : A g m x) (t : 0 < g.deg)
    (e : low h m = low g m) : raisedOne m h = raisedOne m g := by
  obtain ⟨P,_,_,a,b,_⟩ := real_base v u
  obtain ⟨R,_,_,c,d,_⟩ := real_base w t
  obtain rfl := (Addr.tip.inj (a.symm.trans (e.trans c))).1
  exact b.trans d.symm

theorem at_one (w : A g m x) (y : g.deg = 1) : raisedOne m g = g := by
  rcases (Table.loc w).atCol with b|⟨P,n,rfl,_⟩
  · rw [raisedOne.eq_def,if_pos (Table.lt b),initial,if_pos y]
  change n = 1 at y
  subst n;simp [raisedOne]

theorem raised_spec (v : A h m f) (t : 0 < h.deg) : A (raisedOne m h) m f ∧
    (raisedOne m h).deg = 1 ∧ low h m < raisedOne m h ∧ raisedOne m h ≤ h := by
  obtain ⟨_,_,_,c,d,_,b,u,e⟩ := real_base v t
  rw [d,c];exact ⟨u,e,start_lt _ _,b⟩

theorem base_interval (v : A h m f) (t : 0 < h.deg) (w : A g m x)
    (a : low h m < g) (b : g ≤ h) :
    low g m = low h m ∧ 0 < g.deg ∧ raisedOne m h ≤ g ∧ (g = raisedOne m h ↔ g.deg = 1) := by
  have go (e : low g m = low h m) (u : 0 < g.deg) :
      raisedOne m h ≤ g ∧ (g = raisedOne m h ↔ g.deg = 1) := by
    rw [same_base v t w u e.symm]
    exact ⟨(raised_spec w u).2.2.2,fun l => (congrArg Addr.deg l).trans (raised_spec w u).2.1,
      fun z => (at_one w z).symm⟩
  rcases b.eq_or_lt with rfl|b
  · exact ⟨rfl,t,go rfl t⟩
  obtain ⟨P,z,s,e,_,c,_⟩ := real_base v t
  rw [e] at a
  have y := b.trans_le c
  rcases (Table.loc w).atCol with u|⟨R,n,rfl,_⟩
  · exact (a.not_ge (Addr.lt_tip (Table.valid u) ((Addr.size_eq (Table.pos u)).trans_le (Table.lt u)) y 0).le).elim
  have v := Table.valid w
  have e0 := le_antisymm (le_of_not_gt fun u => y.not_ge (Addr.lt_tip z s u n).le) (Addr.base_mono v.1 v.2.1 a.le)
  subst R
  have g : 0 < n := Nat.pos_of_ne_zero fun b => by subst n;exact (lt_irrefl _ a)
  have j := (show low (P.tip m n) m = low h m from by rw [e];simp [low])
  exact ⟨j,g,go j g⟩
end
end R5Z.Fee
