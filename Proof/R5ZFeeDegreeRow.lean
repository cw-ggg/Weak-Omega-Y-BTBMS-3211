import R5ZFeeProgramStop
/-! §7.2 连续同父正次的物理行。每个严格中间次都有且只有一个实行。 -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {x y i j m f n : ℕ} {g h H P : Addr} {a : Row}

theorem earlier_degree (v : A g m x) (u : 0 < n) (t : n < g.deg) :
    ∃ h, A h m x ∧ low g m < h ∧ h < g ∧ h.deg = n := by
  rcases (Table.loc v).atCol with b|⟨P,k,rfl,_⟩
  · have l := Addr.tip_lt g m n
    rw [low.eq_def,if_pos (Table.lt b)]
    exact ⟨_,Table.lower v (Loc.after b ((Addr.permits_iff (Table.pos b)).mpr t)) l.le,
      Addr.tip_right _ _ u,l,rfl⟩
  have l := Addr.tip_right P m (show n < k from t)
  have z : Loc A m (P.tip m n) := by
    rcases (Table.loc v).prefix with rfl|b
    · exact Loc.head _ _ _
    exact Loc.after b ((Addr.permits_iff (Table.pos b)).mpr (t.trans
      ((Addr.permits_iff (Table.pos b)).mp (Table.valid v).2.2)))
  rw [low.eq_def,Addr.q_tip,if_neg (lt_irrefl _)]
  exact ⟨_,Table.lower v z l.le,Addr.tip_right _ _ u,l,rfl⟩

theorem issued_here (b : Pays (col A x) g m) (t : 0 < g.deg) : Issued A x (low g m) g := by
  rw [Issued,(owner_low b.1 t).2.2.1];exact ⟨b,t,rfl⟩

variable (p : Pieces.Issuer A f m H) (l : SlotMax A (f+1) f ground)
    (b : Pays (col A (f+1)) g m) (t : 0 < g.deg)
include p l b t

theorem degree_inside (v : a ∈ insideRows A (f+1) (low g m) g) :
    a.2 = m ∧ Issued A (f+1) (low g m) a.1 := by
  obtain ⟨u,k,y⟩ := inside_iff.mp v
  have w := (ground_le (Table.valid (owner_low b.1 t).1)).trans_lt k
  have e := le_antisymm (p.before_payer l w u.1) (payer_antitone (A.fits _) u b y.le)
  have v := u
  rw [e] at v
  obtain ⟨a0,x,_⟩ := base_interval b.1 t v.1 k y.le
  refine ⟨e,?_⟩
  rw [← a0];exact issued_here v x

theorem ordered_degrees :
    ((insideRows A (f+1) (low g m) g).map fun a => a.1.deg).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  refine ((rows_asc _ _).filter _).imp_of_mem ?_
  intro a c u v e
  exact issued_rise (degree_inside p l b t v).2 (degree_inside p l b t u).2 e

theorem degree_rows : (insideRows A (f+1) (low g m) g).map (fun a => a.1.deg) = List.range' 1 (g.deg-1) := by
  apply (ordered_degrees p l b t).eq_of_mem_iff (List.pairwise_lt_range' 1)
  intro n
  rw [List.mem_map,List.mem_range'_1]
  constructor
  · rintro ⟨a,u,rfl⟩
    have k := (degree_inside p l b t u).2
    have v := issued_rise (issued_here b t) k (inside_iff.mp u).2.2
    have y := k.2.1
    exact ⟨y,by omega⟩
  rintro ⟨h,w⟩
  obtain ⟨a,u,v,y,r⟩ := earlier_degree b.1 h (by omega)
  have s := (ground_le (Table.valid (owner_low b.1 t).1)).trans_lt v
  have k : Pays (col A (f+1)) a m := ⟨u,fun ⦃_⦄ y => p.before_payer l s y⟩
  exact ⟨(a,m),inside_iff.mpr ⟨k,v,y⟩,r⟩

theorem degree_count : (insideRows A (f+1) (low g m) g).length + 1 = g.deg := by
  have y := congrArg List.length (degree_rows p l b t)
  rw [List.length_map,List.length_range'] at y;omega
end
end R5Z.Fee
