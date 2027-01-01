import R5ZFeeAbove
/-! 从真实最高行分辨整次后转交、组底一裸、末高私价和饱和。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table
open Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {H h g : Addr}
  {r m : ℕ} {R : Receipts α} {P W : List (Letter α)} {D : List (Slot α)} {X : List ℕ}

theorem end_not (b : LastPaid A (r+1) r g) (c : Continued A (r+1) g) : False := by
  obtain ⟨i,h,u,y⟩ := c
  exact u.not_ge (b.high y)

namespace Band

theorem max (b : Band A H r g) : SlotMax A (r+1) r g := by cases b <;> assumption

theorem bottom (p : LastPaid A r m H) (b : Band A H r g) (n : 0 < H.deg) (z : g.deg = 0) :
    g = H.tip r 0 := by
  cases b with
  | top => exact (n.ne' z).elim
  | mid s l v => exact (group_tip p s.bit l v).1.trans (congrArg _ z)

theorem base_free (p : LastPaid A r m H) (b : Band A H r g) (n : 0 < H.deg) (z : g.deg = 0) :
    main A (r+1) g = none := by
  have s := b.max
  cases e : main A (r+1) g with
  | none => rfl
  | some h =>
    have a := (main_some.mp e).1
    have y := a.1.1
    have t := b.bottom p n z
    rw [t,Addr.q_tip] at y
    obtain ⟨P,v,k⟩ := issued_shape a
    rw [t] at v k
    obtain rfl := (Addr.tip.inj v).1
    have u := s.high y
    rw [t] at u
    rcases k with rfl|k
    · exact ((Addr.tip_lt _ _ _).not_ge u).elim
    exact ((Addr.tip_right H r a.2.1).not_ge (k.symm.trans_le u)).elim

theorem base_price (M : Sheet α) (p : LastPaid A r m H) (b : Band A H r g) (n : 0 < H.deg)
    (z : g.deg = 0) : chargedRow M A (r+1) g = pureFee 0 ∧ M.settleLow A (r+1) g = pureFee 0 := by
  have c : cover A g.q (r+1) = some (r+1) := by
    rw [b.bottom p n z,Addr.q_tip]
    exact cover_some.mpr ⟨⟨⟨_,b.max.bit⟩,fun ⦃_⦄ e => Nat.lt_succ_iff.mp e.left⟩,.inl rfl⟩
  simp only [chargedRow,Sheet.nominal,z,if_true,Sheet.settleLow,Sheet.old,c,true_or,
    Sheet.issue,b.base_free p n z,and_self]

theorem reach (b : Band A H r g) : H.tip r 0 ≤ g := by
  cases b with
  | mid _ l _ => exact l
  | top => exact (Addr.tip_lt _ _ _).le

theorem same_before (M : Sheet α) (p : LastPaid A r m H) (b : Band A H r g) :
    reduce (freePrefix M A r g) = reduce (before M A r H) := by
  rw [freePrefix,b.low_address p,front_eq M p b.max.bit b.reach]

theorem gross (M : Sheet α) (p : LastPaid A r m H) (b : Band A H r g) (n : 0 < H.deg) :
    reduce ((block A r (r+1)).map (chargedRow M A (r+1))) =
      credit (reduce (before M A r H)) [pureFee g.deg] := by
  rcases Nat.eq_zero_or_pos g.deg with z|z
  · rw [child_end b.max,List.map_append,List.map_singleton,reduce_split,(b.base_price M p n z).1]
    change credit (reduce (before M A (r+1) g)) _ = _
    rw [z,b.bottom p n z,front_eq M p b.max.bit b.reach];rfl
  rw [before_gross M b.max z];exact congrArg (fun x => credit x _) (b.same_before M p)
end Band

namespace Tender
variable (v : Tender R A r g P D) (p : LastPaid A r m H) (b : Band A H r g)
include v p b

theorem turned (n : 0 < H.deg) (u : g < H)
    (w : Trace (col A (r+1)) (r+1) (H ≤ ·) X) (z : X ≠ []) :
    reduce P = credit (reduce (before R.toSheet A r H)) [pureFee g.deg] ∧
      D = R.paid A (r+1) (H ≤ ·) X := by
  obtain ⟨i,k,l,y⟩ := not_not.mp (mt (trace_empty w).mpr z)
  have h : Continued A (r+1) g := ⟨i,k,u.trans_le l,y⟩
  cases v with
  | onward => exact ⟨b.gross _ p n,after_band R b.max b.reach u w⟩
  | zero q | bare q | full q => exact (end_not q h).elim

theorem paid_zero (n : 0 < H.deg) (e : LastPaid A (r+1) r g) (z : g.deg = 0) :
    reduce P = credit (reduce (before R.toSheet A r H)) [pureFee 0] ∧ D = [] := by
  cases v with
  | onward c => exact (end_not e c).elim
  | zero =>
    refine ⟨?_,rfl⟩
    rw [reduce_split,(b.base_price _ p n z).2,b.bottom p n z,front_eq R.toSheet p b.max.bit b.reach]
    rfl
  | bare _ k | full _ k => exact (k.ne' z).elim

theorem paid_part (e : LastPaid A (r+1) r g) (z : 0 < g.deg) (t : ¬ R.plus (r+1)) :
    reduce P = credit (reduce (before R.toSheet A r H)) [R.issue A (r+1) (H.tip r 0)] := by
  cases v with
  | onward c => exact (end_not e c).elim
  | zero _ k => exact (z.ne' k).elim
  | bare => rw [reduce_split,b.same_before _ p,b.low_address p];rfl
  | full _ _ d => exact (t d).elim

theorem paid_full (e : LastPaid A (r+1) r g) (z : 0 < g.deg) (t : R.plus (r+1)) :
    let U := reduce (before R.toSheet A r H)
    credit U [lowFee (g.deg-1) (R.name r)] ≤ reduce P ∧
      reduce P ≤ credit U [pureFee g.deg] ∧ (reduce P = credit U [pureFee g.deg] → D = []) := by
  cases v with
  | onward c => exact (end_not e c).elim
  | zero _ k => exact (z.ne' k).elim
  | bare _ _ d => exact (d t).elim
  | full _ _ _ s =>
    dsimp only
    rw [reduce_split,b.same_before _ p,saturated_issue b.max z t]
    obtain ⟨a,k,u⟩ := (stamp (K:=R.name r) z s).range
    refine ⟨(credit_strict _).monotone a,(credit_strict _).monotone k,fun h => ?_⟩
    rw [u ((credit_strict _).injective h)]; rfl

theorem shape (n : 0 < H.deg) :
    Shape (R.name r) (reduce (before R.toSheet A r H)) H.deg (reduce P) D := by
  cases v with
  | onward c =>
    have y : g.deg < H.deg := by
      cases b with
      | top s => exact (end_not (top_end p s) c).elim
      | mid u l w => exact (group_tip p u.bit l w).2
    rw [b.gross _ p n]
    refine ⟨credit_desc (reduce_desc _) (by simp [OY.Desc]),fun _ _ => ?_,fun h => ?_⟩
    · rw [debit_credit]; exact Or.inl rfl
    have k : pureFee (α:=α) g.deg = pureFee H.deg :=
      List.singleton_inj.mp ((credit_strict _).injective h)
    exact (y.ne (congrArg (fun a => (ofLex a).1) k)).elim
  | zero h z =>
    rw [reduce_split,(b.base_price _ p n z).2,b.bottom p n z,front_eq R.toSheet p b.max.bit b.reach]
    refine ⟨credit_desc (reduce_desc _) (reduce_desc _),fun _ _ => ?_,fun _ => rfl⟩
    rw [debit_credit];exact Or.inl rfl
  | @bare D e k v =>
    rw [← b.same_before R.toSheet p]
    have eq := b.issued R p e k v
    rw [b.low_address p]
    rw [eq]
    exact raw_single (a:=lowFee (g.deg-1) (R.packet (r+1))) (D:=D) rfl
      (fun h => (((private_lt k _).trans_le (pure_le (b.le p))).ne h).elim)
  | @full W D _ k t y =>
    rw [← b.same_before R.toSheet p,saturated_issue b.max k t]
    exact (stamp k y).shape (b.le p)
end Tender
end
end R5Z.Fee
