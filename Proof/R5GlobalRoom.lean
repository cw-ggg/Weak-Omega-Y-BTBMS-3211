import R5GlobalAdd

/-! 由右侧的一个活动列构造最低列。两边只用各自的标准路径。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
noncomputable section
variable {s y : GeneratedExpr} {b t : Cut} {A B : Table} {x : ℕ}

theorem generated_step (e : Table.Goes B (board y)) : ∃ v, B = board v := by
  obtain ⟨v,⟨_,n,rfl⟩,k⟩ := table_step e
  exact ⟨OmegaY.PTO.child y n,k⟩

theorem generated_lower (e : Table.Desc B A) (v : ∃ y, A = board y) : ∃ y, B = board y := by
  induction e with
  | single e => obtain ⟨y,rfl⟩ := v;exact generated_step e
  | tail _ e ih => obtain ⟨y,rfl⟩ := v;exact ih (generated_step e)

theorem grow (w : A.n = (board s).n+1) (e : A.take (board s).n = board s)
    (v : ∃ y, A = board y) (l : Linked A 0 A.n) (u : 0 < (board s).n) :
    ∃ y, WeakRoom s y := by
  induction A using Table.wellFounded.transGen.induction with
  | h A ih =>
    obtain ⟨h,a,p⟩ := (split_last A (board s).n).resolve_left (fun b => b (l u (by omega)))
    by_cases done : h = G ∧ a = 0
    · obtain ⟨rfl,rfl⟩ := done
      obtain ⟨y,rfl⟩ := v
      exact ⟨y,e,w,p⟩
    have z := p.desc w
    refine ih _ z p.down_n ?_ (generated_lower z v) ?_
    · exact (take_eq (p.down_same.trans (take_same _ _).symm) (Nat.le_succ _)
        (min_eq_left (by omega))).trans e
    intro i r t
    rw [Peak.down_n] at t
    rcases (Nat.le_of_lt_succ t).eq_or_lt with rfl|k
    · rcases Nat.eq_zero_or_pos a with rfl|a0
      · exact (p.edge_iff).mpr ⟨Loc.head _ _ _, (minG p.bit).lt_of_ne (fun q => done ⟨q.symm,rfl⟩)⟩
      exact (p.left_iff a0).mpr (l a0 (p.left.trans p.bound))
    exact (p.down_same k).mpr (l r (k.trans p.bound))

theorem from_longer (w : (board s).n < (board y).n) (e : (board y).take (board s).n = board s)
    (l : Linked (board y) 0 (board y).n) (u : 0 < (board s).n) : ∃ v, WeakRoom s v := by
  let d := (board s).n+1
  refine grow (A:=(board y).take d) (by rw [take_n,min_eq_left w])
    (by rw [take_take _ (Nat.le_succ _),e])
    ⟨⟨_,y.property.take d⟩,(code_take _ d).symm⟩ ?_ u
  intro i r t
  rw [take_n] at t
  exact take_bit.mpr ⟨(lt_min_iff.mp t).1,l r (lt_min_iff.mp t).2⟩

open R5PointAnchor (code)
open R5Series.Grid (dbl)

inductive Chain (cs : List TBMS.Native.Column) : ℕ → Prop
  | zero : Chain cs 0
  | more {i j m : ℕ} : cs[i]? = some (dbl j m) → Chain cs j → Chain cs i

variable {j m : ℕ}

theorem Chain.path (c : Chain (code b).columns j)
    (g : R4Prefix.Path ((code b).snoc (R5PointAnchor.bare (j+1))) (code t)) :
    R4Prefix.Path ((code b).snoc (R5PointAnchor.bare 1)) (code t) := by
  induction c with
  | zero => exact g
  | @more i j m h _ ih =>
    have v := R5PointAnchor.carry (b:=code b) (Nat.succ_pos i) h (R4Prefix.generated (R5PointAnchor.gen t) g)
      (by simp [dbl,R5PointAnchor.bare,TBMS.Native.Column.entries])
    exact ih ((R4Prefix.heads (R4Prefix.generated (R5PointAnchor.gen t) (v.trans g))
      (by simp [R5PointAnchor.bare]) (List.prefix_append _ _)).trans (v.trans g))

theorem chain_start (h : (code t).columns = (code b).columns ++ [dbl j m])
    (p : Chain (code b).columns j) (f : ∃ cs, (code b).columns = .nil :: cs) : ∃ v, RoomB b v := by
  have e : code t = (code b).snoc (dbl j m) := TBMSY.BTBMS.NER.Raw.Scope.cols_inj h
  have g := R5PointAnchor.gen t
  rw [e] at g
  have v : R4Prefix.Path ((code b).snoc (R5PointAnchor.bare (j+1))) (code t) := by
    rw [e]
    exact R4Prefix.heads g (by simp [R5PointAnchor.bare]) (List.prefix_append _ _)
  obtain ⟨z,q,_⟩ := R5PointAnchor.of_path (p.path v)
  exact ⟨z,f,q⟩

end
end R5Global
