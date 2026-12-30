import R5SeriesFigureArchSuccessor

/-! 任意正指标闭段的精确秩，ε 下标增加 ω 的指标次幂。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Arch
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Level (Slice)
open Grid (Trace Roll Stamp dbl)
open Layer (Points After)
open Nest (Level Bridge Matched)
open Fall (Step Mark four)
open OneY.Normalization (push)
variable {K j r i n a d e h : ℕ} {v y u w : GeneratedExpr} {z x t b : Cut}
  {A B C D : Table} {p q s : Data}
noncomputable section
open Ordinal
open scoped Ordinal
open R5PointAnchor (Live split_word smaller rank_nil rank_last rank_limit)
variable {α : Ordinal.{0}} {b' t' : Cut}

theorem child_price (k : Link K v z y x u b w t) (l : R b' < R b)
    (e : code t' = Socket.out (code x).columns (code z).columns.length (code b'))
    (m : Price K b') (h : R z = eps α) : R t' = eps (α + ω ^ R b') := by
  rcases (show 0 ≤ R b' from zero_le).eq_or_lt with g|g
  · have d0 : code b' = .nil := by
      by_contra f;exact (zero_le.trans_lt (smaller f 0)).ne g
    have i : t' = x := by
      apply R5PointAnchor.code_inj;apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
      rw [e,d0,Socket.out_cols,Socket.run,TBMS.Native.Expr.columns,List.map_nil,List.append_nil]
    rw [i,k.step.rank,h,← g,opow_zero,after]
  obtain ⟨u0,d0,_⟩ := represent g (l.trans ((Nest.rank_lt _ _).mpr k.cap.2))
  obtain ⟨w0,t0,f⟩ := k.down d0 l.le
  rw [R5PointAnchor.code_inj (e.trans f.out.symm)];exact m f h

theorem limit_price (k : Link K v z y x u b w t) (e : Live (code b)) (h : R z = eps α)
    (m : ∀ n, Price K (child b n)) : R t = eps (α + ω ^ R b) := by
  have l : Live (code t) := by rw [k.out];exact Socket.out_live e
  have f := (normal_price α).map_iSup (g:=fun n => R (child b n)) bddAbove_of_small
  rw [rank_limit l,rank_limit e]
  apply Eq.trans _ f.symm
  apply congrArg iSup;apply funext;intro n
  exact child_price k (smaller e.ne n) (Socket.step (by rw [k.position];omega) e k.out n) (m n) h

theorem price (K : ℕ) (b : Cut) : Price K b := by
  induction b using R5WEqualityWindow.orderF.wf.induction with
  | h b ih =>
    intro v z y x u w t k α h
    rcases split_word (code b) with e|⟨_,e⟩|e
    · exact (k.cap.1.info.1.ne' (rank_nil e)).elim
    · exact step_price k (rank_last e) (ih _ ((R5TriProbe.compare _ _).mp (smaller (x:=b) (by simp [e]) 0))) h
    exact limit_price k e h fun n => ih _ ((R5TriProbe.compare _ _).mp (smaller e.ne n))

theorem rank (d0 : Holds K (raw v z) (raw u b)) (h : R z = eps α) :
    ∃ w t, roof (raw v z) (raw u b) = raw w t ∧ R t = eps (α + ω ^ R b) := by
  obtain ⟨_,_,_,_,_,_,_,_,a0,b0,k⟩ := d0
  obtain ⟨rfl,rfl⟩ := Nest.raw_inj a0
  obtain ⟨rfl,rfl⟩ := Nest.raw_inj b0
  exact ⟨_,_,k.eq,price K _ k h⟩

theorem Loop.price {p : Data} (g : Loop K (raw v z) (raw u b) p) (h : R z = eps α) :
    ∃ y x, p = raw y x ∧ (∀ n, R (child x n) = eps (α + ω ^ R b * n)) ∧ R x = eps (α + ω ^ Order.succ (R b)) := by
  obtain ⟨_,_,_,_,_,_,_,_,a0,b0,rfl,k⟩ := g
  obtain ⟨rfl,rfl⟩ := Nest.raw_inj a0
  obtain ⟨rfl,rfl⟩ := Nest.raw_inj b0
  exact ⟨_,_,rfl,k.price (Arch.price K _) h,k.rank (Arch.price K _) h⟩

end
end R5Series.Figure.Gate.Arch
