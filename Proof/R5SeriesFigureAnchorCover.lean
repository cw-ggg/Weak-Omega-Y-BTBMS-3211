import R5SeriesFigureAnchorPack

/-! 在单出口像中夹住任意目标。若没有恰好命中，上界指标必为后继。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Anchor
open R5WReselectReview (Cut below)
open R5PointAnchor (code child bare smaller cofinal rank_nil)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Translator (EqualRank)
open Ordinal
attribute [local instance] R5WEqualityWindow.orderF
noncomputable section
variable {K j r : ℕ} {y : GeneratedExpr} {x t z u b : Cut} {p : Data}

abbrev out (_a : Anchor K j r y x) (z : Cut) := Socket.out ((code x).columns.take j) r (code z)

theorem ne (a : Anchor K j r y x) : code x ≠ .nil := by
  intro e;have q := a.len;rw [e,TBMS.Native.Expr.columns] at q;contradiction

theorem active (a : Anchor K j r y x) : R5PointAnchor.Live (code x) := by
  let h := TBMS.Native.Expr.ofColumns ((code x).columns.take j)
  refine ⟨h,bare (r+1),1,.nil,?_⟩
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [a.col,TBMS.Native.Expr.columns,TBMSY.Band.list_columns];rfl

theorem hit (a : Anchor K j r y x) (h : R t < R x) :
    ∃ z, R z < R x ∧ ∃ u, R t ≤ R u ∧ code u = a.out z := by
  obtain ⟨i,g⟩ := cofinal h
  obtain ⟨w,v⟩ := R5PointAnchor.live_std a.active
  have e : R (child x i) < R (child x (i+1)) := (Nest.rank_lt _ _).mpr
    (BTBMS.Closure.expand_strictMono (BTBMS.Closure.std_inL x.val.property) v w (Nat.lt_succ_self i)
      (R5PointAnchor.expand x i) (R5PointAnchor.expand x _))
  exact ⟨_,smaller a.ne i,_,g.trans e.le,a.next_code i⟩

theorem positive (a : Anchor K j r y x) (f : code u = a.out z)
    (e : (All.erase (raw y x) j).2 ≤ u.val.val) : 0 < R z := by
  have ne : code z ≠ .nil := by
    intro h
    apply e.not_gt
    apply (All.prior_iff ([],u.val.val) (All.erase (raw y x) j)).mp
    change All.prior (code u).columns _
    rw [f,out,Socket.out_cols,Socket.run,h,TBMS.Native.Expr.columns,List.map_nil,List.append_nil,All.erase_cols]
    have v : All.prior [] [bare (All.first (raw y x).2 j + 1)] := rfl
    have bv := v.prepend ((code x).columns.take j)
    rw [List.append_nil] at bv;exact bv
  exact zero_le.trans_lt (smaller ne 0)

theorem eq_rank (f : R z = R u) : z = u := by
  apply Ordinal.typein_injective below;rw [← R5TriProbe.position,← R5TriProbe.position,f]

theorem minimal (a : Anchor K j r y x) (h : R t < R x)
    (e : (All.erase (raw y x) j).2 ≤ t.val.val) :
    ∃ z, R z < R x ∧ 0 < R z ∧ ∃ u, code u = a.out z ∧ (u = t ∨
      R t < R u ∧ ∃ w, code z = TBMS.Native.Expr.snoc w .nil ∧
        ∃ b, code b = a.out (child z 0) ∧ R b < R t ∧ 0 < R (child z 0)) := by
  obtain ⟨z,g,u,l,f⟩ := a.hit h
  induction z using R5WEqualityWindow.orderF.wf.induction generalizing u with
  | h z ih =>
    have d : t.val.val ≤ u.val.val := le_of_not_gt fun k => l.not_gt ((Nest.rank_lt _ _).mpr k)
    have v := a.positive f (e.trans d)
    rcases l.eq_or_lt with k|k
    · exact ⟨_,g,v,u,f,.inl (eq_rank k.symm)⟩
    rcases R5PointAnchor.split_word (code z) with q|⟨w,q⟩|q
    · exact (v.ne' (rank_nil q)).elim
    · have sl := smaller (x:=z) (by simp [q]) 0
      obtain ⟨b,_,c⟩ := Rows.shrink (by rw [a.count];exact a.earlier)
        (show code u = Socket.out _ _ (code z) from f) sl.le
      rcases lt_or_ge (R b) (R t) with s|s
      · refine ⟨_,g,v,u,f,.inr ⟨k,w,q,b,c,s,?_⟩⟩
        have t0 : code (child z 0) ≠ .nil := by
          intro ne
          have m : w = .nil := (R5PointAnchor.drop _ q 0).symm.trans ne
          have eq : u.val.val = (All.erase (raw y x) j).2 := by
            apply All.cols_inj (p:=([],u.val.val)) (q:=All.erase (raw y x) j)
            change (code u).columns = _
            rw [f,out,Socket.out_cols,Socket.run,q,m,TBMS.Native.Expr.columns,TBMS.Native.Expr.columns,
              All.erase_cols,a.shape_at.public.1];rfl
          exact k.not_ge (le_of_not_gt fun z => e.not_gt (((Nest.rank_lt _ _).mp z).trans_eq eq))
        exact zero_le.trans_lt (smaller t0 0)
      exact ih _ ((R5TriProbe.compare _ _).mp sl) (sl.trans g) _ s c
    obtain ⟨n,rn⟩ := cofinal k
    have s := smaller q.ne n
    exact ih _ ((R5TriProbe.compare _ _).mp s) (s.trans g) _ rn
      (Socket.step (by rw [a.count];exact a.earlier) q f n)

end
end R5Series.Figure.Gate.Anchor
