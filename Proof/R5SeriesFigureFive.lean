import R5SeriesFigureCarry

/-! 末 5 统一产生全部幂式母项。任意末双头的前缀秩严格高于这一入口。 -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace R5Series.Figure.Nest.Power
open R5PointAnchor (code child Ready)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series.Ord (Mk Jk)
open scoped Ordinal
variable {K j m : ℕ} {p : Data}

def cap (K : ℕ) : Data :=
  (Program.v K ++ [4,5], .node (Program.header K ++ [Program.D,[(2,.empty)]]))

theorem raw_cap (K : ℕ) : cap K = raw (five (K+1)) (Mk (K+1)) :=
  Prod.ext (Program.weak_val (.five _)).symm (Program.ordinary_val (.five _)).symm

theorem cap_active (K : ℕ) : Active (cap K) := by
  rw [raw_cap]
  exact ⟨_,_,rfl,⟨_,_,_,_,Ord.codeM _⟩,5,_,_,five_size _,five_peak _,by decide⟩

theorem cap_matched (K : ℕ) : Matched K (cap K) := by
  rw [raw_cap]
  have h : (board (five (K+1))).take 5 = beginAt (K+2) := high_head (t:=5) (K:=K+1) (by omega)
  have v : R5PointAnchor.Live (code (Mk (K+1))) := ⟨_,_,_,_,Ord.codeM _⟩
  refine ⟨_,_,rfl,h,?_,high_four_attach (t:=5) (K:=K+1) (z:=by omega) (five_peak _),
    ?_,m_fixed _,?_⟩
  · intro i a b
    rw [five_size] at b
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ b) with c|rfl
    · have u : board (wrow (K+1) 0) G 2 i := by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ c) with t|rfl
        · exact rep_links _ _ a t
        exact ((rep_peak (K+1) 0).right_iff le_rfl).mp ((rep_down _ _ le_rfl).mpr ⟨rfl,rfl⟩) |>.1
      rw [wrow_zero] at u
      exact (take_bit.mp (h.symm ▸ u : (board (five (K+1))).take 5 G 2 i)).2
    exact (five_edges _ le_rfl).mpr ⟨rfl,.inl rfl⟩
  · rw [wt_limit (five_peak _) (five_size _) (by decide),R5PointAnchor.rank_limit v]
    apply congrArg iSup;funext n
    rw [← wrow_eq,wrow_local,← orow_rank]
  have g := Ord.M_ready (K+1) 0
  rw [Ord.M_zero] at g
  rw [Ord.codeM,TBMS.Native.Expr.columns]
  exact g.more (by simp [R5PointAnchor.clear_bare (by decide : 0 < 3)])

theorem cap_child (K m : ℕ) : next (cap K) m = row K m := by
  rw [raw_cap,raw_row,raw_next];rfl

theorem cap_tier (K : ℕ) : tierB (cap K).2 = K := by
  have t := (good_seed K 0).tier.2
  rw [raw_seed,Ord.Vstart] at t
  change Program.readHeader (((code (Jk _)).columns[1]?).getD .nil) = _ at t
  rw [raw_cap]
  change Program.readHeader (((code (Mk _)).columns[1]?).getD .nil) = _
  rw [Ord.codeM,TBMS.Native.Expr.columns,List.getElem?_append_left (by rw [Ord.Jcols];simp)]
  exact t

theorem cap_less (b : Last j p) (r : tierY p.1 = K) : (cap K).2 < p.2 := by
  obtain ⟨y,x,rfl,t⟩ := host b r
  have w := t.wide
  have a : Reach K (raw y x) := by
    obtain ⟨k,a⟩ := b.path
    obtain rfl : k = K := a.good.tier.1.symm.trans r
    exact a
  let d := Grid.dbl 2 (top (raw y x) 3)
  have h : (code x).columns[3]? = some d :=
    a.adjacent le_rfl (by rw [b.len];omega)
  have pre : R4Prefix.Path ((code (Jk (K+1))).snoc d) (code x) := by
    apply R4Prefix.columns (R5PointAnchor.gen x)
    rw [TBMS.Native.Expr.columns,← t.shape.beginB,← (List.getElem?_eq_some_iff.mp h).2,
      ← List.take_succ_eq_append_getElem (List.getElem?_eq_some_iff.mp h).1]
    exact List.take_prefix _ _
  have mk : R4Prefix.Path (code (Mk (K+1))) (code x) := by
    rw [Ord.codeM]
    exact (R4Prefix.head_bare (x:=.nil) (p:=3) (c:=.nil) (R4Prefix.generated (R5PointAnchor.gen x) pre)
      (List.prefix_append _ _)).trans pre
  obtain ⟨z,e,l⟩ := R5PointAnchor.of_path mk
  rw [R5PointAnchor.code_inj e] at l
  rw [raw_cap]
  apply (rank_lt x (Mk _)).mp
  refine l.lt_of_ne fun eq => ?_
  have f : x = Mk (K+1) := by
    letI := R5WEqualityWindow.orderF
    apply Ordinal.typein_injective R5WReselectReview.below
    rw [← R5TriProbe.position,← R5TriProbe.position,eq]
  change (code x).columns[3]? = some (Grid.dbl 2 _) at h
  rw [f,Ord.codeM,TBMS.Native.Expr.columns,Ord.Jcols] at h
  cases h

theorem row_less (b : Last j p) (r : tierY p.1 = K) (m : ℕ) : (row K m).2 < p.2 := by
  rw [← cap_child];exact ((cap_active K).less m).trans (cap_less b r)

end R5Series.Figure.Nest.Power
