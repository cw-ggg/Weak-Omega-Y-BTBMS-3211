import R5SeriesFigureCycleLimit

/-! 统一比较用的右界是原点后接 4、5、5。若入口已经是一组两列，该界不生成，仍正确切分全部真实点。 -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace R5Series.Figure.Gate.Cycle
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Grid (dbl)
open Nest (Matched)
open Fall (Mark four Floor)
open Wave (peak row row_zero row_succ row_one Real)
open R5Translator (EqualRank)
variable {K j r n m : ℕ} {t : Cut} {p q s : Data}

theorem crest_word (s : Data) : (crest s).1 = s.1 ++ [4,5,5] := by rw [crest,top,peak,List.append_assoc];rfl

theorem peak_cols (s : Data) : cols (peak s) = cols s ++ [dbl 0 0,R5PointAnchor.bare (width s+1)] := by
  rw [Wave.one_col,Fall.four_cols,List.append_assoc];rfl

theorem peak_width (s : Data) : width (peak s) = width s+2 := by rw [width,peak_cols,List.length_append];rfl

theorem crest_cols (s : Data) : cols (crest s) = cols s ++
    [dbl 0 0,R5PointAnchor.bare (width s+1),R5PointAnchor.bare (width s+1)] := by
  rw [crest,top_cols,peak_width,Nat.add_sub_cancel,peak_cols,List.append_assoc];rfl

theorem more (s : Data) (n : ℕ) : ∃ y c, (iterate s (n+1)).1 = s.1 ++ 4::y ∧
    cols (iterate s (n+1)) = cols s ++ dbl 0 0::c := by
  induction n with
  | zero => rw [iterate_one,peak_cols];exact ⟨_,_,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨_,_,e,f⟩ := ih
    rw [iterate_succ,peak_cols,f];change ∃ _ _, (iterate s (n+1)).1 ++ [4,5] = _ ∧ _
    rw [e,List.append_assoc,List.append_assoc];exact ⟨_,_,rfl,rfl⟩

theorem inside (b : Mark K j r p s) (n : ℕ) :
    (iterate s n).1 < (crest s).1 ∧ (iterate s n).2 < (crest s).2 := by
  have w := b.short.1.1.positive
  cases n with
  | zero =>
    rw [iterate_zero,crest_word,← All.prior_iff,crest_cols]
    refine ⟨(List.lt_iff_lex_lt _ _).mpr ?_,?_⟩
    · simpa only [List.append_nil] using (List.Lex.append_left (fun a b : ℕ => a < b)
        (t₁:=[]) (t₂:=[4,5,5]) .nil s.1)
    simpa only [List.append_nil] using (All.prior.prepend (cs:=[]) (ds:=[dbl 0 0,
      R5PointAnchor.bare (width s+1),R5PointAnchor.bare (width s+1)]) rfl (cols s))
  | succ n =>
    have h := order b (Nat.lt_succ_self (n+1))
    have y := (lt (blocks b _).matched.1.rank (blocks b _).matched.1.rank).mpr h
    refine ⟨y.trans ?_,h.trans ?_⟩
    · rw [← shift,crest,top,(more (peak s) n).choose_spec.choose_spec.1]
      exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.rel (by decide : 4 < 5)) _)
    obtain ⟨_,_,_,e⟩ := more (peak s) n
    change (iterate s (n+1+1)).2 < (crest s).2
    rw [← shift,← All.prior_iff,e,crest,top_cols,peak_width,Nat.add_sub_cancel]
    apply All.prior.prepend
    rw [All.prior,List.map_cons,TBMS.Native.lexRun,All.below_bare w]

theorem early (b : Mark K j r p s) (h : Tight j r s) :
    (crest s).1 < (limit j r s).1 ∧ (crest s).2 < (limit j r s).2 := by
  have g := b.pos
  rw [limit,if_pos h,crest_word,← All.prior_iff,crest_cols,top_cols]
  refine ⟨(List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.rel (by decide : 4 < 5)) s.1),?_⟩
  apply All.prior.prepend
  rw [All.prior,List.map_cons,TBMS.Native.lexRun,All.below_bare (show 0 < width s-2 by rw [h.2.1,h.1];omega)]

theorem cofinal (b : Mark K j r p s) (h : q.2 = t.val.val) (l : q.2 < (limit j r s).2) :
    ∃ n, q.2 < (iterate s n).2 := by
  obtain ⟨v,x,f,_⟩ := upper b
  rw [f,h] at l
  obtain ⟨n,u⟩ := R5PointAnchor.cofinal ((Nest.rank_lt x t).mpr l)
  refine ⟨_,lt_of_le_of_lt ?_ (order b (Nat.lt_succ_self (n+offset j r s)))⟩
  change q.2 ≤ (iterate s (n+offset j r s)).2
  rw [← children b n,f,raw_next,h]
  exact le_of_not_gt fun g => u.not_gt ((Nest.rank_lt _ _).mpr g)

end R5Series.Figure.Gate.Cycle
