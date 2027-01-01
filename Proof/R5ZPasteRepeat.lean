import R5ZPasteCross

/-! 沿末块内的裸首父回溯，得到下一份全块复制。 -/
set_option maxHeartbeats 1800000
namespace R5ZPaste.Period
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (bare duo code child)
open R5WReselectReview (Cut)
open R5Global
open R5TriProbe (R)
variable {b : Expr} {d : Column} {i : ℕ} {x y : Cut}

theorem turn (a : Last b.columns i) (g : Generated (b.snoc d)) (l : 1 < Scope.headP d) :
    R4Prefix.Path (b.snoc (bare (i+1))) (b.snoc d) := by
  induction d using (measure Scope.headP).wf.induction with
  | h d ih =>
    obtain ⟨p,v,f⟩ := Ordinary.first (show d ≠ .nil by intro e;rw [e] at l;contradiction)
    have r : Scope.headP d = p := by obtain ⟨_,e⟩ := f;rw [Scope.headP,← e];rfl
    rw [r] at l
    have t := R4Prefix.head_bare g f
    have z := R4Prefix.generated g t
    have k := (Scope.last_fits (Scope.ok_snoc.mp (Scope.generated_ok z)).2).2.2.2.1
    have bound : i < p := by
      by_contra! w
      have u := above k duo (List.mem_of_getElem? (i:=i-p) (by rw [List.getElem?_drop,Nat.add_sub_of_le w,a.1]))
      exact l.not_ge u
    rcases (show i+1 ≤ p from bound).eq_or_lt with e|e
    · rw [e];exact t
    obtain ⟨v',b'⟩ := Ordinary.fits z
    have w : p-1 < b.columns.length := by omega
    let c := b.columns[p-1]
    have high : 1 < Scope.headP c := a.2 _ (List.mem_of_getElem? (i:=p-1-(i+1)) (by
      rw [List.getElem?_drop,Nat.add_sub_of_le (by omega : i+1 ≤ p-1),List.getElem?_eq_getElem w]))
    have ok : High c := by
      apply high_iff.mpr
      exact ⟨fun v => by rw [v] at high;contradiction,fun v => by rw [v] at high;exact lt_irrefl _ high,
        fun v => by rw [v] at high;exact lt_irrefl _ high⟩
    obtain ⟨s,y,_,j⟩ := carry_high v' (List.getElem?_eq_getElem w) z ok
    let u := Expr.ofColumns (b.columns.take (p-1))
    have atp : (u.snoc c).columns <+: b.columns := by
      rw [Expr.columns,show u.columns = _ from TBMSY.Band.list_columns _,← List.take_succ_eq_append_getElem w]
      exact List.take_prefix _ _
    have gen := R4Prefix.generated g (R4Prefix.columns g (atp.trans (List.prefix_append _ _)))
    obtain ⟨q,_,f'⟩ := Ordinary.first (high_iff.mp ok).1
    have b0 := (Ordinary.fits (R4Prefix.generated gen (R4Prefix.head_bare gen f'))).2
    rw [show u.columns = _ from TBMSY.Band.list_columns _,List.length_take] at b0
    have e' : Scope.headP c = q := by obtain ⟨_,e⟩ := f';rw [Scope.headP,← e];rfl
    have b1 : Scope.headP s < Scope.headP d := by rw [y,e',r];omega
    exact (ih s b1 (R4Prefix.generated g (j.trans t)) (y.symm ▸ high)).trans (j.trans t)

theorem repeat_cols (h : Last (code x).columns i) :
    ∃ y, (code y).columns = (code x).columns ++ next (code x).columns i := by
  obtain ⟨k,_,_,b⟩ := R5TriProbe.cofinal_L x
  have l : R x < R (R5TriProbe.node k) := (R5TriProbe.compare _ _).mpr b
  rcases reach h l with e|⟨z,ys,e,g⟩
  · have u := e.subset (List.mem_of_getElem? h.1)
    rw [R5Series.Ord.node_eq] at u
    simp [Expr.columns,one,R5Series.Ord.slot,duo,bare] at u
  rcases g with ⟨c,d,t⟩|g
  · obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp d
    have p : ((code x).snoc c).columns <+: (code z).columns := ⟨_,by rw [Expr.columns,List.append_assoc,e];rfl⟩
    have f := R4Prefix.columns (R5PointAnchor.gen z) p
    obtain ⟨y,k,_⟩ := R5PointAnchor.of_path ((turn h (R4Prefix.generated (R5PointAnchor.gen z) f) t).trans f)
    have q := R5PointAnchor.public_child (q:=.nil) k (by simp [R5PointAnchor.Naked,duo,bare,Column.entries])
      (by simp [R5PointAnchor.Naked,Column.entries]) h.1 1
    refine ⟨_,q.trans ?_⟩
    simp only [show List.range 1 = [0] from rfl,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      R5PointAnchor.pieceAt,zero_add,one_mul,next]
    rfl
  have p : (Expr.ofColumns ((code x).columns ++ next (code x).columns i)).columns <+: (code z).columns := by
    obtain ⟨u,h⟩ := g
    rw [TBMSY.Band.list_columns,e,← h];exact ⟨u,by rw [List.append_assoc]⟩
  obtain ⟨y,m,_⟩ := R5PointAnchor.of_path (R4Prefix.columns (R5PointAnchor.gen z) p)
  exact ⟨y,by rw [m,TBMSY.Band.list_columns]⟩
end R5ZPaste.Period
