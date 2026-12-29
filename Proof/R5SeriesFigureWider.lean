import R5SeriesFigureRunNest

/-! 每个高位都有任意长度的新嵌套。宽度余数排除上一版的一代边界。 -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace R5Series.Figure.Nest
open R5PointAnchor (code child)
open R5Series.Ord (Jk V)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open Grid (dbl)
open TBMSY.BTBMS.NER.Raw
variable {K k j i n : ℕ} {p q : Data}

structure First (j : ℕ) (p : Data) : Prop where
  wide : 3 ≤ j
  single : (cols p)[j]? = some (R5PointAnchor.bare j)
  prior : ∀ i, 3 ≤ i → i < j → ∃ u v, (cols p)[i]? = some (dbl u v)

theorem first (b : Last j p) (q : Data) : First j (plug j p q) := by
  have w := (LastSize b).2
  have d := b.wide
  have e : (p.2.cols.take j).length = j := by rw [List.length_take,w];omega
  refine ⟨d,?_,?_⟩
  · rw [cols,plug,mountB,R4Validity.columns,BTBMS.Tree.cols,List.getElem?_map,
      List.getElem?_append_right e.le,e,Nat.sub_self,List.getElem?_cons_zero,Option.map_some]
    simp only [R4Validity.col,R4Validity.cell,List.map_cons,List.map_nil,R4Validity.enc_empty,
      Nat.sub_add_cancel (by omega : 1 ≤ j)];rfl
  intro i l v
  obtain ⟨K,h⟩ := b.path
  have z := h.adjacent l (v.trans (by rw [b.len];omega))
  rw [cols,R4Validity.columns,List.getElem?_map] at z
  rw [cols,plug,mountB,R4Validity.columns,BTBMS.Tree.cols,List.getElem?_map,
    List.getElem?_append_left (by omega),List.getElem?_take_of_lt v]
  exact ⟨_,_,z⟩

theorem First.not_reach (f : First j p) : ¬ Reach K p := by
  intro h
  have w : j < width p := (List.getElem?_eq_some_iff.mp f.single).1
  have q := f.single.symm.trans (h.adjacent f.wide w)
  cases q

theorem First.not_later (f : First j p) (g : First k p) : j ≤ k := by
  by_contra! a
  obtain ⟨u,v,e⟩ := f.prior _ g.wide a
  have q := g.single.symm.trans e
  cases q

theorem First.divides (f : First j p) (g : Domain p) : p.2.cols.length % j = 0 := by
  rcases g with ⟨_,a⟩|⟨k,p,n,b,rfl⟩
  · exact (f.not_reach a).elim
  have t : First k (next p (n+1)) := by rw [← repeat_eq b n];exact first b _
  have w := (b.ordinary (n+1)).1
  rw [width,cols,R4Validity.columns,List.length_map] at w
  rw [w,(f.not_later t).antisymm (t.not_later f),Nat.mul_mod_left]

theorem above_J (b : Last j p) (a : Reach K p) : (seed K 0).2 < p.2 := by
  obtain ⟨y,x,rfl,t⟩ := host b a.good.tier.1
  rw [raw_seed]
  change (child (V (K+1) 2) 0).val.val < x.val.val
  rw [Ord.Vstart,← rank_lt]
  have cp : (code (Jk (K+1))).columns <+: (code x).columns := by
    rw [← t.shape.beginB];exact List.take_prefix _ _
  obtain ⟨w,h,r⟩ := R5PointAnchor.of_path (R4Prefix.columns (R5PointAnchor.gen x) cp)
  have e := R5PointAnchor.code_inj h
  rw [e] at r
  refine r.lt_of_ne fun z => ?_
  have d : Jk (K+1) = x := by
    letI := R5WEqualityWindow.orderF
    apply Ordinal.typein_injective R5WReselectReview.below
    rw [← R5TriProbe.position,← R5TriProbe.position,z]
  have r0 := t.len
  rw [← d,Ord.Jcols] at r0
  have := t.wide
  change 3 = j+1 at r0;omega

theorem extra (b : Last j p) (a : Reach K p) (d : 3 < j) (n : ℕ) :
    let q := chain j p (seed K 0) (n+1)
    Inside K q ∧ ¬ Domain q ∧ q.2.cols.length = (n+1)*j + 3 := by
  have h := repeats b a (.start (.start 0)) (above_J b a) (n+1)
  have e : (seed K 0).2.cols.length = 3 := by
    have t := width_seed K 0
    rw [width,cols,R4Validity.columns,List.length_map] at t;exact t
  have l := h.2.2.2
  rw [e] at l
  exact ⟨h.1,fun g => by
    have s := First.divides (j:=j) (by rw [chain_step];exact first b _) g
    rw [l,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt d] at s;contradiction,l⟩

end R5Series.Figure.Nest
