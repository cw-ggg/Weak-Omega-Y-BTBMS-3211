import R5SeriesFigureAnyDrop

/-! 普通侧的单边刻画只要求标准、J 前缀以及后面每列两个裸头。 -/
set_option autoImplicit false
set_option maxHeartbeats 980000
namespace R5Series.Figure.All
open TBMS.Native TBMSY.BTBMS.NER.Raw
open R5PointAnchor (code child bare)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Grid (dbl)
open BTBMS (Forest)
variable {K j i N n m r u v : ℕ} {p q : Data} {z : Cut} {x : Forest}

structure Double (K : ℕ) (x : Forest) : Prop where
  real : ∃ z : Cut, x = z.val.val
  base : (R4Validity.enc x).columns.take 3 = (code (Ord.Jk (K+1))).columns
  shape : ∀ i, 3 ≤ i → i < (R4Validity.enc x).columns.length →
    ∃ r m, (R4Validity.enc x).columns[i]? = some (dbl r m)

theorem double (a : Good K p) : Double K p.2 := by
  obtain ⟨y,x,rfl,t⟩ := a
  refine ⟨⟨_,rfl⟩,t.beginB,fun i l w => ?_⟩
  obtain ⟨_,_,_,_,_,e⟩ := t.atCol (j:=i) (by omega) w
  exact ⟨_,_,e⟩

theorem Double.wide (d : Double K p.2) : 3 ≤ width p := by
  have h := congrArg List.length d.base
  rw [Ord.Jcols,List.length_take,List.length_cons,List.length_cons,List.length_cons,List.length_nil] at h
  change 3 ≤ (R4Validity.enc p.2).columns.length;omega

theorem bounds (h : (code z).columns[i]? = some (dbl r m)) : r < i ∧ m < i := by
  let b := Expr.ofColumns ((code z).columns.take i)
  have e : b.columns.length = i := by
    rw [TBMSY.Band.list_columns,List.length_take,min_eq_left (List.getElem?_eq_some_iff.mp h).1.le]
  have a : Generated (b.snoc (dbl r m)) := by
    apply R4Prefix.generated (R5PointAnchor.gen z)
    apply R4Prefix.columns (R5PointAnchor.gen z)
    rw [Expr.columns,TBMSY.Band.list_columns]
    have t := List.take_prefix (i+1) (code z).columns
    rw [List.take_add_one,h] at t;exact t
  obtain ⟨_,g⟩ := R4Prefix.Ctx.root.ok (x:=b.snoc (dbl r m)) a
  have k := (Scope.ok_snoc.mp g).2.2
  have l := (k (r+1,.nil) (by simp [dbl,bare,Column.entries])).2.1
  have f := (k (m+1,.nil) (by simp [dbl,bare,Column.entries])).2.1
  simp only [e,Nat.zero_add] at l f;omega

theorem Double.below (d : Double K p.2) : p.2 < (Ord.V (K+1) 2).val.val := by
  obtain ⟨z,a⟩ := d.real
  rw [a]
  apply (Nest.rank_lt _ _).mp
  apply rank_prior.mpr
  have b : (code z).columns.take 3 = (code (Ord.Jk (K+1))).columns := by rw [← d.base,a];rfl
  rw [Ord.codeV,Expr.columns]
  rcases d.wide.eq_or_lt with u|u
  · have w : (code z).columns.length = 3 := by rw [width,cols,a] at u;exact u.symm
    rw [List.take_of_length_le w.le] at b
    rw [b]
    simpa only [List.append_nil] using prior.prepend (cs:=[]) (ds:=[R5PointAnchor.band 3 (2+1)]) rfl
      (code (Ord.Jk (K+1))).columns
  obtain ⟨r,m,v⟩ := d.shape 3 le_rfl u
  rw [a] at v
  obtain ⟨l,k⟩ := bounds (z:=z) v
  have e : (code (Ord.Jk (K+1))).columns.length = 3 := by rw [Ord.Jcols];rfl
  exact before (i:=3) (by rw [List.take_append_of_le_length e.ge,List.take_of_length_le e.le,b]) v
    (by rw [List.getElem?_append_right e.le,e];rfl) (below_triple (by omega) (by omega))

theorem Double.bound (d : Double K q.2) (w : width q = N) : q.2 ≤ (seed K (N-3)).2 := by
  obtain ⟨z,a⟩ := d.real
  have l : 3 ≤ N := d.wide.trans_eq w
  have b := (mother K).bound w l a d.below
  rw [raw_next,← raw_seed,(good_seed _ _).full (by rw [width_seed];omega)] at b
  exact b

theorem same (a : (cols q).take i = (cols p).take i) (b : (cols q)[i]? = (cols p)[i]?) :
    (cols q).take (i+1) = (cols p).take (i+1) := by rw [List.take_add_one,List.take_add_one,a,b]

theorem tiny (e : (cols q).take i = (cols p).take i) (a : (cols q)[i]? = some (dbl r m))
    (b : (cols p)[i]? = some (dbl u v)) (l : q.2 ≤ p.2)
    (h : (cols q).take (i+1) ≠ (cols p).take (i+1)) : r < u ∨ r = u ∧ m < v := by
  by_contra! t
  by_cases k : u < r ∨ u = r ∧ v < m
  · exact l.not_gt ((prior_iff _ _).mp (before e.symm b a (column_lt k)))
  obtain ⟨rfl,rfl⟩ : r = u ∧ m = v := by omega
  exact h (same e (a.trans b.symm))

theorem below (e : (cols q).take i = (cols p).take i) (a : (cols q)[i]? = some (dbl r m))
    (b : (cols p)[i]? = some (dbl u v)) (l : q.2 < (cut p (i+1)).2) : r < u ∨ r = u ∧ m < v := by
  apply tiny e a b (l.le.trans (smaller _ _))
  intro f
  have d := cols_inj (p:=cut q (i+1)) (q:=cut p (i+1)) (by rw [cols_cut,cols_cut,f])
  exact l.not_ge (d ▸ smaller q (i+1))

theorem descend (d : Double K q.2) (w : width q = N) (t : Here K N i p)
    (e : (cols q).take i = (cols p).take i) (l : q.2 ≤ p.2)
    (h : (cols q).take (i+1) ≠ (cols p).take (i+1)) :
    0 < first p.2 i ∧ q.2 ≤ (change N i p).2 := by
  obtain ⟨r,m,a⟩ := d.shape i t.pos (t.under.trans_eq w.symm)
  have b := t.fields.2.2.2.2
  have v := tiny e a b l h
  have z : 0 < first p.2 i := by have := t.fields.2.2.2.1;omega
  obtain ⟨x,s⟩ := d.real
  refine ⟨z,(t.fan z).bound w t.under.le s ((prior_iff _ _).mp ?_)⟩
  have k := e.trans t.front
  by_cases y : 0 < top p i
  · exact before k a (by rw [lower,if_pos y,cols_cut,List.getElem?_take_of_lt (Nat.lt_succ_self _),b])
      (column_lt v)
  exact before k a (t.strip z (by omega)).col (below_bare (by omega) _)

end R5Series.Figure.All
