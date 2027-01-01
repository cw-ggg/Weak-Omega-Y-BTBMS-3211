import R5ZPasteLoop
/-! 首两头之一带附高时先降至三个同根头，正父号沿父列回退。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZPaste
open R5Global
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (code bare duo child)
open R5WReselectReview (Cut)
variable {a b u : Expr} {d c : Column} {p n : ℕ} {x z : Cut}

theorem marker {P : Column} (g : Generated (b.snoc (P.snoc 1 a))) (ne : a ≠ .nil) :
    R4Prefix.Path (b.snoc (P.snoc 1 (.snoc .nil (bare (b.columns.length+1)))))
      (b.snoc (P.snoc 1 a)) := by
  let i := b.columns.length+1
  obtain ⟨c,t,e⟩ : ∃ c t, a.columns = c :: t := by
    cases h : a.columns with
    | nil => exact (ne (Scope.cols_inj h)).elim
    | cons c t => exact ⟨_,_,rfl⟩
  have chk := Scope.ok_snoc.mp (show Scope.OK _ _ _ (Expr.nil.snoc c) from by
    have v : R4Prefix.Path (b.snoc (P.snoc 1 (Expr.nil.snoc c))) (b.snoc (P.snoc 1 a)) :=
      R4Prefix.height g ⟨t,e.symm⟩
    exact (Scope.last_fits (Scope.ok_snoc.mp (Scope.generated_ok (R4Prefix.generated g v))).2).2.2.2.2)
  have l : i ≤ Scope.headP c := by simpa [i] using chk.2.1
  obtain ⟨q,v,w⟩ := Ordinary.first (show c ≠ .nil from by intro d;rw [d] at l;exact Nat.not_succ_le_zero _ l)
  have r : q = i := by
    obtain ⟨t',e'⟩ := w
    have k := (chk.2.2 (q,v) (by rw [← e'];simp [Column.entries])).2.1
    rw [Scope.headP,Scope.baseOf,← e'] at l
    change i ≤ q at l
    change 0+b.columns.length+1+0+1 > q at k
    unfold i at *;omega
  subst q
  exact R4Prefix.Archive.atom g (.inside (.trans (.trans (.inside (.columns List.nil_prefix))
      (.heads (by simp) w)) (.columns ⟨t,e.symm⟩)))

theorem number (g : Generated (b.snoc d)) (w : (Column.snoc .nil 1 a).entries <+: d.entries)
    {j : ℕ} {y : Expr} (m : (j,y) ∈ d.entries) : j = 1 := by
  have f := (Scope.ok_snoc.mp (Scope.generated_ok g)).2.2 (j,y) m
  obtain ⟨t,h⟩ := w
  have k : j ≤ 1 := by
    have u := f.2.2.1
    rw [Scope.headP,Scope.baseOf,← h] at u;exact u
  exact k.antisymm f.1

theorem base_one (g : Generated (b.snoc d)) (k : High d)
    (w : (Column.snoc .nil 1 a).entries <+: d.entries) : R4Prefix.Path (b.snoc trio) (b.snoc d) := by
  by_cases m : a = .nil
  · subst a
    obtain ⟨t,h⟩ := w
    cases t with
    | nil => rw [List.append_nil] at h;exact ((high_iff.mp k).2.1 (column_eq h.symm)).elim
    | cons r t =>
      obtain ⟨j,y⟩ := r
      obtain rfl := number (a:=.nil) g ⟨_,h⟩ (show (j,y) ∈ d.entries by rw [← h];simp)
      by_cases z : y = .nil
      · subst y
        cases t with
        | nil => exact ((high_iff.mp k).2.2 (column_eq h.symm)).elim
        | cons r t =>
          obtain ⟨p,v⟩ := r
          obtain rfl := number (a:=.nil) g ⟨_,h⟩ (show (p,v) ∈ d.entries by rw [← h];simp)
          exact R4Prefix.head_bare (x:=v) g ⟨t,h⟩
      have u := R4Prefix.heads (c:=(bare 1).snoc 1 y) g (by simp) ⟨t,h⟩
      exact ((marker (R4Prefix.generated g u) z).head
        ⟨by simp,2,LetterHeight.special b (bare 1) 0 .nil 2 (by decide)⟩).trans u
  have u := R4Prefix.heads g (by simp) w
  exact ((marker (R4Prefix.generated g u) m).head
    ⟨by simp,2,LetterHeight.special b .nil 0 .nil 3 (by decide)⟩).trans u

theorem carry_high (pos : 0 < p) (atp : b.columns[p-1]? = some c)
    (g : Generated (b.snoc (bare p))) (h : High c) :
    ∃ t, Scope.headP t = Scope.headP c ∧ High t ∧ R4Prefix.Path (b.snoc t) (b.snoc (bare p)) := by
  have hp := List.getElem?_eq_some_iff.mp atp
  have l : p ≤ b.columns.length := by have := hp.1;omega
  let d := b.columns.length+1-p
  let a := Expr.ofColumns (b.columns.drop p)
  have src : Expr.ofColumns ((b.snoc (bare p)).columns.drop p) = a.snoc (bare p) := by
    apply Scope.cols_inj
    rw [TBMSY.Band.list_columns,Expr.columns,List.drop_append_of_le_length l,Expr.columns]
    simp [a,TBMSY.Band.list_columns]
  have bnd : ¬(p ≤ 0 ∨ 0+(b.snoc (bare p)).columns.length < p ∨ b.columns.length+1 ≤ p) := by
    simp only [Expr.columns,List.length_append,List.length_singleton];omega
  have ls : ((b.snoc (bare p)).columns[p-1]?).getD .nil = c := by
    rw [Expr.columns,List.getElem?_append_left hp.1,atp];rfl
  have rt : retain p d c.entries [] = c.entries := by cases c.entries <;> rw [retain]
  let t := Column.ofEntries (c.entries.map (fun z => (z.1,raise p d z.2)))
  let y := Expr.ofColumns (b.columns ++ t :: (raise p d a).columns)
  have st : Raw.fs (b.snoc (bare p)) 1 = some y := by
    rw [Raw.fs,bare,Raw.run,locate,Nat.zero_add]
    change splice 0 (b.snoc (bare p)) ⟨p,b.columns.length+1,.nil,0,false⟩ 1 = _
    simp only [splice,bnd,ite_false,Nat.sub_zero,ls,src,Column.entries,show b.columns.length+1-p = d by rfl,rt]
    rw [if_neg (by simp)]
    simp only [loop,prepend,Column.entries,List.map_nil,List.nil_append,reduceCtorEq,ite_false,
      Nat.zero_add,one_mul,show b.columns.length+1-p = d by rfl,replace,fixed0,TBMSY.Band.list_columns]
    rw [List.append_nil]
  have z : R4Prefix.Path y (b.snoc (bare p)) := .single ⟨by simp,1,st⟩
  have r : R4Prefix.Path (b.snoc t) y := by
    apply R4Prefix.columns (R4Prefix.generated g z)
    rw [Expr.columns,show y.columns = _ from TBMSY.Band.list_columns _]
    exact ⟨(raise p d a).columns,by simp⟩
  refine ⟨_,?_,?_,r.trans z⟩
  · rw [Scope.headP,Scope.headP,show t.entries = _ from TBMS.Geometry.entries_of_list _]
    cases c.entries <;> rfl
  rw [High,show t.entries = _ from TBMS.Geometry.entries_of_list _]
  exact mt (small_map (undo (f:=id) (fun _ e => e) _ _)) h

theorem back (s : Dense b.columns.tail) (g : Generated (b.snoc d)) (m : High d) :
    R4Prefix.Path (b.snoc trio) (b.snoc d) := by
  induction d using (measure Scope.headP).wf.induction with
  | h d ih =>
    obtain ⟨p,v,f⟩ := Ordinary.first (high_iff.mp m).1
    have r : Scope.headP d = p := by obtain ⟨_,e⟩ := f;rw [Scope.headP,← e];rfl
    have a := R4Prefix.head_bare g f
    obtain ⟨l,u⟩ := Ordinary.fits (R4Prefix.generated g a)
    rcases (show 1 ≤ p from l).eq_or_lt with e|h
    · rw [← e] at f;exact base_one g m f
    have w : p-1 < b.columns.length := by omega
    let c := b.columns[p-1]
    have high : High c := s _ (List.mem_of_getElem? (i:=p-2) (by
      rw [List.getElem?_tail,show p-2+1=p-1 by omega,List.getElem?_eq_getElem w]))
    obtain ⟨t,y,k,j⟩ := carry_high l (List.getElem?_eq_getElem w) (R4Prefix.generated g a) high
    let u := Expr.ofColumns (b.columns.take (p-1))
    have atp : (u.snoc c).columns <+: b.columns := by
      rw [Expr.columns,show u.columns = _ from TBMSY.Band.list_columns _,← List.take_succ_eq_append_getElem w]
      exact List.take_prefix _ _
    have gen := R4Prefix.generated g (R4Prefix.columns g (atp.trans (List.prefix_append _ _)))
    obtain ⟨q,v',f'⟩ := Ordinary.first (high_iff.mp high).1
    have b0 := (Ordinary.fits (R4Prefix.generated gen (R4Prefix.head_bare gen f'))).2
    rw [show u.columns = _ from TBMSY.Band.list_columns _,List.length_take] at b0
    have e : Scope.headP c = q := by obtain ⟨_,e⟩ := f';rw [Scope.headP,← e];rfl
    have b1 : Scope.headP t < Scope.headP d := by rw [y,e,r];omega
    exact (ih t b1 (R4Prefix.generated g (j.trans a)) k).trans (j.trans a)
end R5ZPaste
