import R5GlobalSplice

/-! 普通侧首头的父链下降，允许任意附高。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Global.Ordinary
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (code bare child)
open R5WReselectReview (Cut)
variable {a b u : Expr} {d c : Column} {p n : ℕ} {x z : Cut}

theorem first (e : c ≠ .nil) : ∃ q v, (Column.nil.snoc q v).entries <+: c.entries := by
  cases r : c.entries with
  | nil => exact (e (column_eq r)).elim
  | cons a t => exact ⟨a.1,a.2,t,rfl⟩

theorem carry (pos : 0 < p) (atp : b.columns[p-1]? = some c)
    (g : Generated (b.snoc (bare p))) {q : ℕ} {v : Expr}
    (h : (Column.nil.snoc q v).entries <+: c.entries) :
    R4Prefix.Path (b.snoc (bare q)) (b.snoc (bare p)) := by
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
    rw [Raw.fs,bare,run,locate,Nat.zero_add]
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
  have k : (Column.nil.snoc q (raise p d v)).entries <+: t.entries := by
    rw [show t.entries = _ from TBMS.Geometry.entries_of_list _]
    exact h.map (fun z => (z.1,raise p d z.2))
  exact (R4Prefix.head_bare (R4Prefix.generated g (r.trans z)) k).trans (r.trans z)

theorem fits (g : Generated (b.snoc (bare p))) : 0 < p ∧ p ≤ b.columns.length := by
  have z := Scope.last_fits (Scope.ok_snoc.mp (Scope.generated_ok g)).2
  exact ⟨z.1,Nat.le_of_lt_succ (by simpa using z.2.1)⟩

theorem reach (s : Solid b.columns.tail) (g : Generated (b.snoc (bare p))) :
    R4Prefix.Path (b.snoc (bare 1)) (b.snoc (bare p)) := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    obtain ⟨l,u⟩ := fits g
    rcases (show 1 ≤ p from l).eq_or_lt with e|h
    · rw [show p = 1 by omega]
    have w : p-1 < b.columns.length := by omega
    let c := b.columns[p-1]
    have a : c ≠ .nil := by
      intro e
      apply s
      have k : b.columns.tail[p-2]? = some .nil := by
        rw [List.getElem?_tail,show p-2+1 = p-1 by omega,List.getElem?_eq_getElem w];exact congrArg some e
      exact List.mem_of_getElem? k
    obtain ⟨q,v,f⟩ := first a
    have t := carry l (List.getElem?_eq_getElem w) g f
    have z := R4Prefix.generated g t
    let d := Expr.ofColumns (b.columns.take (p-1))
    have atp : (d.snoc c).columns <+: b.columns := by
      rw [Expr.columns,show d.columns = _ from TBMSY.Band.list_columns _,← List.take_succ_eq_append_getElem w]
      exact List.take_prefix _ _
    have k := R4Prefix.columns g (atp.trans (show b.columns <+: (b.snoc (bare p)).columns from List.prefix_append _ _))
    have r := R4Prefix.generated g k
    have u0 := (fits (R4Prefix.generated r (R4Prefix.head_bare r f))).2
    rw [show d.columns = _ from TBMSY.Band.list_columns _,List.length_take] at u0
    exact (ih q (by omega) z).trans t

theorem room (s : Solid (code x).columns.tail) (e : ∃ cs, (code x).columns = .nil :: cs)
    (k : d ≠ .nil) (m : ((code x).snoc d).columns <+: (code z).columns) : ∃ t, RoomB x t := by
  obtain ⟨q,v,u⟩ := first k
  have a := R4Prefix.columns (R5PointAnchor.gen z) m
  have b := (R4Prefix.head_bare (R4Prefix.generated (R5PointAnchor.gen z) a) u).trans a
  obtain ⟨t,f,_⟩ := R5PointAnchor.of_path ((reach s (R4Prefix.generated (R5PointAnchor.gen z) b)).trans b)
  exact ⟨t,e,f⟩
end R5Global.Ordinary
