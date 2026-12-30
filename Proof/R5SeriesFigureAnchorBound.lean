import R5SeriesFigureAnchorRange

/-! 单出口的两个独立判据。弱侧各数不低于入口数，普通侧各列不低于入口单头。 -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace R5Series.Figure.Gate
open R5WReselectReview (Cut)
open R5PointAnchor (code bare)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Translator (EqualRank)
open Affine (num num_take)
open TBMS.Native (columnCmp Column)
open BTBMS (Forest)
variable {K j r i h : ℕ} {p q s t : Data} {y v u : GeneratedExpr} {x z : Cut}

theorem attached_lower (a : Attached (board v) 0 2) (l : 2 ≤ i) (w : i < v.val.val.length) :
    2 ≤ num v.val.val i := by
  let s := OmegaY.Expansion.Dynamics.take v.val (i+1)
  have b : len s = i+1 := by change (v.val.val.take _).length = _;rw [List.length_take,min_eq_left w]
  have e : OmegaY.Normalization.Scale.code s G 0 i := by
    rw [code_take];exact take_bit.mpr ⟨by omega,(a le_rfl (by decide) l (by rw [board,code_n];exact w)).mpr ⟨rfl,rfl⟩⟩
  rw [← num_take _ (Nat.lt_succ_self i)]
  change 2 ≤ num s.val i
  obtain ⟨t,c,m,d,f⟩ := Digit.Adjacent.split b (by omega)
  rw [f,← d] at e ⊢
  cases m with
  | zero => exact (snoc_blank c e).elim
  | succ m =>
    change 2 ≤ (t.val ++ [m+1+1])[t.val.length]?.getD 0
    rw [List.getElem?_concat_length,Option.getD_some];omega

theorem Index.proof (a : Anchor K j r y x) (b : Index K (raw v z)) (l : z.val.val < x.val.val) :
    Attached (board v) 0 2 ∧ (board v).take 2 = R5Series.base (K+2) ∧ 2 < (board v).n := by
  obtain ⟨u,t,_,g,c,_,_,m⟩ := a.place b.info.1 ((Nest.rank_lt _ _).mpr l)
  have e : v = u := Subtype.ext (Subtype.ext ((b.equal g).mpr rfl))
  rw [e];exact ⟨c.attached,c.base,lt_of_not_ge fun w => b.info.1.ne ((wt_empty w).symm.trans m)⟩

theorem port_bound {c : TBMS.Native.Column} (h : r < j) (t : ∀ e ∈ c.entries, 0 < e.1) :
    columnCmp (Socket.port r j c) (R5PointAnchor.bare (r+1)) ≠ .lt := by
  open TBMS.Native in
    by_cases a : c = .nil
    · rw [a,Socket.port_nil,(columnCmp_eq_iff _ _).mpr rfl];simp
    have e : (Exit.mk j).column c = (Exit.mk j).cells c := by cases c <;> first | contradiction | rfl
    have v : c.entries ≠ [] := by
      intro g;apply a;apply TBMSY.BTBMS.NER.Raw.column_eq;exact g
    rw [Socket.port,if_neg a,e,columnCmp,column_comparators,Exit.ents]
    cases k : c.entries with
    | nil => contradiction
    | cons q cs =>
      have w := t q (by rw [k];simp)
      simp [R5PointAnchor.bare,Column.entries,lexRun,Exit.cell,entryCmp,
        Nat.compare_eq_gt.mpr (by omega : r+1 < q.1+j)]

def ClearY (j h : ℕ) (s : List ℕ) := ∀ i, j+2 ≤ i → i < s.length → h ≤ num s i

def ClearB (j r : ℕ) (x : Forest) := ∀ i, j ≤ i → ∀ c,
  (R4Validity.enc x).columns[i]? = some c → columnCmp c (R5PointAnchor.bare (r+1)) ≠ .lt

theorem Occupied.clear (b : Occupied K j r p s) (f : Roof K j r p) (g : 0 < r) :
    ClearY j (num p.1 (r+2)+1) s.1 ∧ ClearB j r s.2 := by
  obtain ⟨y,x,rfl,a⟩ := anchor f g
  obtain ⟨q,d,l,rfl⟩ := b
  obtain ⟨v,z,rfl,e⟩ := d
  obtain ⟨m,_,_⟩ := Index.proof a ⟨_,_,rfl,e⟩ l
  constructor
  · intro i u w
    have v' : ((raw y x).1.take (j+2)).length = j+2 := by rw [List.length_take,f.length];omega
    rw [pack,Affine.step,List.length_append,v',List.length_map,List.length_drop] at w
    have t := attached_lower (i:=2+(i-(j+2))) m (by omega) (by change _ < j+2+(v.val.val.length-2) at w;omega)
    rw [pack,Affine.step,num,num,List.getElem?_append_right (by omega),v',List.getElem?_map,List.getElem?_drop]
    change _ ≤ ((v.val.val[2+(i-(j+2))]?).map _).getD _
    have k : 2+(i-(j+2)) < v.val.val.length := by change _ < j+2+(v.val.val.length-2) at w;omega
    rw [num,List.getElem?_eq_getElem k,Option.getD_some] at t
    rw [List.getElem?_eq_getElem k,Option.map_some,Option.getD_some,f.digits,num];omega
  intro i u c q
  change (R4Validity.enc (placeB j r x.val.val z.val.val)).columns[i]? = _ at q
  rw [place_code a z,Socket.out_cols,Socket.run,List.getElem?_append_right (by rw [a.count];exact u),a.count,
    List.getElem?_map] at q
  obtain ⟨k,o,rfl⟩ := Option.map_eq_some_iff.mp q
  apply port_bound a.earlier
  rw [R5PointAnchor.code,R4Validity.columns,List.getElem?_map] at o
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp o
  intro n b;rw [R4Validity.entries] at b
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp b;exact Nat.succ_pos _

theorem Window.test (a : Window K j r p q) (e : EqualRank p.1 p.2) (h : 0 < r) :
    (Occupied K j r q p ↔ ClearY j (num q.1 (r+2)+1) p.1) ∧
    (Occupied K j r q p ↔ ClearB j r p.2) := by
  rcases a.sectional e h with b|⟨s,t,w⟩
  · exact ⟨iff_of_true b (b.clear a.roof h).1,iff_of_true b (b.clear a.roof h).2⟩
  obtain ⟨p',d,_,z⟩ := t
  have l : j+2 ≤ s.1.length := by
    rw [z,pack,Affine.step,List.length_append,List.length_take,a.roof.length];omega
  have k : j ≤ width s := by
    have m := a.roof.len;rw [Nest.Floor.wide] at m
    rw [Nest.Floor.wide,z,pack,placeB,BTBMS.Tree.cols,List.length_append,List.length_take];omega
  obtain ⟨c,o,u⟩ := w.col
  exact ⟨⟨fun b => (b.clear a.roof h).1,fun f => (w.digit.not_ge (f _ l w.word)).elim⟩,
    ⟨fun b => (b.clear a.roof h).2,fun f => (f _ k _ o u).elim⟩⟩

end R5Series.Figure.Gate
