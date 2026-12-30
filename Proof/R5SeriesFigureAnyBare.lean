import R5SeriesFigureAnyDigit

/-! 双头的第二父号为零时，删去第二裸头得到一个真实单头。 -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace R5Series.Figure.All
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open Grid (Stamp dbl)
open R5WReselectReview (Cut)
open R5PointAnchor (child)
open R5TriProbe (R)
open Affine (num)
open TBMS.Native (Column)
variable {K j i n r m d : ℕ} {p q : Data} {A : Table} {y : GeneratedExpr} {x : Cut}
  {cs : List TBMS.Native.Column}

structure Stem (K r : ℕ) (A : Table) (cs : List TBMS.Native.Column) : Prop where
  shape : Shape K (A.take (cs.length+2)) cs
  cross : Cross A 2 1
  attached : Attached A 0 2
  size : A.n = cs.length+2+1
  peak : A.Peak (cs.length+2) G (r+2)
  live : 2 ≤ r

def Bare (K j r : ℕ) (p : Data) := ∃ y x cs, p = raw y x ∧ cs.length = j ∧
  Stem K r (board y) cs ∧ (R5PointAnchor.code x).columns = cs ++ [R5PointAnchor.bare (r+1)]

def dropB (x : BTBMS.Forest) (j : ℕ) : BTBMS.Forest := .node (x.cols.take j ++ [[(first x j,.empty)]])

def erase (p : Data) (j : ℕ) : Data :=
  (p.1.take (j+2) ++ [num p.1 (j+2) - 1],dropB p.2 j)

theorem erase_cols (p : Data) (j : ℕ) : cols (erase p j) =
    (cols p).take j ++ [R5PointAnchor.bare (first p.2 j+1)] := by
  rw [cols,erase,dropB,R4Validity.columns,BTBMS.Tree.cols,List.map_append,List.map_take,← R4Validity.columns]
  simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl

theorem down_cut (q : A.Peak i Grid.H 2) : (term q 1).take (i+1) = q.down := by
  have l := q.left
  have w : i+1 ≤ (term q 1).n := by rw [term_n,border,one_mul];omega
  exact take_eq (((take_same _ _).restrict (w.trans_eq (term_n q 1))).trans (tiles q 1).start) w rfl

theorem erase_weak (w : (board y).n = j+1) (q : (board y).Peak j Grid.H 2) :
    ∃ v : GeneratedExpr, board v = q.down ∧ v.val.val = y.val.val.take j ++ [num y.val.val j - 1] := by
  have u : Nest.Real (board y) := ⟨_,rfl⟩
  obtain ⟨v,h⟩ := (u.copy w q 1).take (j+1)
  rw [down_cut q] at h
  obtain ⟨s,l,e,f,g⟩ := Affine.reduce ((code_n _).symm.trans w) q
  have eq : v.val = s := code_injective (h.trans e.symm)
  have q' : (code s).take j = (code y.val).take j := by
    change (code s).take j = (board y).take j
    have e0 : code s = q.down := e
    rw [e0,← down_cut q,take_take _ (Nat.le_succ _),term_cut _ _ le_rfl]
  have a : OmegaY.Expansion.Dynamics.take s j = OmegaY.Expansion.Dynamics.take y.val j := by
    apply code_injective;rw [code_take,code_take,q']
  have z : j < s.val.length := by unfold len at l;omega
  refine ⟨v,h,?_⟩
  have h' : s.val.take j = y.val.val.take j := congrArg Subtype.val a
  rw [eq,← h',g,Nat.add_sub_cancel,num,List.getElem?_eq_getElem z,Option.getD_some,
    ← List.take_succ_eq_append_getElem z,← l,len,List.take_length]

theorem erase_ordinary (w : (R5PointAnchor.code x).columns.length = j+1)
    (e : (R5PointAnchor.code x).columns[j]? = some (dbl r m)) :
    ∃ z : Cut, (R5PointAnchor.code z).columns = (R5PointAnchor.code x).columns.take j ++ [R5PointAnchor.bare (r+1)] := by
  let b := TBMS.Native.Expr.ofColumns ((R5PointAnchor.code x).columns.take j)
  have eq : R5PointAnchor.code x = b.snoc (dbl r m) := by
    apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
    have h := List.take_succ_eq_append_getElem (l:=(R5PointAnchor.code x).columns) (i:=j) (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at e
    rw [← w,List.take_length,Option.some.inj e] at h
    rw [TBMS.Native.Expr.columns,TBMSY.Band.list_columns,h.symm]
  have a : R4Prefix.Path (b.snoc (R5PointAnchor.bare (r+1))) (R5PointAnchor.code x) := by
    have t := R5PointAnchor.gen x
    rw [eq] at t ⊢
    exact R4Prefix.heads t (by simp [R5PointAnchor.bare]) (List.prefix_append _ _)
  obtain ⟨z,g,_⟩ := R5PointAnchor.of_path a
  exact ⟨_,by rw [g,TBMS.Native.Expr.columns,TBMSY.Band.list_columns]⟩

theorem strip (g : Good K p) (w : width p = j+1) (l : 3 ≤ j)
    (a : 2 ≤ r) (v : (cols p)[j]? = some (dbl r 0)) : Bare K j r (erase p j) := by
  obtain ⟨y,x,rfl,s⟩ := g
  have f := left_dbl v
  have h := (erase_cols (raw y x) j)
  rw [f] at h
  change (R5PointAnchor.code x).columns.length = j+1 at w
  change (R5PointAnchor.code x).columns[j]? = _ at v
  obtain ⟨z,c⟩ := erase_ordinary w v
  have k : (board y).n = j+2+1 := by rw [s.len,w]
  obtain ⟨i,m,b,_,_,d⟩ := s.atCol (j:=j) (by omega) (by omega)
  obtain ⟨rfl,rfl⟩ : i = r ∧ m = 0 := by simpa [dbl,R5PointAnchor.bare] using d.symm.trans v
  obtain ⟨u,t,e⟩ := erase_weak k b.peak
  have len : ((R5PointAnchor.code x).columns.take j).length = j := by rw [List.length_take];omega
  refine ⟨u,z,_,Prod.ext e.symm (R4Validity.enc_injective
    (TBMSY.BTBMS.NER.Raw.Scope.cols_inj (h.trans c.symm))),len,?_,c⟩
  rw [t]
  have base : Digit.Base y.val := fun {_ _} u => (s.cross (lt u) le_rfl u).1
  refine ⟨?_,?_,?_,?_,?_,a⟩
  · rw [len,← down_cut b.peak,take_take _ (Nat.le_succ _),term_cut _ _ le_rfl];exact s.take l
  · rw [← down_cut b.peak];exact (s.cross.next b.peak le_rfl _).take _
  · rw [← down_cut b.peak];exact (s.attached.next b.peak le_rfl _).take _
  · rw [len,Peak.down_n]
  rw [len];exact bottom base b

end R5Series.Figure.All
