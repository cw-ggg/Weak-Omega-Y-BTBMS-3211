import R5SeriesFigureZeroRange

/-! 从任一侧独立恢复零父号双头上界及其正指标。 -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace R5Series.Figure.Gate.Zero
open R5Translator (EqualRank)
open Affine (num num_take)
open BTBMS (Forest)
variable {K i j : ℕ} {p q t s : Data}

def roofY (s : List ℕ) (j : ℕ) : Data :=
  let t := s.take (j+2) ++ [4]
  (t,All.encode t)

def roofB (x : Forest) (j : ℕ) : Data :=
  let u : Forest := .node (x.cols.take j ++ [[(0,.empty),(0,.empty)]])
  (All.decode u,u)

def unY (j : ℕ) (s : List ℕ) :=
  if s < s.take (j+2) ++ [3] then s.take 2 ++ s.drop (j+2) else s

def un (j : ℕ) (s : Data) : Data := (unY j s.1,pullB j 0 s.2)

theorem four (a : Roof K j 0 p) : p.1.take (j+2) ++ [4] = p.1 := by
  rw [← a.base,← All.take_digit (by rw [a.length];omega : j+2 < p.1.length),← a.length,List.take_length]

theorem roof_y (a : Roof K j 0 p) (e : s.1.take (j+2) = p.1.take (j+2)) : roofY s.1 j = p := by
  simp only [roofY,e,four a,All.encode_eq a.good]

theorem roof_b (a : Roof K j 0 p) (e : (cols s).take j = (cols p).take j) : roofB s.2 j = p := by
  have v := List.take_add_one (l:=cols p) (i:=j)
  rw [List.take_of_length_le a.len.le,a.mark] at v
  have d : (BTBMS.Tree.node (s.2.cols.take j ++ [[(0,.empty),(0,.empty)]])) = p.2 := by
    apply R4Validity.enc_injective;apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
    rw [R4Validity.columns,BTBMS.Tree.cols,List.map_append,List.map_take,← R4Validity.columns]
    change (cols s).take j ++ _ = cols p
    rw [e]
    exact Eq.trans (by simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl) v.symm
  simp only [roofB,d,All.decode_eq a.good]

theorem roof (a : Window K j 0 s p) (e : EqualRank s.1 s.2) : roofY s.1 (indexY s.1) = p ∧
    roofB s.2 (indexB s.2) = p := by
  obtain ⟨l,r⟩ := a.indices e
  rw [l,r];exact ⟨roof_y a.roof a.front,roof_b a.roof (a.before e)⟩

theorem first (d : Short K q) : ∃ r, q.1.drop 2 = 2 :: r := by
  obtain ⟨v,e,_⟩ := lower d
  rw [List.drop_eq_getElem_cons v]
  rw [num,List.getElem?_eq_getElem v,Option.getD_some] at e
  exact ⟨_,by rw [e]⟩

theorem under (d : Short K q) (s : List ℕ) : s ++ q.1.drop 2 < s ++ [3] := by
  obtain ⟨_,e⟩ := first d;rw [e];exact List.Lex.append_left _ (.rel (by decide)) _

theorem un_Y (a : Roof K j 0 p) (d : Index K q) (h : q.2 < p.2) :
    unY j (whole j p q).1 = q.1 := by
  have g : Image K j p (whole j p q) := ⟨_,d,h,rfl⟩
  have b := small a d h
  have z := prefix_len a
  have w : p.1.take 2 = q.1.take 2 := by
    rw [(lower (short_good a.good)).2.2.1,(lower b).2.2.1]
  rw [unY,(g.window a).front,whole,enterY]
  split
  · rw [if_pos (under b _),List.take_append_of_le_length (by omega : 2 ≤ (p.1.take (j+2)).length),
      List.take_take,min_eq_left (by omega),w,List.drop_append_of_le_length z.ge,
      List.drop_eq_nil_of_le z.le,List.nil_append,List.take_append_drop]
  · rfl

theorem unpack (a : Roof K j 0 p) (d : Index K q) (h : q.2 < p.2) :
    un j (whole j p q) = q := Prod.ext (un_Y a d h) (pull_B a q)

theorem Image.read (a : Roof K j 0 p) (g : Image K j p s) :
    Index K (un j s) ∧ (un j s).2 < p.2 ∧ s = whole j p (un j s) ∧
      (un j s).1.length ≤ s.1.length ∧ width (un j s) < width s := by
  obtain ⟨q,d,h,rfl⟩ := g
  rw [unpack a d h]
  have l := a.wide
  refine ⟨d,h,rfl,?_,?_⟩
  · rw [whole,enterY];split
    · rw [List.length_append,List.length_drop,prefix_len a];omega
    exact le_rfl
  change width q < width (pack j 0 p q)
  rw [width_pack a];omega

end R5Series.Figure.Gate.Zero
