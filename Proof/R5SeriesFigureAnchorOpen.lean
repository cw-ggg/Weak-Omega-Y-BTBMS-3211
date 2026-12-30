import R5SeriesFigureAnchorBound

/-! 单出口指标由两侧各自读回。每个顶层空列都还原，列内的附高完整逆移。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Series.Figure.Gate
open R5WReselectReview (Cut)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open Affine (num num_take)
open BTBMS (Forest Tree)
open BTBMS.Scan (shift treeMap_map treeMap_id treeMapCols_eq_map treeMapCol_eq_map)
variable {K j r i : ℕ} {p q s t : Data} {y v u : GeneratedExpr} {x z : Cut}

theorem top_two (a : Attached (board v) 0 2) (w : 2 < (board v).n) : num v.val.val 2 = 2 := by
  let s := OmegaY.Expansion.Dynamics.take v.val 3
  rw [board,code_n,len] at w
  rw [← num_take _ (by decide : 2 < 3)]
  apply Move.two (s:=s) (by change (v.val.val.take 3).length = _;rw [List.length_take,min_eq_left w])
  rw [code_take]
  refine ⟨take_bit.mpr ⟨by decide,(a le_rfl (by decide) le_rfl (by rw [board,code_n];exact w)).mpr ⟨rfl,rfl⟩⟩,?_⟩
  intro g i t
  have z := (take_bit.mp t).2
  obtain ⟨rfl,rfl⟩ := (a (Nat.zero_le _) (Table.lt z) le_rfl (bound z)).mp z
  exact ⟨le_rfl,fun _ => le_rfl⟩

theorem Index.basic (a : Roof K j r p) (h : 0 < r) (d : Index K q) (l : q.2 < p.2) :
    2 < q.1.length ∧ num q.1 2 = 2 ∧ q.1.take 2 = p.1.take 2 := by
  obtain ⟨y,x,rfl,b⟩ := anchor a h
  obtain ⟨v,z,rfl,m⟩ := d
  obtain ⟨att,k,w⟩ := Index.proof b ⟨_,_,rfl,m⟩ l
  refine ⟨(show 2 < len v.val from w.trans_eq (code_n _)),top_two att w,?_⟩
  have t : OmegaY.Expansion.Dynamics.take v.val 2 = OmegaY.Expansion.Dynamics.take y.val 2 := by
    apply code_injective;rw [code_take,code_take]
    exact k.trans (by change _ = (board y).take 2;rw [← take_take _ (by decide : 2 ≤ 5),b.shape.beginY,begin2 (by omega : 1 ≤ K+2)])
  exact congrArg Subtype.val t

theorem prefix_len (a : Roof K j r p) : (p.1.take (j+2)).length = j+2 := by
  rw [List.length_take,a.length];omega

theorem width_pack (a : Roof K j r p) (q : Data) : width (pack j r p q) = j+width q := by
  have u := a.len;rw [Nest.Floor.wide] at u
  have m : q.2 = .node q.2.cols := by cases q.2;rfl
  rw [Nest.Floor.wide,Nest.Floor.wide,pack,placeB,Tree.cols,List.length_append,List.length_take,
    List.length_map,shift,m,Tree.map,treeMapCols_eq_map,Tree.cols,List.length_map,Tree.cols];omega

theorem length_pack (a : Roof K j r p) (h : 0 < r) (d : Index K q) (l : q.2 < p.2) :
    (pack j r p q).1.length = j+q.1.length := by
  have v := (d.basic a h l).1
  rw [pack,Affine.step,List.length_append,prefix_len a,List.length_map,List.length_drop];omega

theorem Occupied.window (b : Occupied K j r p s) (a : Roof K j r p) (h : 0 < r) : Window K j r s p := by
  obtain ⟨q,d,l,rfl⟩ := b
  obtain ⟨m,e⟩ := occupy a h d l
  obtain ⟨v,t,_⟩ := d.basic a h l
  have y : j+2 < (pack j r p q).1.length := by rw [length_pack a h d l];omega
  have u := prefix_len a
  refine ⟨a,?_,(lt m.rank a.good.rank).mpr e,y⟩
  rw [flat,if_pos h]
  apply le_trans _ (pre_le _ (j+2+1))
  apply Eq.le
  rw [All.take_digit y,All.erase,pack,Affine.step,List.take_append_of_le_length u.ge,List.take_of_length_le u.le]
  rw [num,num,List.getElem?_append_right u.le,u,Nat.sub_self,List.getElem?_map,List.getElem?_drop,
    Nat.add_zero,List.getElem?_eq_getElem v,Option.map_some,Option.getD_some]
  rw [num,List.getElem?_eq_getElem v,Option.getD_some] at t
  have b := a.first_num;unfold num at *;erw [show q.1[2]+(p.1[j+2]?).getD 0-3=(p.1[j+2]?).getD 0-1 by omega]

def pullY (j : ℕ) (s p : List ℕ) := s.take 2 ++ (s.drop (j+2)).map (fun a => a+3-num p (j+2))

def stripPort (r : ℕ) (c : R4Validity.Col) : R4Validity.Col := if c = [(r,.empty)] then [] else c

def pullB (j r : ℕ) (x : Forest) := Tree.map (fun u => u-j) (.node ((x.cols.drop j).map (stripPort r)))

theorem pull_Y (a : Roof K j r p) (h : 0 < r) (d : Index K q) (l : q.2 < p.2) :
    pullY j (pack j r p q).1 p.1 = q.1 := by
  have w := prefix_len a
  have z := a.first_num
  have eq := (d.basic a h l).2.2
  have g : (fun a => a+3-num p.1 (j+2)) ∘ (fun a => a+num p.1 (j+2)-3) = id := by
    funext a;simp only [Function.comp_apply,id_eq];omega
  rw [pullY,pack,Affine.step,List.take_append_of_le_length (by omega : 2 ≤ (p.1.take (j+2)).length),
    List.take_take,min_eq_left (by omega),← eq,List.drop_append_of_le_length w.ge,
    List.drop_eq_nil_of_le w.le,List.nil_append,List.map_map,g,List.map_id,List.take_append_drop]

theorem strip_fill (l : r < j) (c : R4Validity.Col) :
    stripPort r (fill r (Tree.mapCol (BTBMS.shiftVal 0 j) c)) = Tree.mapCol (BTBMS.shiftVal 0 j) c := by
  cases c with
  | nil => simp [treeMapCol_eq_map,fill,stripPort]
  | cons x xs =>
    have h : BTBMS.shiftVal 0 j x.1 ≠ r := by simp only [BTBMS.shiftVal];split <;> omega
    simp [treeMapCol_eq_map,fill,stripPort,h]

theorem pull_B (a : Roof K j r p) (q : Data) : pullB j r (pack j r p q).2 = q.2 := by
  have u := a.len;rw [Nest.Floor.wide] at u
  have w : (p.2.cols.take j).length = j := by rw [List.length_take,u];omega
  have g : Tree.node (((shift 0 j q.2).cols.map (fill r)).map (stripPort r)) = shift 0 j q.2 := by
    cases q.2
    rw [shift,Tree.map,Tree.cols,treeMapCols_eq_map,List.map_map,List.map_map]
    apply congrArg Tree.node
    apply List.map_congr_left;exact fun c _ => strip_fill a.public.2.2 c
  have f : (fun a => a-j) ∘ BTBMS.shiftVal 0 j = id := by funext a;simp [BTBMS.shiftVal]
  rw [pullB,pack,placeB,Tree.cols,List.drop_append_of_le_length w.ge,List.drop_eq_nil_of_le w.le,List.nil_append,
    g,shift,treeMap_map,f,treeMap_id]

end R5Series.Figure.Gate
