import R5ZBTMaterialStripe
import R5ZBTAdmitImage

/-! 将实表结论移回相对字母，得到达到性或最大材料等于首材料。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

open R5ZBTAdmit
variable {r p i n j k : ℕ} {a : Column} {E F d : Forest} {c o : ColAddr} {m : Mark}
    {x y : Cut}

theorem paid_path (h : InL E) (vis : R5ZSupportBT.Covers E c i m.before)
    (n : c.num 0 = i+m.before.length) (t : E.colAt c = some m.current)
    {e : ℕ × Forest} (last : m.current.getLast? = some e)
    (w : Walk i m.before (amount (priceRow (i+m.before.length) m.current)) e.1) :
    Along E c (parents E c).length 0 := by
  rw [← n] at w
  obtain ⟨b,q⟩ := List.getLast?_eq_some_iff.mp last
  rw [q] at t w
  let k := b.length+1
  have hc := (Tree.mem_colAddrs_iff _ _).mpr (by rw [t];rfl)
  have len : (parents E c).length = k := by simp [parents,t,k]
  have st : cutStart E c k = e.1 := by simp [cutStart,k,parents,t]
  have val : query E c k = amount (priceRow (c.num 0) (b ++ [e])) := by
    rw [query,cutQuery,row,R5Z.Phys.raw,t,Option.getD_some,List.take_of_length_le (by simp [keys,priceRow,k])];rfl
  rw [← val,← st] at w
  rw [len];exact w.to_root h hc len.ge vis .refl

theorem mat_spot (s : Strong x.val.val) (m : c ∈ d.colAddrs) :
    mat (adjoin x.val.val d) (spot x.val.val c) = material (c.num 0+1) (after d c) := by
  rw [mat,pos_num (positive s),after_spot _ m,← material_shift _ _ (by omega)]

theorem strong_max (p : DoubleBlock d) (h : Admission x y d) (g : m ∈ visits n d) (b : m.pays = true) :
    (∃ a, m.current = bare a) ∨ m.value ≤ primary d := by
  obtain ⟨a,_,e,vis,t,u⟩ := locate (π:=[]) (E:=d) rfl g
  simp only [level,List.map_nil,List.sum_nil,Nat.zero_add] at e vis
  have mem := (Tree.mem_colAddrs_iff _ _).mpr (by rw [t];rfl)
  have eq : mat (adjoin x.val.val d) (spot x.val.val a) = m.value := by
    rw [mat_spot h.1 mem,e,u];rfl
  have w := positive h.1
  have start : mat (adjoin x.val.val d) (outer x.val.val.cols.length) = primary d := by
    obtain ⟨cs,q⟩ := p.start
    have z : outer 0 ∈ d.colAddrs := (Tree.mem_colAddrs_iff _ _).mpr (by
      simp [Tree.colAt,Tree.forestAt,q])
    rw [← first_spot,mat_spot h.1 z,outer_num,primary,after,follow,Tree.forestAt,Option.getD_some,List.drop_one]
  by_cases z : a.num 0 = 0
  · rw [zero_addr z,first_spot,start] at eq;exact .inr eq.ge
  have r := spot_resolve x.val.val (root_resolve (c:=a) (Nat.pos_of_ne_zero z))
  rw [first_spot,Nat.add_zero] at r
  let A := x.val.val
  let f := ren A
  obtain ⟨l,last,wk⟩ := any_true.mp b
  have movedLast : (m.map f).current.getLast? = some (f l.1, Tree.map f l.2) := by
    simp [Mark.map,treeMapCol_eq_map,List.getLast?_map,last]
  have mvis : R5ZSupportBT.Covers (adjoin A d) (spot A a) A.cols.length (m.map f).before := by
    intro i x y
    rw [Mark.map,List.getElem?_map] at y
    obtain ⟨v,k,rfl⟩ := Option.map_eq_some_iff.mp y
    exact visible_spot _ (by simpa using vis _ _ k)
  have col : (adjoin A d).colAt (spot A a) = some (m.map f).current := by rw [spot_col,t];rfl
  have num : (spot A a).num 0 = A.cols.length+(m.map f).before.length := by
    rw [spot,num_underCol,outer_num,e,Mark.map,List.length_map]
  have len : A.cols.length = 1+off A := by unfold off;change 0 < A.cols.length at w;omega
  have walk : Walk A.cols.length (m.map f).before
      (amount (priceRow (A.cols.length+(m.map f).before.length) (m.map f).current)) (f l.1) := by
    simp only [Mark.map,List.length_map,show A.cols.length + m.before.length = m.before.length + 1 + off A by omega]
    rw [len,amount_move (off A) (by omega : 1 ≤ m.before.length+1)]
    exact (of_returns wk).shifted _
  have path := paid_path (std_inL (original h)) mvis num col movedLast walk
  have st := installed_stripe h p
  rw [h.2.2] at st
  rcases st.paid (original h) ((spot_mem _ _ _).mpr mem) r _ rfl path with ⟨q,j⟩|k
  · left
    have v := Option.some.inj (col.symm.trans j)
    change Tree.mapCol f m.current = bare q at v
    generalize m.current = T at v ⊢
    cases T with
    | nil => contradiction
    | cons e t =>
      obtain ⟨u,F⟩ := e
      rw [treeMapCol_eq_map,List.map_cons] at v
      obtain ⟨a,b⟩ := List.cons.inj v
      have k : F = Tree.empty := by
        have y : Tree.map f F = Tree.empty := (Prod.mk.inj a).2
        cases F with
        | node cs => cases cs with
          | nil => rfl
          | cons => simp [Tree.map,Tree.empty,Tree.mapCols] at y
      have t0 : t = [] := List.map_eq_nil_iff.mp b
      subst t F;exact ⟨_,rfl⟩
  exact .inr ((eq.symm.le.trans k).trans_eq start)

theorem dichotomy (u : Supplied d) : Reached d ∨ best d = primary d := by
  obtain ⟨p,_,_,h⟩ := R5ZPaste.supplied_iff.mp u
  rcases best_cases d with z|⟨m,t,w,y⟩
  · right;apply le_antisymm _ (best_primary p)
    rw [z,rootBT,primary,material,rooted,board_le]
    exact List.cons_le_cons _ (le_of_not_gt (List.not_lt_nil _))
  rcases strong_max p h t w with ⟨a,r⟩|k
  · exact .inl (weak_reached u t w y r)
  exact .inr ((y.trans_le k).antisymm (best_primary p))
end R5ZBTMaterial
