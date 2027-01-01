import R5ZStableProtectBTWrap
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

/-- 一裸回复的后续实父都在原根以前。直接给原根的一裸已经是同出口。 -/
theorem one_exit (ear : Earlier A.length b) (P : Stack) :
    Exit (A ++ [b] ++ P) (History.crown A.length b one P) 0 A.length := by
  have y : (A ++ [b] ++ P).length = A.length+1+P.length := by simp;omega
  have f : priceRow (A ++ [b] ++ P).length (History.crown A.length b one P) =
      (A.length,Tree.empty)::rest (priceRow A.length b) one := by
    rw [y,History.crown,head_relative (by omega) _ (earlyOne _)];rfl
  dsimp only [Exit,PhysBT.row]
  rw [f,PhysBT.read,read_prefix (List.prefix_append _ _)]
  exact ⟨_,rfl,by simp,.stop,old_tail ear _,rfl⟩

/-- 原地址处同头的整棵严格界，连同高段的弱界。 -/
theorem one_crown (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (lay : (Phys.body E o).cols = P ++ History.crown A.length b one P :: R) :
    PhysBT.body (A.length+1+P.length) R < shift A.length (1+P.length) (Phys.body E o) ∧
    forest (top (A.length+1+P.length) one R) ≤ shift A.length (1+P.length) (forest P) := by
  have ear := st.sound (std_inL std).1 get A.length (by simp)
  rw [read_prefix (List.prefix_refl _)] at ear
  have ord := native_order std o
  rw [← st.equation get] at ord
  have rows := (native_fit std st get).2
  have v : Place (A ++ [b]).length (Phys.body E o) P (History.crown A.length b one P)
      (PhysBT.body (A.length+1+P.length) R) := by
    rw [← unpack (Phys.body E o),lay,List.length_append,List.length_singleton];exact here _ _ _ _
  obtain ⟨_,t,g,r,l⟩ := actual_place st get (List.prefix_refl _) v
  have h := l.trans_lt (exits std t g r (one_exit ear P))
  rw [show (A ++ [b] ++ P).length-A.length=1+P.length by simp;omega] at h
  refine ⟨h,?_⟩
  let x := A.length
  let D := Phys.body E o
  let d := 1+P.length
  let y := x+1+P.length
  let W := top y one R
  have band : Band y one W := by
    intro B a T e
    obtain ⟨U,u⟩ := show W <+: R from (read_high _ _ _ _).1
    rw [e,List.append_assoc,List.cons_append] at u
    rw [← u,← List.singleton_append,← List.append_assoc,← List.append_assoc] at lay
    have q := (row_at rows lay).2
    rw [show A.length+1+(P ++ [History.crown A.length b one P] ++ B).length = y+1+B.length by simp [x,y];omega] at q
    exact History.high_iff.mpr ⟨q,scanned y one R _ _ _ e⟩
  have sub : forest W ≤ shift x d D := (forest_prefix (D:=forest W) (H:=PhysBT.body y R) (high_prefix _ _ _)).trans h.le
  by_contra! gt
  have act : UndoAt y one (shift x d D) (forest W) := by
    refine ⟨P.map (move x d),W,(History.crown x b one P::R).map (move x d),[],?_,by simp,?_,band _,?_⟩
    · rw [← List.map_append,← show D.cols = _ from lay,← Phys.shift_cols,unpack]
    · rw [← Phys.shift_cols];exact gt
    intro a T e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    have u := under_shift d (by omega : x ≤ x+1+P.length) (earlyOne _) (crown_below ear ord (earlyOne _) (by simp [one,Noninc]) P)
    rw [List.length_map,show y=x+d by unfold y d;omega,show x+d+1+P.length=x+1+P.length+d by omega]
    exact u
  exact act.grow.not_ge sub

theorem one_limit (n : Noninc (tokens (Phys.row E o))) (pay : (parents E o)[0]? = some x)
    (low : ¬Over (Phys.row E o) x one) :
    query E o 1 = one ∧ IsUpward E o 1 x := by
  have p := pay
  rw [← parent_row] at p
  have le : due (Phys.row E o) 0 ≤ one := le_of_not_gt fun gt => low ⟨0,by
    intro j k;rw [Nat.eq_zero_of_le_zero k];exact p,gt⟩
  have eq : query E o 1 = one := by
    apply le_antisymm le
    obtain ⟨⟨q,k⟩,T,h⟩ := List.exists_cons_of_ne_nil (show Phys.row E o ≠ [] from fun y => by rw [y] at p;contradiction)
    change one ≤ cutQuery (keys (Phys.row E o)) 1
    rw [h]
    change [Tree.empty] ≤ [k]
    have e : Early (o.num 0) (keys (Phys.row E o)) := earlyKeys _ _
    rw [h] at e
    obtain ⟨H,rfl⟩ := e k List.mem_cons_self
    by_cases z : H = Tree.empty
    · rw [z];exact le_rfl
    exact (List.cons_lt_cons_iff.mpr (.inl (relKey_empty_lt (a:=o.num 0) (Forest.empty_lt z)))).le
  refine ⟨eq,isUpward_iff_parents_D7.mpr ⟨mem_colAddrs_of_parents pay,(List.getElem?_eq_some_iff.mp pay).1,?_⟩⟩
  intro q g
  rw [← parent_row] at g
  refine lt_of_le_of_ne (ordered n p g (by decide)) ?_
  rintro rfl
  have k := g
  rw [PhysBT.parent] at k
  obtain ⟨a,v,_⟩ := Option.map_eq_some_iff.mp k
  have l := (List.getElem?_eq_some_iff.mp v).1
  refine low ⟨1,?_,?_⟩
  · intro j m;rcases Nat.le_one_iff_eq_zero_or_eq_one.mp m with rfl|rfl <;> assumption
  rw [← eq];exact cutQuery_lt_succ _ (by rw [keys_length];exact l)
end R5ZStableProtectBT
