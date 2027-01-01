import R5ZTipOrder

namespace R5ZTipOrder.Checks
open R5ZTipStruct
open R5ZTipCompress.YSide (frame)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem dual {X : Type} [LinearOrder X] [SizeOf X] (S : Side X) (u : Tip X) :
    (tips S u .dual ↔ u.k < doubleHost) ∧ (tips S .dual u ↔ doubleHost < u.k) := by
  cases u <;> simp [tip_eq,tie,Tip.k]

theorem prices {X : Type} [LinearOrder X] [SizeOf X] (S : Side X) (a b : X) (h : a < b) :
    let p := Packet.mk [] a
    let q := Packet.mk [] b
    let w := [p,q]
    index (packets S) w p = 0 ∧ index (packets S) w q = 1 := by
  classical
  dsimp only
  have d : [Packet.mk [] a,.mk [] b].Nodup := by simp [h.ne]
  simp [index,d.dedup,packet_eq,First,forestLT,h,h.not_gt]

theorem one_zone {X : Type} [LinearOrder X] [SizeOf X] (S : Side X) (d a b : X) (h : a < b)
    (k : Grade) (i j : X) (e : S.F.install d [S.num 0] = some i)
    (f : S.F.install d [S.num 1] = some j) (g : i < j) :
    tips S (.even k d [.mk [] a]) (.even k d [.mk [] b]) := by
  apply (tip_eq S _ _).mpr
  refine .inr ⟨rfl,?_⟩
  obtain ⟨u,v⟩ := prices S _ _ h
  simp only [tie,Even,List.singleton_append,List.map_cons,List.map_nil,Function.comp_apply,u,v]
  exact ⟨i,j,e,f,g⟩

theorem word :
    let d := frame.body [4,7,8]
    let k : Grade := ⟨0,by decide⟩
    tips Y.weak (.even k d [.mk [] [1]]) (.even k d [.mk [] [1,1]]) := by
  exact one_zone _ _ _ _ (by decide) _ [4,7,8] [4,7,8,8] rfl rfl (by decide)

open R5ZFan R5ZBTZone

theorem board :
    let d := R5ZTipCompress.BT.frame.body (.node [doubleRoot,bare 1])
    let k : Grade := ⟨0,by decide⟩
    tips ordinary (.even k d [.mk [] (.node [[]])]) (.even k d [.mk [] (.node [[],[]])]) := by
  exact one_zone _ _ _ _ (by decide +kernel) _ (.node [doubleRoot,bare 1])
    (.node [doubleRoot,bare 1,bare 1]) rfl rfl (by decide +kernel)

/-- 同名次按实付父号判，不能只看 k。 -/
theorem odd {X : Type} [LinearOrder X] [SizeOf X] (S : Side X) (p q : Packet X) :
    tips S (.odd 0 [(1,p)] []) (.odd 0 [(2,q)] []) :=
  (tip_eq S _ _).mpr (.inr ⟨rfl,.inl (.rel (.inl (show 1 < 2 by decide)))⟩)

theorem sparse : fresh [0,3,0] = 4 ∧ fresh [] = 0 := by decide +kernel

theorem sample :
    let a : Tip (List ℕ) := .odd 0 [] []
    let b : Tip (List ℕ) := .odd 0 [(0,.mk [] [1])] []
    let l := [b,a,b,.dual]
    R5ZTipCompress.LocalOrder (less Y.weak) l ∧ key Y.weak l a < key Y.weak l b := by
  intro a b l
  have i : (Valid Y.weak).tip a := ⟨1,⟨by simp [Charge,All],by simp [All]⟩⟩
  have j : (Valid Y.weak).tip b := by
    refine ⟨2,⟨?_,by simp [All]⟩⟩
    intro x m;obtain rfl := List.mem_singleton.mp m
    exact fun _ g => by cases g
  have d : All (Valid Y.weak).tip l := by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact j
    rcases List.mem_cons.mp m with rfl|m
    · exact i
    rcases List.mem_cons.mp m with rfl|m
    · exact j
    obtain rfl := List.mem_singleton.mp m;exact ⟨1,trivial⟩
  exact ⟨localOrder Y.weak_sound d,
    (key_same Y.weak_sound d (t:=a) (u:=b) (.tail _ (.head _)) (.head _)).1.mp
      ((tip_eq _ _ _).mpr (.inr ⟨rfl,.inl .nil⟩))⟩
end R5ZTipOrder.Checks
