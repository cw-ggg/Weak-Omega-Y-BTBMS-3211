import R5ZBTMaterialRead

/-! 从宿主完整后缀的严格比较推出片内弱比较和原生性。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {p q i j k r : ℕ} {z c o : ColAddr} {B E F : Forest}

theorem Frame.level (f : Frame E z p B) (l : InL E) (u : IsUpward B c k q) :
    InLevel (underCol z c) k (q+z.num 0) := by
  intro e
  subst k
  obtain ⟨m,_,t⟩ := isUpward_iff_parents_D7.mp (f.up l u)
  have a := (isUpward_iff_parents_D7.mp u).1
  have ne : R5Z.Phys.raw E (underCol z c) ≠ [] := by
    rw [f.raw l a];cases R5Z.Phys.raw B c with
    | nil => simp [paint_nil,bare]
    | cons => simp [paint_cons]
  obtain ⟨h,t',g⟩ := List.exists_cons_of_ne_nil ne
  have y : (parents E (underCol z c))[0]? = some h.1 := by rw [parents,← R5Z.Phys.raw,g];rfl
  exact first_level l.2.1 y (t _ y).le rfl

theorem Frame.ordered (f : Frame E z p B) (std : IsStd E) : Ordered B := by
  intro c o k q up _ path g
  have l := std_inL std
  obtain ⟨m,n,_⟩ := isUpward_iff_parents_D7.mp up
  have mo := mem_colAddrs_of_onStack m ((ColAddr.resolve_spec _ _ _ _).mp g).1
  obtain ⟨s,t⟩ := f.target (Nat.zero_le q |>.trans_lt (ColAddr.resolve_lt g)) n
  have w : Along E (underCol z c) k (q+z.num 0) := by
    apply of_along t;rw [s];exact f.up_path (to_along path rfl)
  have u := native_cut std (f.up l up) (f.level l up) w (resolve z g)
  rw [suffix,suffix,f.raw l m,dropped,t,f.source l mo n,ker_shift_node,List.map_cons,
    num,Nat.add_sub_add_right,shift_face f.1] at u
  rw [suffix,suffix,ker_shift_node,List.map_cons]
  apply reflect_le f.1 u (f.follow_eq l m)
  rw [shift_segment p _ _ (f.1.le.trans (Nat.le_add_left _ _)),f.follow_eq l mo,paintAll,paintAll,
    List.map_map,List.map_map]
  apply List.map_congr_left;exact fun _ _ => shift_paint f.1 _ _ _

theorem Frame.native {x : Cut} (f : Frame E z p B) (std : IsStd E) (h : B ≤ x.val.val) : Native B :=
  native_of_order (f.inL (std_inL std)) (f.ordered std) h
end R5ZBTMaterial
