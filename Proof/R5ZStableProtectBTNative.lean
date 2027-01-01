import R5ZStableProtectBTOne
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

/-- 左侧收到的第一低孩子只付一裸。换父后查原生余串。 -/
theorem low_first (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (lay : (Phys.body E o).cols = P ++ c::R) (pay : paysFirst c A.length)
    (off : ¬TestHigh A.length one (A.length+1+P.length) c) :
    PhysBT.single c ≤ PhysBT.single (History.crown A.length b one P) := by
  obtain ⟨T,m⟩ := show (Phys.body E o).cols <+: follow E o from List.takeWhile_prefix _
  rw [lay,List.append_assoc,List.cons_append] at m
  obtain ⟨y,t,g,r,_⟩ := follow_place st get m.symm
  have l : y.num 0 = A.length+1+P.length := by rw [← t.len,List.length_append,List.length_append,List.length_singleton]
  have eq := same_native g l
  have pp := (first_parent (A.length+1+P.length)).mpr pay
  rw [← eq,parent_row] at pp
  have lo := (fail_low (by rw [← eq];exact native_order std y) off).2.2
  rw [← eq] at lo
  obtain ⟨h,u⟩ := one_limit (native_order std y) pp lo
  have f := (native_exit std (query_pos pp) u (by simp [cutStart,pp];exact .refl) r).weak
  rw [h,← st.equation get] at f
  rw [← parent_row] at pp
  rw [price_le (A.length+1+P.length),← eq,History.crown,head_relative (by omega) _ (earlyOne _),reply]
  obtain ⟨⟨q,k⟩,T,v⟩ := List.exists_cons_of_ne_nil (show Phys.row E y ≠ [] from fun z => by rw [z] at pp;contradiction)
  rw [query,v] at h
  rw [v] at pp f ⊢
  obtain rfl := Option.some.inj (show some q = some A.length from pp)
  obtain rfl := (List.cons.inj (show [k] = [Tree.empty] from h)).1
  exact List.cons_le_cons _ f

theorem native_low (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (flag : Flag A b force) : LowBound A.length b (Phys.body E o).cols := by
  intro W lay c T head pay
  let P := top A.length one (Phys.body E o).cols
  have ear := st.sound (std_inL std).1 get A.length (by simp)
  rw [read_prefix (List.prefix_refl _)] at ear
  rw [PhysBT.shift_cols,head,List.map_cons] at lay
  have f := (first_moved (A.length+1) P.length).mpr pay
  rw [shiftVal,if_neg (Nat.not_succ_le_self _)] at f
  have off := (read_high A.length (A.length+1) one (Phys.body E o).cols).2.2 _ _ lay
  have low := low_first std st get lay f off
  rw [low_as_head _ flag.pos]
  change _ ≤ PhysBT.single (headColumn A.length (A.length+1) b one) ∧ _
  constructor
  · rw [← crown_shift ear (earlyOne _)] at low
    apply le_of_not_gt
    intro y
    have t := (shift_lt_shift (A.length+1) P.length).mpr y
    rw [PhysBT.single,PhysBT.single,Phys.shift_cols,Phys.shift_cols,List.map_singleton,List.map_singleton] at t
    exact low.not_gt t
  intro he
  change c = headColumn A.length (A.length+1) b one at he
  subst c
  rw [crown_shift ear (earlyOne _)] at lay
  have u := (one_crown std st get lay).2
  have y := high_part (scanShift (earlyOne (A.length+1)) le_rfl (scanned (A.length+1) one T) P.length)
    ((show top (A.length+1) one T <+: T from (read_high _ _ _ _).1).map (move (A.length+1) P.length))
  have k := gap_comp P.length (Nat.le_succ A.length) le_rfl (forest P)
  rw [show A.length.succ-A.length=1 by omega,show A.length.succ+P.length-A.length=1+P.length by omega] at k
  change _ ≤ shift _ (1+P.length) (forest P) at u
  rw [← k] at u
  apply le_of_not_gt
  intro gt
  have r := (shift_lt_shift (A.length+1) P.length).mpr gt
  rw [Phys.shift_cols (A.length+1) P.length] at r
  exact r.not_ge ((forest_prefix (D:=forest _) (H:=forest _) y).trans u)

/-- 原件任一公用真口，含可选口。 -/
theorem at_head (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (st : StackAt (decodeHead d) o A) (get : (decodeHead d).colAt o = some b)
    (flag : Flag A b force) :
    let R := (Phys.body (decodeHead d) o).cols
    LowBound A.length b R ∧ ∃! T, Wrap A.length b force R T ∧
      ∀ U, Unwrap A.length b force T U ↔ U = R := by
  have std := decode_std u h f
  have fit := native_fit std st get
  have bg := native_borders std st get
  have bound := native_low std st get flag
  rw [← unpack (Phys.body (decodeHead d) o)] at fit bg
  obtain ⟨T,w,j⟩ := wrap_total fit bg b force
  have inv := wrap_back fit bound w
  exact ⟨bound,T,⟨w,fun _ => ⟨fun k => unwrap_unique k inv,by rintro rfl;exact inv⟩⟩,fun _ v => j _ v.1⟩
end R5ZStableProtectBT
