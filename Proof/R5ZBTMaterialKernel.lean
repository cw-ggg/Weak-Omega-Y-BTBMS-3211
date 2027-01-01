import R5ZBTMaterialBudget

/-! 完整后缀的弱比较推出核成功，在已有原生上界下用共尾性下降。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {E : Forest} {c o : ColAddr} {k p : ℕ}

theorem cap_path (h : InL E) (up : IsUpward E c k p) (l : InL (litCap E c k p)) : Along E c k p := by
  obtain ⟨m,n,_⟩ := isUpward_iff_parents_D7.mp up
  apply actual_path_of_active_G3 m
    (fun _ he con => cut_barrier h.1 h.2.2.2.1 h.2.2.2.2 he m con n)
  apply (aAt_litCap_final_D7 up).mp
  intro i t
  have g := mem_colAddrs_of_parents t
  have len := (List.getElem?_eq_some_iff.mp t).1
  rw [parents,List.length_map] at len
  rw [cutQuery_capKeys _ _ _ len]
  apply capped_path_of_actual l.1 (fun _ z => z) g
    (fun _ he con => cut_barrier l.1 l.2.2.2.1 l.2.2.2.2 he g con (by rw [parents,List.length_map];omega))
  exact l.2.2.2.1 c g k i t

def Ordered (E : Forest) := ∀ {c o : ColAddr} {k p : ℕ}, IsUpward E c k p → InLevel c k p →
  Along E c k p → c.resolve 0 p = some o →
  suffix E c k ≤ shift p (c.num 0-p) (suffix E o (pos (row E o) (query E c k)))

theorem in_level (up : IsUpward E c k p) (l : InL (litCap E c k p)) : InLevel c k p := by
  rintro rfl π i j e
  let a : ColAddr := ⟨π,i⟩
  have t : a.container c = some ⟨a,j⟩ :=
    (ColAddr.container_spec _ _ _).mpr ⟨rfl,⟨[],by rw [List.append_nil];exact e.symm⟩⟩
  exact litCap_host_F7 up l.2.1 t

theorem kernel_ok (h : InL E) (order : Ordered E) : KS E := by
  intro c k p up l
  have path := cap_path h up l
  have hs := stopData_litCap up
  have u := litCap_ordinary h.2.1 up l.1 l.2.1
  obtain ⟨rd,hr⟩ := Option.isSome_iff_exists.mp (rootData_of_ordinary u)
  have kd := ker_kernelDefined l hs hr
  apply (covers_iff_success h.2.1 up l.1 l.2.1 (fun _ hr => ker_kernelDefined l hs hr)).mpr
  refine ⟨_,_,hs,hr,kd,?_⟩
  obtain ⟨ro,_,idx,_⟩ := rootData_spec hs hr
  have len := congrArg List.length (word_kernel l.1 hs hr kd (localSuffix E c))
  rw [List.length_append,List.length_map] at len
  have strict := (Nat.lt_add_of_pos_left (List.length_pos_of_ne_nil (kerPrefix_ne_nil _ _ _))).trans_eq len.symm
  change mu (localSuffix E c) < mu _ at strict
  have un : localSuffix E c = diamond ((R5Z.Phys.raw E c).take k) (suffix E c k) := by
    obtain ⟨F,col,hF,hc',he,_⟩ := localSuffix_spec_G6 (isUpward_iff_parents_D7.mp up).1
    simp only [he,R5Z.Phys.raw,suffix,follow,hc',hF,Option.getD_some,diamond,List.take_append_drop]
  rw [filling_identity l.1 hs hr,context_litCap_localSuffix up hs] at strict ⊢
  conv_lhs at strict => rw [un]
  conv_lhs => rw [un]
  let n := capPos E c 0 + mu (localSuffix E c)
  let T := shift p (c.num 0-p) (rootTail (safePrefix E n) rd rd.cursor)
  have nt : T.cols ≠ [] := by unfold T;rw [shift,ker_map_cols];simp [rootTail,Tree.cols]
  have cut : suffix E c k ≤ shift p (c.num 0-p) (rootTail E rd rd.cursor) := by
    rw [rootTail,idx,cap_cursor h up path hr kd]
    exact order up (in_level up l) path ro
  apply (diamond_lt_diamond_iff_G7 _ (X:=suffix E c k) (X':=T) (List.cons_ne_nil _ _) nt).mpr
  apply clip_lt (Q:=(R5Z.Phys.raw E c).take k) cut (List.cons_ne_nil _ _) nt _ strict
  rcases clip_root E rd idx n rd.cursor with t|⟨i,t⟩
  · left;unfold T;rw [t];rfl
  right;refine ⟨i,?_⟩;unfold T;rw [t,shift,shift,sp_map]

open R5PointAnchor (child) in
theorem native_of_order {x : Cut} (h : InL E) (ord : Ordered E) (l : E ≤ x.val.val) : Native E := by
  induction x using R5WEqualityWindow.orderF.wf.induction with
  | h x ih =>
    rcases l.eq_or_lt with e|lt
    · exact ⟨x,e⟩
    obtain ⟨n,F,g,b,t⟩ := cof_of_KS h (kernel_ok h ord) _ (std_inL x.val.property) lt
    rw [R5PointAnchor.expand] at g
    obtain rfl := Option.some.inj g
    exact ih (child x n) t b
end R5ZBTMaterial
