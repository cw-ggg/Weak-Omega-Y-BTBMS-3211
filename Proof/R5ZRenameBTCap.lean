import R5ZRenameBTZero

/-! 将 R5ZBTMaterialKernel 的长度论证局限在一个正父切口。 -/
set_option maxHeartbeats 1900000
namespace R5ZRenameBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTAdmit
open R5ZBTMaterial (clip_lt clip_root)
open R5WReselectReview (Cut)
variable {A d E : Forest} {a o c : ColAddr} {k p i : ℕ} {x y : Cut}

theorem at_cut (h : InL E) (up : IsUpward E c k p) (l : InL (litCap E c k p))
    (path : Along E c k p) (res : c.resolve 0 p = some o)
    (order : suffix E c k ≤ shift p (c.num 0-p) (suffix E o (pos (row E o) (query E c k)))) :
    Success (litCap E c k p) (localSuffix E c) := by
  have hs := stopData_litCap up
  have u := litCap_ordinary h.2.1 up l.1 l.2.1
  obtain ⟨rd,hr⟩ := Option.isSome_iff_exists.mp (rootData_of_ordinary u)
  have kd := ker_kernelDefined l hs hr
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
    obtain rfl := Option.some.inj (ro.symm.trans res)
    exact order
  apply (diamond_lt_diamond_iff_G7 _ (X:=suffix E c k) (X':=T) (List.cons_ne_nil _ _) nt).mpr
  apply clip_lt (Q:=(R5Z.Phys.raw E c).take k) cut (List.cons_ne_nil _ _) nt _ strict
  rcases clip_root E rd idx n rd.cursor with t|⟨i,t⟩
  · left;unfold T;rw [t];rfl
  right;refine ⟨i,?_⟩;unfold T;rw [t,shift,shift,sp_map]

theorem local_success (s : Strong x.val.val) (t : DoubleBlock d) (ok : InL (adjoin x.val.val d))
    (test : Interior d) (r : best d < adjoin x.val.val d)
    (u : IsUpward (adjoin x.val.val d) (spot x.val.val a) k p)
    (v : InL (litCap (adjoin x.val.val d) (spot x.val.val a) k p))
    (z : a.num 0 = 0 → k ≠ 0) :
    Success (litCap (adjoin x.val.val d) (spot x.val.val a) k p) (tail x.val.val d a) := by
  have path := cap_path ok u v
  have h := positive s
  obtain ⟨q,rfl,ch⟩ := lower_along h ok.1 z path
  cases q with
  | zero =>
    have b := legal_bound s t ok u path r
    exact root_predict ok u v b.1 b.2
  | succ i =>
    have lt := lt_num_of_litCap_D7 u v.1
    rw [spot_eq h,(ren_ord _).lt_iff_lt] at lt
    obtain ⟨o,e⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 a i).mpr ⟨by omega,by omega⟩)
    have m := (spot_mem _ _ _).mp (isUpward_iff_parents_D7.mp u).1
    have l := test (up_transfer rootBT u) (level_transfer h (by decide) u v.2.1) ch e
    exact at_cut ok u v path (by rw [ren_pos h];exact spot_resolve _ e) ((test_at h m e).mp l).le
end R5ZRenameBT
