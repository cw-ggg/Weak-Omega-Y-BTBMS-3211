import R5ZStableProtectBTNative
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

/-- 从原件取 §6.1 的原生实路、同父、末发送者、普通高额。 -/
structure Frame (E : Forest) : Prop where
  path : Roads E
  sib : SameFather E
  last : LastB E
  fourth : ActualFourth E

theorem native_frame (std : IsStd E) : Frame E := by
  have h := std_inL std
  refine ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,fun _ _ _ m r n => native_sibling std m r n,?_,native_fourth std⟩
  intro c k p r q ne path res pay g
  have l := edge_lt h.1 ((read_edge E c (query E c k) p q).mpr ⟨r,res,g⟩)
  have up : IsUpward E c k p := isUpward_iff_parents_D7.mpr
    ⟨mem_colAddrs_of_parents pay,(List.getElem?_eq_some_iff.mp pay).1.le,
      fun _ u => (Option.some.inj (u.symm.trans pay)).trans_lt l⟩
  have f : FPath E c (query E c k) (cutStart E c k) p := by
    clear up l res
    induction path with
    | refl => exact .refl
    | tail _ e ih => exact ih.trans (g_refines h ne e)
  exact (native_exit std ne up f res).weak

/-- 只在当前根和本根实际底体内的公用根查最高纯口和 (6.1)。 -/
def SurfaceRows (A : Stack) (b : Column) (D : Forest) : Prop :=
  ∀ s ∈ menu A.length D, ∀ B T S c, D.cols = B ++ T → A ++ [b] ++ B = S ++ [c] →
    Public (S ++ [c]) S.length →
    FirstPure S.length c (PhysBT.body S.length T) s ∧
    GuardedAt (S ++ [c]) S.length c (PhysBT.body S.length T) s

theorem exact_rows (host : Host A b) (fit : Fit (A.length+1) D) (h : SurfaceRows A b D) :
    MenuTest A b D := by
  intro s m B x P c R len e pub link sc bill _ _ _ _ _ _
  have k := menu_ok m
  obtain ⟨S,l,y,ear,ord⟩ : ∃ S l, A ++ [b] ++ B = S ++ [l] ∧ Earlier S.length l ∧
      Noninc (tokens (priceRow S.length l)) := by
    rcases List.eq_nil_or_concat B with rfl|⟨P',v,rfl⟩
    · exact ⟨A,b,by simp,host.ear,host.sorted⟩
    rw [List.concat_eq_append,List.append_assoc,List.singleton_append] at e
    have u := row_at fit.2 e
    rw [← show (A ++ [b] ++ P').length=A.length+1+P'.length by simp;omega] at u
    exact ⟨_,v,by simp only [List.concat_eq_append,List.append_assoc],u⟩
  have pos : A.length+1+B.length=x+1 := by simpa only [List.length_append,List.length_singleton] using len
  rw [y,List.length_append,List.length_singleton] at len
  obtain rfl : x=S.length := by omega
  rw [y] at pub link ⊢
  have v : KeyOK S.length s := ⟨k.1,k.2.1,moreEarly k.2.2 (by omega)⟩
  obtain ⟨pure,guard⟩ := h _ m _ _ _ _ e y pub
  rw [← unpack D,e] at fit
  have f := (fit_append.mp fit).2
  rw [pos] at f
  have lay : (PhysBT.body S.length (P ++ c::R)).cols = P ++ c::(PhysBT.body S.length R).cols := by
    rw [PhysBT.body,Tree.cols,List.takeWhile_append_of_pos (high_below sc),
      List.takeWhile_cons,if_pos (payBelow (bill.pays k.2.1))];rfl
  exact fromFace lay link ear ord v sc (List.prefix_refl _) f pure guard
end R5ZStableProtectBT
