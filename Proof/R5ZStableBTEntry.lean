import R5ZStableBTDecode

/-! 稳定分支中，实际有限下标可以有空档。decodeHead 输入保留原名，不用压名替代。 -/
set_option maxHeartbeats 1900000
namespace R5ZStableBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaiseDescBT R5ZRaisedBT
open R5Z.Cantor (B)
open R5Z.Cantor.Codec (forests forest_ready forests_ok)
open R5ZRenameBT (FiniteLeaves)
open R5WReselectReview (Cut)
variable {d y : Forest}

theorem old_small (u : Supplied d) (f : FiniteLeaves d) :
    ∀ v ∈ values d, B.score v < R5Z.Cantor.Small.limit := by
  apply (forest_ready.safe_directory (native u)).mpr
  rw [support_eq]
  intro y m;obtain ⟨i,rfl⟩ := f y m;exact ⟨i,rfl,forests_ok.index i⟩

theorem width (u : Supplied d) (f : FiniteLeaves d) :
    ∃ m, forests.width (supportLeaves d) = some m ∧
      ∀ k, m ≤ k ↔ ∀ e ∈ atoms d, ∀ i, e = R5ZFan.finite i → i < k := by
  obtain ⟨m,g,t⟩ := forest_ready.safe_width (native u) (old_small u f)
  rw [support_eq] at t;exact ⟨m,g,t⟩

theorem below_finite (u : Supplied d) (f : FiniteLeaves d) (m : y ∈ values d) :
    ∃ x : Cut, y = x.val.val ∧ ∃ i, y < R5ZFan.finite i := by
  have a := old_small u f y m
  obtain ⟨x,rfl⟩ := native u _ m
  rw [B.read] at a
  obtain ⟨n,l⟩ := Ordinal.lt_iSup_iff.mp a
  obtain ⟨z,g,k⟩ := R5Z.Cantor.Small.nativeB n
  refine ⟨x,rfl,n,?_⟩
  rw [← g];apply (R5TriProbe.compare x z).mp;rw [k]
  exact l.trans (OneY.PairPTO.epsilonAbove_lt _)

theorem decode_native_of_lt (u : RealHead d) (h : Stable d)
    (p : ∀ y ∈ values d, y < decodeHead d) : Native (decodeHead d) := by
  have a := (original_run u.1 h.2.2.2).2.1
  have v : R5ZRaiseNativeBT.Prices (Original d) (decodeHead d) := by
    rintro _ y ⟨_,m⟩
    obtain ⟨x,k⟩ := native u.1 _ m
    exact ⟨x,k.symm,p _ m⟩
  have z := R5ZRaiseNativeBT.installed_interior u.1 rfl a (original_order u.1 h.2.2.2) v
    (decode_shape u h).1.1
  obtain ⟨x,g⟩ := R5ZBTFirst.best_native u.1
  exact R5ZBTMaterial.native_of_order (x:=x) z.1 z.2
    ((decode_primary u.1 h).trans_le ((best_primary u.1.1).trans_eq g))

theorem decode_native (u : RealHead d) (h : Stable d) (f : FiniteLeaves d) : Native (decodeHead d) := by
  apply decode_native_of_lt u h
  intro y m
  obtain ⟨_,_,i,t⟩ := below_finite u.1 f m
  exact t.trans ((decode_shape u h).2.2 i)

theorem entry (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d) :
    ∃ x : Cut, decodeHead d = x.val.val ∧ leaf x.val.val ∧ doubleRoot ∉ x.val.val.cols ∧
    scanLetters x.val.val = [d] ∧ joinLetters [d] = x.val.val ∧ support d = x.val.val ∧
    encodeHead x.val.val = d ∧ (extractZones false x.val.val).2 = (values d).map plain := by
  have k := stable_iff.mp h
  obtain ⟨x,j⟩ := decode_native u k f
  obtain ⟨a,n,_⟩ := decode_shape u k
  have l := decode_lift u.1 k
  have b := (original_run u.1 k.2.2.2).2.2
  rw [j] at a n l b
  have w := high_letters a.1 n
  have t : scanLetters x.val.val = [d] := by
    rw [scan_letters ((strong_raw _).mp a.1).1,w,l]
    split
    · rfl
    exact (letters_nonempty a (w.trans (if_neg (by assumption)))).elim
  refine ⟨x,j,a,n,t,by rw [← t,join_scan a.1],?_,b⟩
  rw [← l,cap_support a.1 n]

end R5ZStableBT
