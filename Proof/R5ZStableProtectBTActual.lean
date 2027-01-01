import R5ZStableProtectBTThree
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

/-- 只在实开且非空的高段上查裁剪未损，没有同冠上界或闭合动作假设。 -/
def Uncut (A : Stack) (b : Column) (D : Forest) (s : List Key) : Prop :=
  Allowed A.length b D s → top A.length s D.cols ≠ [] →
    ∀ g : Protect.Port, g.x = A.length → g.s = s →
      forest (top A.length s D.cols) ≤ Protect.beta g (forest (top A.length s D.cols))

theorem face_native (std : IsStd E) (ends : Ends E) (st : StackAt E o A) (get : E.colAt o = some b)
    (k : KeyOK A.length s) (free : Uncut A b (Phys.body E o) s) :
    GuardedAt (A ++ [b]) A.length b (Phys.body E o) s := by
  intro gate
  constructor
  · intro g x y
    by_cases z : top A.length s (Phys.body E o).cols = []
    · rw [z];exact HistGrowth.empty_fixed _ _
    have eq := le_antisymm (Protect.beta_le g _) (free gate z _ x y)
    rw [Protect.Protected,eq]
    apply sealed_close _ (Protect.shorter_formed (native_fit std st get).1 (read_high _ _ _ _).1.subset)
    apply high_closed _ (by simp)
    apply sealSites
    intro P c T e
    obtain ⟨r,v,m,j⟩ := atSite st get e
    refine ⟨slotsAt ends v m,fun a u y => ?_⟩
    have next := (ends _ _ _ v m u).2
    rw [j] at next;exact trimNext next a u y
  intro T e j _ _
  have lay := (divide A.length s (Phys.body E o).cols).symm
  rw [e] at lay
  exact (Protect.beta_le _ _).trans (native_crown std st get k lay).2

def RawSurface (E : Forest) (o : ColAddr) (s : List Key) : Prop :=
  ∀ r S l, StackAt E r S → E.colAt r = some l → (r = o ∨ r.resolve 0 (o.num 0) = some o) →
    Public (S ++ [l]) S.length → KeyOK S.length s →
    FirstPure S.length l (Phys.body E r) s ∧ Uncut S l (Phys.body E r) s

theorem raw_entry (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (top : TopTwo (decodeHead d)) (ends : Ends (decodeHead d))
    (st : StackAt (decodeHead d) o A) (get : (decodeHead d).colAt o = some b)
    (pub : Public (A ++ [b]) A.length)
    (test : ∀ s ∈ menu A.length (Phys.body (decodeHead d) o), RawSurface (decodeHead d) o s) :
    let D := Phys.body (decodeHead d) o
    ∃! L, execute A b D = some L ∧ Finished A b D L ∧ Versions A b D L ∧
      RowsOK (A ++ [b]) (finalBody A.length D L) ∧
      (Checks A b D L → ∀ F, Descend A b (finalBody A.length D L) (menu A.length (finalBody A.length D L)) F ↔ F = D) := by
  have std := decode_std u h f
  obtain ⟨path,sib,last,fourth⟩ := native_frame std
  have surface : ∀ s ∈ menu A.length (Phys.body (decodeHead d) o), Surface (decodeHead d) o s := by
    intro s m r S l v t y g k
    obtain ⟨a,z⟩ := test _ m _ _ _ v t y g k
    exact ⟨a,face_native std ends v t k z⟩
  obtain ⟨init,L,run,fin⟩ := entrance path sib last top ends st get pub surface
  have store := store_at path sib last st get
  have old := fourth_at fourth st get
  have ph := HistLocal.physical init.1 init.2.1 init.2.2.1 store run
  refine ⟨L,⟨run,fin,versions init.1.host ph run old,start_rows init store old (reach_end .start run),
    local_rebuild init.1.host ph run ?_⟩,fun _ y => Option.some.inj (y.1.symm.trans run)⟩
  exact fun _ m => (surface _ m _ _ _ st get (.inl rfl) pub (menu_ok m)).2
end R5ZStableProtectBT
