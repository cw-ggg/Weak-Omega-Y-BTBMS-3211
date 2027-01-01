import R5ZStableProtectBTActual
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

theorem descend_fixed (k : ∀ s ∈ M, Idle A b s D) : Descend A b D M D := by
  induction M with
  | nil => rfl
  | cons s M ih => exact ⟨D,ih (fun _ m => k _ (List.mem_cons_of_mem _ m)),.inl ⟨k _ List.mem_cons_self,rfl⟩⟩

def Unchanged (E : Forest) : Prop :=
  ∀ o A b, StackAt E o A → E.colAt o = some b → Public (A ++ [b]) A.length →
    ∀ s ∈ menu A.length (Phys.body E o), Uncut A b (Phys.body E o) s

theorem same_gate (std : IsStd E) (ends : Ends E) (free : Unchanged E)
    (st : StackAt E o A) (get : E.colAt o = some b) (pub : Public (A ++ [b]) A.length) :
    let D := Phys.body E o
    execute A b D = some [] ∧ Descend A b D (menu A.length D) D := by
  constructor
  · apply execute_native std st get
    rw [← unpack (Phys.body E o)]
    apply sealSites
    intro P c T e
    obtain ⟨r,v,m,j⟩ := atSite st get e
    refine ⟨slotsAt ends v m,fun a u y => ?_⟩
    have next := (ends _ _ _ v m u).2
    rw [j] at next;exact trimNext next a u y
  apply descend_fixed
  intro s m
  exact fixed_idle (menu_ok m) (fun g _ => (face_native std ends st get (menu_ok m) (free _ _ _ st get pub _ m) g).1)

/-- 在静态原件的同层逐位，附件分支只需检查公用菜单为空。 -/
def Attachments (E : Forest) := ∀ o A b, StackAt E o A → E.colAt o = some b →
  ∀ e ∈ b, NoKeys (A ++ [b]) e.2.cols

theorem flat_layer (std : IsStd E) (ends : Ends E) (free : Unchanged E) (slot : Attachments E)
    (legal : Legal A.length (forest R))
    (row : ∀ P c T, R = P ++ c::T → ∃ r, StackAt E r (A ++ P) ∧ E.colAt r = some c ∧
      Phys.body E r = PhysBT.body (A ++ P).length T) :
    Pre ReadGuard A R R ∧ Post PutGuard A R R := by
  induction R generalizing A with
  | nil => exact ⟨.nil,.nil⟩
  | cons b R ih =>
    obtain ⟨r,v,g,e⟩ := row [] b R rfl
    rw [List.append_nil] at v e
    have inside := slot _ _ _ v g
    have tail := advance legal
    have remain := ih (A:=A ++ [b]) (by simpa using tail) (by
      intro P c T eq;rw [List.append_assoc];exact row (b::P) c T (by rw [eq];rfl))
    have pair : ReadGuard A b R R ∧ PutGuard A b R R := by
      by_cases pub : Public (A ++ [b]) A.length
      · obtain ⟨_,F,⟨y,_⟩,_⟩ := split_body tail
        have h := same_gate std ends free v g pub
        rw [e] at h
        exact ⟨.inr ⟨pub,_,F,⟨[],h.1,rfl⟩,y,y⟩,.inr ⟨pub,_,F,h.2,y,y⟩⟩
      exact ⟨.inl ⟨pub,rfl⟩,.inl ⟨pub,rfl⟩⟩
    exact ⟨.cons pair.1 (fun _ m => (inside _ m).pass.1) remain.1,
      .cons (fun _ m => (inside _ m).pass.2) remain.2 pair.2⟩
end R5ZStableProtectBT
