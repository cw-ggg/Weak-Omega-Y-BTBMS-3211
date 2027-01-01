import R5ZFrontPrepareSlots
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontPrepare
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry
open R5ZStableCrownBT R5ZStableManyBT R5ZStableProtectBT
open R5ZFrontProtect (AtVisits Remaining)
open R5ZFrontBTReturn (Prepared Layout FlatFee TreeB)
open R5ZStableBT (decodeHead)
variable {A B P R S T U V : Stack} {b c : Column} {x z n : ℕ} {D E F G H J K W : Forest}
  {L : List Patch} {v : Bool} {ts : List TreeB}

/-- 逆低遍只追踪同层实际后继，栈始终使用入场列。 -/
inductive Walk (A R : Stack) : Stack → Stack → Prop where
  | start : Walk A R A R
  | next {B U T : Stack} {c : Column} : Walk A R B (c::U) →
      ReadLow B c U T → Walk A R (B ++ [c]) T

def Gates (J : Forest) := ∀ B c U, Walk [] J.cols B (c::U) → ∀ v, Flag B c v →
  ∀ T, Unwrap B.length c v U T → Gate B.length c U T

theorem lifted (a : ∀ e ∈ b, BareRows e.2.cols) (A : Stack) :
    LiftSlots A b b ∧ ∀ c, LiftSlots A b c → c = b := by
  have h : LiftSlots A b b := by
    refine ⟨rfl,?_⟩
    intro i p H K u v
    obtain rfl := (Prod.mk.inj (Option.some.inj (u.symm.trans v))).2
    exact (bare_can (a _ (List.mem_of_getElem? u)) 0 _).2
  refine ⟨h,fun c s => ?_⟩
  apply slot_eq s.1 h.1
  intro i p H K V u v w
  exact low_post_unique (s.2 _ _ _ _ u v) (h.2 _ _ _ _ u w)

theorem unlifted (a : ∀ e ∈ c, BareRows e.2.cols) (e : c.map Prod.fst = b.map Prod.fst)
    (slots : ∀ (i p : ℕ) (H K : Forest), c[i]? = some (p,K) → b[i]? = some (p,H) →
      LowPre (A ++ [c]) K.cols H.cols) : b = c := by
  refine slot_eq e rfl ?_
  intro i p H K V u v w
  obtain rfl := (Prod.mk.inj (Option.some.inj (u.symm.trans w))).2
  obtain ⟨can,post⟩ := bare_can (a _ (List.mem_of_getElem? u)) 0 (A ++ [c])
  exact low_pre_unique (slots _ _ _ _ u v) (staged can post (.refl _) rfl (Nat.zero_le _))

theorem low (a : Shallow R) (h : LowPre A R T) (tr : Walk [] J.cols A R) (g : Gates J) :
    CanLow 0 A T ∧ LowPost A T R := by
  induction h with
  | nil => exact ⟨.nil,.nil⟩
  | @cons A R T U b c act e slots _ _ ih =>
    have bare := a c List.mem_cons_self
    have tail : Shallow U := fun _ m => a _ (List.mem_cons_of_mem _ m)
    have rows : Shallow T := by
      rcases act with ⟨_,rfl⟩|⟨_,_,r⟩
      · exact tail
      exact shallow_unwrap r tail
    obtain ⟨can,post⟩ := ih rows (.next tr act)
    obtain ⟨s,eq⟩ := lifted bare (A ++ [c])
    have bc := unlifted bare e slots
    subst b
    refine ⟨.cons (fun e m => (bare_can (bare e m) _ _).1) ?_ ?_,.cons rfl s.2 post ?_⟩
    · intro b k;rw [eq b k];exact can
    · intro b k;rw [eq b k]
      refine ⟨fun _ _ _ _ _ => Nat.zero_le _,?_⟩
      intro V y v f
      obtain rfl := low_post_unique y post
      rcases act with ⟨off,_⟩|⟨u,l,r⟩
      · exact (off ⟨v,f⟩).elim
      have test := g _ _ _ tr _ l _ r
      exact ⟨test.fit,test.order.borders,(restore r test).2⟩
    rcases act with ⟨off,rfl⟩|⟨u,l,r⟩
    · exact .inl ⟨off,rfl⟩
    exact .inr ⟨u,l,(restore r (g _ _ _ tr _ l _ r)).1⟩

theorem lowRoot (a : Shallow J.cols) (h : LowPre [] J.cols ([]::R)) (g : Gates J) :
    CanLow 0 [[]] R ∧ LowPost [] ([]::R) J.cols := by
  obtain ⟨can,post⟩ := low a h .start g
  cases can with
  | cons _ next _ => exact ⟨next [] ⟨rfl,by simp⟩,post⟩

theorem lowWrite (w : R5ZSelfPacketBT.writeBT n ts = some J) (h : LowPre [] J.cols ([]::R)) (g : Gates J) :
    CanLow 0 [[]] R ∧ LowPost [] ([]::R) J.cols := lowRoot (shallow w) h g
end R5ZFrontPrepare
