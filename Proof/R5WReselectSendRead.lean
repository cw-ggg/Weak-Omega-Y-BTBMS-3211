import R5WReselectSendFrame
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R5WReselectSend
open R5WReselect R5WReselect.Paid
open R5WLate
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WArrivals R5WChart R5KProgram R5WCode R5WHistory
open R5WFreeze (slots)
open R5WSelection (Covers refill Agree)
open R5WCrossStep (sheet)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {D : R5WCode.Decoder n} {Q : Extra n} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) (d : X.PriceData)

local notation "S₀" => setup X d
local notation "Z₀" => d.archive.groups.source d.price
local notation "scan₀" => d.archive.groups.scan (grid M) d.price
local notation "g₀" => Classical.choose (execute M S₀)

local notation "H₀" => M.toHeadData
open R5WInternal R5WKeys R5WFreeze R5WBranches R5WModelReview
open Classical
local notation "ma" => R5WCrossStep.same R X.names X.ad X.k X.costOpen X.h X.F X.adm d.archive.groups d.price
local notation "ph" => R5WCrossStep.first R X.names X.ad X.k X.costOpen X.h X.F X.adm d.archive.groups d.price
local notation "run₀" => And.left (Classical.choose_spec (execute M S₀))
local notation "pick₀" => Setup.picked S₀ (view V g₀) (Setup.first S₀)
local notation "T₀" => Setup.actual S₀ (view V g₀)
open R5WCrossStep (Below depth)
open R5WChanges (present Copy lookup used)
variable {x y f h : Old V} {z w s t v i j k r : Num V} {e u : Event Z₀}
open R5WRender (entire originAt)

variable {X} (a : Frame X (i := i) z s v)
include a

theorem Frame.cap : ∀ j < len R (head R z), stored R z j ≤ phys R z := by
  have b := (((X.src.inspect i).layer a.listed).2 _ a.bound (base_le R _ _)).1
  rw [a.lines _ (.inl rfl)] at b
  intro j l
  obtain ⟨_,lt,p,_⟩ := b.2.2 j l
  rw [stored,p.2];exact (R5WBlocks.next R).mpr lt

theorem Frame.residual (pick : pick₀ x) (load : Load R H₀ x z f) (lower : R5WFreeze.start R z ≤ k) :
    R5WRender.Valid R H₀ x (entire R s (phys R z) k) ∧
      ∀ j, R5WRender.Layout R z k j (entire R s (phys R z) k) := by
  obtain ⟨_,_,_,_,seen,_⟩ := R5WTapes.checked X.names X.history X.old X.fall X.src.marked
  have q := seen i s z a.listed a.attached a.valid.2.1 k
  have keep : R.zero < k ∨ R.right (get R (head R z) R.zero) ≠ R.zero := by
    by_cases h : R.right (get R (head R z) R.zero) = R.zero
    · rw [R5WFreeze.start,if_pos h] at lower
      exact .inl ((R5WBlocks.next R).mp lower)
    exact .inr h
  refine ⟨?_,fun j => (q j).1⟩
  intro j l h
  obtain ⟨p,_,eq,r⟩ := (q R.zero).2 keep j l h
  rw [R5WRender.BoundAt,originAt,address_eq R load,eq]
  rcases lt_or_ge p (phys R z) with u|u
  · have b := (((X.src.inspect i).layer a.listed).2 _ a.bound (base_le R _ _)).1
    obtain ⟨c,w⟩ := R5WCrossStep.prior ma ph run₀ X.src X.pool (present run₀ pick) load a.lines
      ((X.src.simple i).simple a.listed a.bound) b.2.1 u le_rfl (r u)
    exact .inr ⟨c,p,rfl,w⟩
  exact .inl ((R5WBlocks.lt_next R).mpr u)

theorem Frame.support (pick : pick₀ x) (load : Load R H₀ x z f) : R5WLinkPrices.Support R H₀ x := by
  obtain ⟨_,_,laws,sound,_⟩ := R5WTapes.checked X.names X.history X.old X.fall X.src.marked
  obtain ⟨valid,lay⟩ := a.residual d pick load le_rfl
  exact R5WLinkPrices.support_of_layout laws sound load valid lay

omit a
variable (X)

theorem lower (pick : pick₀ x) (load : Load R H₀ x z f) (e : Event Z₀) :
    R5WFreeze.start R z ≤ (scan₀).cut e x := by
  obtain ⟨p,_,rep,_⟩ := R5WCrossOpen.issued ma ph (present run₀ pick) load
  rw [← (ph).first _ _ _ load _ rep]
  exact (panel X d).later _ _

theorem readAnswer {e : Event Z₀} (m : (R5WReselect.Paid.retained X d e).member y) (load : Load R H₀ y w f)
    (cp : Copy R H₀ x y (phys R w)) (ans : Answer R (head R w) ((scan₀).cut e y) j) :
    used R H₀ x j ∧ R5WChanges.lookup R H₀ x j = (T₀ e).name y ∧ ∀ i, j = R.S i → i < phys R w := by
  by_cases lt : (scan₀).cut e y < len R (head R w)
  · have real : (panel X d).cell y ((scan₀).cut e y) ≠ ⊥ := by
      apply (R5WKeys.live R X.P.height y ((scan₀).cut e y) (H := H₀)).mpr
      rwa [lengthAt,address_eq R load]
    obtain ⟨p,t⟩ := WithBot.ne_bot_iff_exists.mp real
    have labelEq : (R5WReselect.Paid.retained X d e).name y = ↑(ofLex p).1 := by
      rw [(panel X d).name _ _ m,← t];rfl
    have q : R5WFreeze.label R H₀ y ((scan₀).cut e y) = ↑(ofLex p).1 := labelEq
    obtain ⟨_,_,lr,i,pr,slot⟩ := (R5WFreeze.label_iff R).mp q
    obtain ⟨rfl,rfl⟩ := Load.unique R load lr
    obtain rfl := (ans.parent _).mpr pr
    have l := (load.1 _ _ slot).1
    have u := (cp _ l _).mp ((Load.slot R load).mpr slot)
    exact ⟨.inr ⟨_,_,rfl,u⟩,(R5WChanges.here R u).trans labelEq.symm,fun _ eq => R.succ_injective eq ▸ l⟩
  obtain rfl := (ans.resolve_left fun a => lt a.1).2
  rw [R5WChanges.none]
  refine ⟨.inl rfl,?_,fun i t => ((R5WBlocks.zero_le R i).not_gt ((R5WBlocks.next R).mp t.ge)).elim⟩
  rcases R5WFreeze.support R y ((scan₀).cut e y) (H := H₀) with eq|⟨_,_,_,eq⟩
  · exact eq.symm
  obtain ⟨_,_,r,_,a,_⟩ := (R5WFreeze.label_iff R).mp eq
  exact (lt ((Load.unique R r load).1 ▸ a.1)).elim
end
end R5WReselectSend
