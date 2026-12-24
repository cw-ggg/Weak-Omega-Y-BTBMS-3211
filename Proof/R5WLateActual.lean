import R5WLateCursor

/-! 在修剪行的实际价格表上开启全部实票。正式执行沿用原图。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5WLate
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WArrivals R5WChart R5WJoin R5KProgram R5WCode R5WHistory
open R5WFreeze (rank slots sheet)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {D : R5WCode.Decoder n} {Q : Extra n} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) (d : X.PriceData)

local notation "S₀" => R5WFreeze.setup R X.names X.ad X.k X.p X.h X.F X.adm d.archive.groups d.price
local notation "S₁" => R5WSelection.setup R X.names X.ad X.k X.p X.h X.F X.adm d.archive d.price
local notation "F₀" => d.archive.groups.source d.price
local notation "cut₀" => R5WSelection.cut R D X.names X.P d.archive.groups (grid M) d.price
local notation "g₀" => Classical.choose (execute M S₀)

theorem decks (active : R5WGoodPart.ActiveTest X.rows) : AllDecks S₁ := by
  intro t ne
  obtain ⟨T⟩ := has_route d.archive d.price active t ne
  have eq (i x) : cut₀ (T.event i) x = position R D T X.names X.P i x :=
    R5WSelection.late R D X.names X.P d.archive.groups (grid M) d.price d.archive.paid
      (fun _ => rfl) (T.pick i).1 (T.pick i).2 x
  refine ⟨T.event,T.range,T.ev (fun _ => rfl) (grid M),lt_test d.archive d.price T,?_,?_⟩
  · refine (key_test R D T X.names X.P (R5WKeys.localKey X.names X.read)).congr ?_
    intro z
    rw [← eq,← eq]; rfl
  refine (name_test R D T X.names X.P).congr ?_
  intro z
  rw [← eq]; rfl

theorem seed (early : X.Early) : Test M.toHeadData {BoundedDef.old}
    ((S₀).picked (view V g₀) (middle F₀)) := by
  let B := X.pre
  have key := R5WKeys.localKey X.names X.read
  have w := (R5WWindows.bare R X.names X.ad X.k X.p X.h X.F X.adm X.priority key early).1
  have seen := R5WArrivals.middle R X.names X.ad X.k X.p X.h X.F X.adm X.priority key
    (w _ (.inl rfl))
  have eq := same_middle d.archive.groups d.price (slots R X.names) (sheet R X.names X.ad X.k X.p)
    B.data (S₀).data (rank R X.names X.p) X.names X.h X.F X.adm
  refine Test.unary ((S₀).picked_def (known_view (.const g₀)) (e := fun _ => middle F₀)
    (x := id) (.const _) (.inl rfl)) ?_
  exact eq ▸ seen

section
variable {K S Z : Type} [LinearOrder K] {F : Source M.toHeadData n Z} {L : Five M.toHeadData (n+2)}
  {P T : Setup (events F L) M.toHeadData n K S} {g : U}

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem transport (eq : P.picked (view V g) = T.picked (view V g)) (ar : P.A = T.A)
    (w : R5WWindows.Paid T g) : R5WWindows.Paid P g := by
  intro t l ne many small
  obtain ⟨p,r,c,h⟩ := w t l ne many small
  refine ⟨p,r,c,?_⟩
  have b : R5WSample.Bit P g p = R5WSample.Bit T g p := by
    unfold R5WSample.Bit
    rw [eq]
  unfold R5WWindows.Ready R5WSample.LocalSource
  rw [b,ar]
  exact h
end

/-- 任一合格档案可用。读法变更不更换执行图。 -/
theorem late (early : X.Early) : X.Late d := by
  obtain ⟨run,_,_,same,_⟩ := R5WSelection.same R X.names X.ad X.k X.p X.h X.F X.adm d.archive d.price
  have f := (R5WSelection.registered R X.names X.ad X.k X.p X.h X.F X.adm d.archive d.price).1
  have h := seed X d early
  rw [same] at h
  refine transport same rfl (later run f ?_ h (decks X d (X.active early)))
  intro t
  exact inputs R (c := cut₀ t) (names' := X.names) (ad := X.ad) (p := X.p) rfl rfl
    (R5WKeys.localKey X.names X.read) X.priority
    (R5WSelection.local_read R D X.names X.P d.archive.groups (grid M) d.price d.archive.paid
      (fun _ => rfl) rfl t)

theorem chosen (f : X.First) : X.Late (X.priced f).some := late X _ f.early

theorem paid_first (f : X.First) : X.Paid := X.paid f.early _ (chosen X f)
end
end R5WLate
