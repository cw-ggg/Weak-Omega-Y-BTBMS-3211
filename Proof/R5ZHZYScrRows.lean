import R5ZHZYScrDigits

/-! 由原母池和实际访问读行，不需要把任意旧记录都当作物理记录。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZHZYScr
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second HeadClock
open R5ZHZYCover R5WRegister R5WDescent R5WLogic R5WBranches R5WFreeze
open R5WKeys (lengthAt)
open R5WPrices (baseAt)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X K : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n m b : ℕ} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x f : Old V} {z i : Num V} {d : Num V → Num V}
  (first : R5WFreeze.Physical R B) (run : F.run g)
  (src : Source R decoder d) (pool : ∀ i, R5WBlocks.member H R d (u i))
  (ok : ∀ j, (screen m b).pass (Tests V) (d j))

theorem loaded (load : Load R H x z f) (p : (screen m b).pass (Tests V) i)
    (v : Seen R i (R5WBranches.base R z) (word R z)) (l : col R z < R5WInternal.len R (word R z)) :
    RowOK R m b (baseAt R H x) (R5WPrices.col R H x) := by
  rw [baseAt,R5WPrices.col,address_eq R load]
  exact seen ((pass R _).mp p) v l

include first run src pool ok

theorem live (a : R5WFreeze.Matches R names ad B keys F) (p : R5WChanges.Live F g x) :
    RowOK R m b (baseAt R H x) (R5WPrices.col R H x) := by
  obtain ⟨z,f,l⟩ := R5WTerminal.loaded a first p
  obtain ⟨lt,j,w⟩ := R5WChanges.layer_of a first run src pool p l
  exact loaded l (ok j) w lt

theorem picked (a : R5WCrossStep.Matches R names ad B keys F) (p : F.picked (view V g) F.first x) :
    RowOK R m b (baseAt R H x) (R5WPrices.col R H x) := by
  obtain ⟨z,f,l⟩ := R5WCrossStep.loaded a first (R5WChanges.present run p)
  obtain ⟨v,j,s,_,ls,att,_⟩ := R5WCrossStep.layer_of a first run src pool p l
  exact loaded l (ok j) ⟨s,ls,att⟩ v.2.1

theorem paid (a : R5WCrossStep.Matches R names ad B keys F) (p : F.picked (view V g) F.first x)
    (l : i < lengthAt R H x) : Nonempty (Price.Digits R H m b x (R.S i)) :=
  digits (picked first run src pool ok a p) ((R5WBlocks.next R).mpr l)

variable {A L T : Type} [LinearOrder A] [LinearOrder L] [LinearOrder T]
  {ord : R5WKeys.TextOrder R H A} {parts : R5WKeys.Parts H A L} {Y : R5WChart.Rows H}

theorem quota (a : R5WCrossStep.Matches R names ad B keys F)
    (profile : ∀ i, R5WKeys.Profile R (d i)) (s : R5WPrices.Sound R decoder)
    (c : R5WKeys.Complete R ord parts) (t : R5WPrices.Trim ord (R5WPrices.pureZero s names) T)
    (p : ∀ o : Y.Occ, F.picked (view V g) F.first o.val.1)
    (l : ∀ o : Y.Occ, o.val.2 < lengthAt R H o.val.1) :
    Price.Quota (R := R) (Y := Y) (F := t.alpha) (P := parts) m b :=
  Price.quota s names c t
    (fun o => R5WCrossStep.old_price a first run src pool profile cert (p o)) l
    (fun o => paid first run src pool ok a (p o) (l o))
end
end R5ZHZYScr
