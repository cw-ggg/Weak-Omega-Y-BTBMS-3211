import R5WTapesRead
import R5WTapesBare

/-! 在同一登记簿下读初切的两个实际余块。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5WTapes
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze R5WTerminal
open R5WChanges (Live present same_step Copy Render child raised mother lookup used)
open R5WRender (originAt entire liftTo)
noncomputable section
variable {U X K I : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] [LinearOrder I] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n (WithBot K) (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V (WithBot K)}
  {g : U} {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V} {ord : R5WKeys.TextOrder R H I}

theorem bare (names : BareRun.Named H) (adm : Admissible H (OldInduction.old H ∘ d))
    (fall : ∀ i j, i < j → Earlier R (d j) (d i)) (ok : ∀ i, (bareCheck k).check R (d i)) :
    ∀ s t i, Bare R s t i := by
  intro s t i
  obtain ⟨j,l⟩ := R5WMixedRows.unbounded R names adm fall (R.pair s (R.pair t i))
  have h := ok j _ l
  simp only [R.left_pair,R.right_pair] at h
  exact h

theorem nonempty {c p : Num V} (h : Reply R c p) : R.zero < len R c :=
  h.elim (fun t => (R5WBlocks.zero_le R _).trans_lt t.2.1) (fun t => t.2.1)

theorem runs (mat : Matches R names ad B keys F) (ph : R5WFreeze.Physical R B) (run : F.run g)
    (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
    (laws : R5WRender.Laws R A) (sound : R5WKeys.Sound R A) (seen : R5WRender.Inspected R d)
    (shifts : R5WRender.Shifts R) (test : ∀ s t i, Bare R s t i) (scale : R5WRender.Scale R ord K)
    (value : ∀ x i, keys.value x i = ↑(scale.value (x,.cut i))) : Runs R F g d := by
  intro b t y r z w p h x v f _ _ _ _ pick load st step smaller _ _ cp live i s ls att bareW
  have same := same_step st
  have same' := same_step step
  have zw : R5WChanges.same R z w := ⟨same.1.symm.trans same'.1,same.2.symm.trans same'.2⟩
  have small : phys R z < phys R w := by
    unfold phys R5WPool.number;rw [show R5WPool.bottom R _ = _ from zw.2];exact R5WBlocks.shift_strict R _ smaller
  have ly := load_copy load cp small (fun _ e => (reply_unique R st.2.2.2.2 e) ▸ step.2.2.2.2)
  have lt : Live F g t := present run pick
  have lz : R5WHistory.Listed R (d i) (R5WBranches.base R z) s := by rw [zw.2];exact ls
  have az : R5WHistory.Attached R s (R5WBranches.base R z) (word R z) s := by rw [zw.1,zw.2];exact att
  have eq : originAt R H y = phys R w := by rw [originAt,address_eq R ly]
  have e : originAt R H t = phys R z := by rw [originAt,address_eq R load]
  have copy : Copy R H y t (originAt R H t) := fun _ _ _ => (Load.slot R load).trans (Load.slot R ly).symm
  have strict : StrictMonoOn (lookup R H y) (used R H y) := (R5WChanges.book mat ph run live ly).strict
  let c := R5WRender.code laws sound strict scale names
  refine ⟨(eq ▸ c : Render R H (WithBot K) y (phys R w)),?_⟩
  dsimp only
  intro _
  have wz : get R s (phys R w) = head R w := att.2.2 _ (by rw [← same'.1];exact step.2.1)
  have zz : get R s (phys R z) = head R z := az.2.2 _ (by rw [← same.1];exact st.2.1)
  have ok := test s (phys R w) (phys R z) (by rw [wz];exact nonempty step.2.2.2.2)
    (by rw [wz];exact bareW) (by rw [zz];exact nonempty st.2.2.2.2)
  have me : mother R s (phys R w) R.zero (phys R z) = entire R s (phys R z) (R5WFreeze.start R z) := by
    unfold R5WChanges.mother entire R5WFreeze.start
    by_cases q : R.right (get R (head R z) R.zero) = R.zero
    · rw [if_pos q,ok.1 (by rw [zz];exact q)]
    rw [if_neg q,ok.2 (by rw [zz];exact q)]
  have ce : child R s (phys R w) R.zero = entire R s (phys R w) (R5WFreeze.start R w) := by
    rw [R5WFreeze.start,if_pos bareW];rfl
  have mov : R5WRender.Raised R (originAt R H t) (originAt R H y)
      (entire R s (phys R z) (R5WFreeze.start R z)) (raised R s (phys R w) R.zero (phys R z)) := by
    rw [e,eq,raised,me];exact shifts _ _ _ small.le
  obtain ⟨vy,qy⟩ := R5WRender.residual mat ph run src pool seen live ly ls att le_rfl
  obtain ⟨vt,qt⟩ := R5WRender.residual mat ph run src pool seen lt load lz az le_rfl
  rw [ce,R5WTerminal.First,R5WRebase.actual_key mat,R5WRebase.actual_key mat,mat.first,
    ph.first _ _ _ ly _ step.2.2.2.2,ph.first _ _ _ load _ st.2.2.2.2,value,value]
  have left := R5WRender.reindex eq (R5WRender.image laws sound ly (x := y) (fun _ _ _ => Iff.rfl)
    vy qy (R5WRender.self_raised R _ _) (R5WRender.cap mat ph run src pool live ly ls att) strict scale names)
  have right := R5WRender.reindex eq (R5WRender.image laws sound load copy vt qt mov
    (R5WRender.cap mat ph run src pool lt load lz az) strict scale names)
  exact ⟨left.1,left.2,right⟩
end
end R5WTapes
