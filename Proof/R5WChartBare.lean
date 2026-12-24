import R5WChartPrefix

/-! A concrete first pass without any positive words or prices. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace R5WChart
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WDescent R5WLogic R5WChoose OneY.PairPTO.ACA
noncomputable section
variable {U K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)] {L : ∀ i, R5WClock.LocalOrder H (G i)}
  (D : Five H (n+2))

def Rows.bare (B : Rows H) : Scan (vacant H n) D where
  len := B.clear
  due _ := bareDue _
  gate _ _ _ := bare_gate _ _
  strict _ _ _ l _ := bare_strict _ l
  graph := by
    let Q := vacant H n
    let C := events Q D
    let Γ := up (up {old (V := V)} (nat (V := V))) C.code
    have t : Term {old} (old (V := V)) := .inl rfl
    have i : Term Γ (fun z => nat z.1.2) := (Term.snd _ _).fst _
    exact ((Eval.number H (a := fun z => z.1.2) i).num_lt ((B.counts.fst nat).fst C.code)).and
      (bare_read Q D (Γ := Γ) (i := fun z => z.1.2) (e := Prod.snd) i (Term.snd _ _))

theorem bare_value {X Y : Type} (P : Source H n X) (Q : Source H n Y) (i : Num V) :
    (bareDue P i).val = (bareDue Q i).val := by
  unfold bareDue
  split <;> rfl

namespace Groups
variable {B : Rows H} (W : Groups B L) (p : ∀ i, R5WLogic.Prices (L i))

theorem same_cut {e : Event (vacant H n)} {f : Event (W.source p)}
    (l : e ≤ middle _) (v : e.val = f.val) : (B.bare D).cut e = (W.scan D p).cut f := by
  letI := numOrder H
  have m : f ≤ middle _ := show f.val ≤ _ by rw [← v]; exact l
  funext r
  have eq (i) : i < (B.bare D).cut e r ↔ i < (W.scan D p).cut f r := by
    rw [W.early D p m,Scan.slot]
    change i < B.clear r ∧ (bareDue (vacant H n) i).val ≤ e.val ↔ _
    rw [bare_value _ (W.source p),v]
    rfl
  exact le_antisymm (le_of_not_gt fun l => ((eq _).mp l).false)
    (le_of_not_gt fun l => ((eq _).mpr l).false)
end Groups

variable {M : Thin.Model true (n+1) V} {A : Raw (Tests V)} [LinearOrder K]
  {B : Rows M.toHeadData} {F : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  (W : Groups B F) (p : ∀ i, Prices (F i))
  (slots : Slots M.toHeadData) (Z : (Old V → Num V) → Fibre M.toHeadData K S)
  (u : TableData (events (vacant M.toHeadData n) (grid M)) (Z ∘ (B.bare (grid M)).cut))
  (w : TableData (events (W.source p) (grid M)) (Z ∘ (W.scan (grid M) p).cut))
  (rank : Ranking M.toHeadData) (names : BareRun.Named M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
  (T : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    T.admissible = Admissible M.toHeadData)

theorem shared : Common (setup _ slots _ u rank names h T adm) (setup _ slots _ w rank names h T adm) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ l q => congrArg Z (W.same_cut (grid M) p l q)⟩

theorem same_middle :
    let R := setup _ slots _ u rank names h T adm
    let S := setup _ slots _ w rank names h T adm
    R.picked (view V (execute M R).choose) (middle _) =
      S.picked (view V (execute M S).choose) (middle _) := by
  intro R S
  exact ((shared W p slots Z u w rank names h T adm).same
    (execute M R).choose_spec.1 (execute M S).choose_spec.1 le_rfl rfl).2

end
end R5WChart
