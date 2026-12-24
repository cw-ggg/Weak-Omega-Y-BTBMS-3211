import R5WChartBare

/-! Restrict prices to the actual output of the first three rows. The
truncation changes the length parameter only for records that have already
left the run, never the physical row or its residual key. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5WChart
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WDescent R5WLogic R5WChoose OneY.PairPTO.ACA
noncomputable section
open Classical
variable {U Y K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {D : Five H (n+2)} [LinearOrder K] (B : Rows H)
  (R : Setup (events (vacant H n) D) H n K S) (g : U)

def pickedAt (r : Old V) := R.picked (view V g) (middle _) r

theorem chosen_def : Def V {old} (pickedAt R g) :=
  R.picked_def (known_view (Term.const g)) (e := fun _ => middle _) (x := id)
    (Term.const _) (.inl rfl)

def trim : Rows H where
  len r := if pickedAt R g r then B.len r else B.clear r
  clear := B.clear
  le r := by
    letI := numOrder H
    split
    · exact B.le _
    exact le_rfl
  lengths := by
    have flag := (chosen_def R g).fst (nat (V := V))
    apply ((flag.and B.lengths).or (flag.neg.and B.counts)).congr
    intro z
    by_cases h : pickedAt R g z.1 <;> simp [h]
  counts := B.counts

theorem trim_iff (r : Old V) (i : Num V) :
    (trim B R g).active r i ↔ pickedAt R g r ∧ B.active r i := by
  letI := numOrder H
  by_cases h : pickedAt R g r
  · simp [Rows.active,trim,h]
  simp only [Rows.active,trim,h,if_false,false_and,iff_false]
  exact fun q => q.1.not_gt q.2

theorem trim_bare : (trim B R g).bare D = B.bare D := rfl

variable {R g} {Q : Source H n Y} {T : Setup (events Q D) H n K S} {j : U}

theorem full_after (h : Common R T) (a : R.run g) (b : T.run j) {e : Event Q}
    (l : middle Q < e) {r : Old V} (m : (T.actual (view V j) e).member r) :
    (trim B R g).len r = B.len r := by
  have k : pickedAt R g r := by
    unfold pickedAt
    rw [(h.same a b (e := middle _) (f := middle _) le_rfl rfl).2]
    exact (T.inter b e ⟨⟨_,l⟩⟩ r).mp m _ l
  exact if_pos k

variable {M : Thin.Model true (n+1) V} {A : Raw (Tests V)}
  (B₀ : Rows M.toHeadData) (slots : Slots M.toHeadData)
  (Z : (Old V → Num V) → Fibre M.toHeadData K S)
  (u : TableData (events (vacant M.toHeadData n) (grid M)) (Z ∘ (B₀.bare (grid M)).cut))
  (rank : Ranking M.toHeadData) (names : BareRun.Named M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
  (F : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    F.admissible = Admissible M.toHeadData)

/-- The first execution takes no color words, ranks of words, or later tables. -/
def selected : Rows M.toHeadData :=
  let R := setup _ slots _ u rank names h F adm
  trim B₀ R (execute M R).choose

variable {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  (W : Groups (selected B₀ slots Z u rank names h F adm) L)
  (p : ∀ i, Prices (L i))
  (w : TableData (events (W.source p) (grid M)) (Z ∘ (W.scan (grid M) p).cut))

theorem selected_iff (r : Old V) (i : Num V) :
    let T := setup _ slots _ w rank names h F adm
    (selected B₀ slots Z u rank names h F adm).active r i ↔
      T.picked (view V (execute M T).choose) (middle _) r ∧ B₀.active r i := by
  intro T
  refine (trim_iff _ _ _ _ _).trans (and_congr ?_ Iff.rfl)
  exact Iff.of_eq (congrFun (same_middle W p slots Z u w rank names h F adm) r)

theorem terminal_cut {r : Old V} :
    let T := setup _ slots _ w rank names h F adm
    (T.actual (view V (execute M T).choose) (last _)).member r →
      (W.scan (grid M) p).cut (last _) r = B₀.len r := by
  intro T m
  let R := setup _ slots _ u rank names h F adm
  rw [Scan.finish]
  exact full_after B₀ (shared W p slots Z u w rank names h F adm)
    (execute M R).choose_spec.1 (execute M T).choose_spec.1
    (by_row _ (by simp [row,middle,last,single,site])) m

end
end R5WChart
