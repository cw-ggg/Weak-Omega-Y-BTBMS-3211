import R5WSmallLettersCompare

/-! 对同槽的两个实际出现，先还原物理格，再比较第四符号。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5WSmallLetters
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WInternal R5WFreeze R5WChanges Classical R5WGoodPart
open HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals R5WKeys
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B C : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : ℕ} {D : R5WCode.Decoder n} [LinearOrder A] [LinearOrder B] [LinearOrder C]
  {Y : R5WChart.Rows H} {P : Parts H A B} {F : Alphabet A C}
  (a : R5WPrices.Audit R D P F Y) (e : Fin (n+1))

theorem locate {c : C} (used : Used a e c) : ∃ z : Y.Occ, ∃ i, i < R.S z.val.2 ∧
    P.height z.val.1 i ∈ Set.Ico (F.cap (n-e.val)) (F.cap (n-e.val+1)) ∧
    F.strip (n-e.val) (P.height z.val.1 i) = c := by
  obtain ⟨z,j,q⟩ := used
  have l := (live_iff a e z j).mp (q ▸ WithBot.coe_ne_bot)
  have h := upper a e z j
  change F.extract (n-e.val) (rawAt a e z.val.1 z.val.2 j) = ↑c at q
  rw [Alphabet.extract,if_pos l] at q
  unfold R5WGoodPart.rawAt R5WPrices.normal R5WPrices.word at l h q
  split at l <;> rename_i t
  · rw [dif_pos t] at h q
    rw [WithBot.map_coe] at q
    exact ⟨z,_,(R5WPrices.pos R D t).choose_spec.1,
      ⟨WithBot.coe_le_coe.mp l,WithBot.coe_lt_coe.mp h⟩,WithBot.coe_eq_coe.mp q⟩
  exact (WithBot.not_coe_le_bot _ l).elim

variable {M : Thin.Model true (n+1) V} {d : TextOrder R M.toHeadData A}
  {p : Parts M.toHeadData A B} {Y' : R5WChart.Rows M.toHeadData}
  (s : R5WPrices.Sound R D) (names : BareRun.Named M.toHeadData) (top : Complete R d p)
  (t : Trim d (pureZero s names) C) (a' : R5WPrices.Audit R D p t.alpha Y') (b : Letters p t.alpha)

local notation "H₀" => M.toHeadData

include top in
theorem slot_bound (physical : ∀ z : Y'.Occ, R5WPrices.Physical R D H₀ z.val.1)
    (len : ∀ z : Y'.Occ, z.val.2 < lengthAt R H₀ z.val.1)
    (inspect : ∀ z : Y'.Occ, ∀ i < lengthAt R H₀ z.val.1,
      Witness R n (baseAt R H₀ z.val.1) (rise R (address R H₀ z.val.1) i)) : SmallLetters a' b e := by
  let j := n-e.val
  let w := fun (z : Y'.Occ) i => val R (col R H₀ z.val.1) i
  let G := Set.Ico (t.alpha.cap j) (t.alpha.cap (j+1))
  have pos (z : Y'.Occ) (i) (l : i < R.S z.val.2) (g : p.height z.val.1 i ∈ G) :
      Logged R H₀ z.val.1 (w z i) ∧ Shape R j (baseAt R H₀ z.val.1) (expr R (w z i)) := by
    have li := l.trans_le ((R5WBlocks.next R).mpr (len z))
    have log := (physical z).logged i li
    refine ⟨log,identify s names d (physical z).ordered log (inspect z i li) ?_⟩
    unfold G at g
    rw [top.top,t.cap_eq] at g
    exact g
  intro c u
  obtain ⟨y,k,lk,gk,rfl⟩ := locate a' e u
  obtain ⟨log',q⟩ := pos y k lk gk
  obtain ⟨set,bound⟩ := collect R names top b j (markAt R H₀ j y.val.1 (expr R (w y k)))
  refine ⟨set,?_⟩
  intro c' u' le
  obtain ⟨x,i,li,gi,rfl⟩ := locate a' e u'
  obtain ⟨log,h⟩ := pos x i li gi
  have cmp := (t.alpha.mono j).le_iff_le gi gk |>.mp le
  rw [top.top] at cmp
  exact bound _ _ (lower_bound s names d (physical x).ordered log h (physical y).ordered log' q cmp)
end
end R5WSmallLetters
