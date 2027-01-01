import R5ZHZYCoverScan
/-! 反向覆盖归约。实切表只须接收实际闭池的单个及成对出口。 -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace R5ZHZYCover
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WCode R5KProgram Denumerable TBMS.Native HeadClock R4Forest R5WDescent R5WModelReview R5WPool R5WBranches R5ZFullPairRank
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {n k b : ℕ}
namespace Screen
variable (F : Screen)

/-- 按词的验史簿、局部比较和母项选择位，不要求源词列或母列按给定次序下降。 -/
def Supply (n : ℕ) : Prop := ∀ {X : Type} {W : ℕ → X → X → Prop} (M : Bare.Ground W),
  let H := M.toHeadData
  Bare.Global H n → BareRun.Named H →
  letI := numOrder H
  ∀ [Zero (Num W)] (R : RawModel (Tests W)) (h : KeyDecode.Numbers R.toRaw),
  NatPlus.Mixed H R.toRaw → ∀ d t, R5WHistory.Book R H decoder tests d t →
  Admissible H (OldInduction.old H ∘ d) → (∀ x, ∃ i, x ≤ d i) → (∀ i, F.pass (Tests W) (d i)) →
  R5WKeys.Checked R decoder → R5WPrices.Sound R decoder → (∀ i, R5WKeys.Profile R (d i)) →
  Source R decoder d → R5WMixed.RowLaws R decoder d →
  ∀ {L : Type} [LinearOrder L] (key : Old W → L) (p : Ranking H),
  Compares H R decoder d key → R5WCrossSize.Priced R H p →
  ∀ u, Admissible H u → (∀ i, R5WBlocks.member H R d (u i)) →
  letI := numBot (H := H) h
  ∀ D : Tails (Num W) (Old W), D.admissible = Admissible H → D.shift = (PA.numbers R.toRaw).plus →
  let Z := R5WBlocks.pool R d H key p
  (∀ i, Z.selected D (u i)) →
  ∃ (E K S : Type) (_ : LinearOrder E) (_ : LinearOrder K) (_ : LinearOrder S)
    (P : Scan H R.toRaw h D Z E K S), Posts R u (P.T P.first) ∧
      ∀ x y, Ticket R H u (numeral H x) → Ticket R H u (numeral H y) →
        R5WMixed.Before R decoder (loc R x) (loc R y) →
        (P.T P.first).key (numeral H x) < (P.T P.first).key (numeral H y)

theorem excludes (s : F.Supply n) (M : Bare.Ground V) (g : Bare.Global M.toHeadData n)
    (names : BareRun.Named M.toHeadData) : ¬ F.Counter M := by
  let H := M.toHeadData
  letI := numOrder H
  rintro ⟨z,R,d,t,h,mix,col,pass⟩
  obtain ⟨_,_,src,laws,_,_,_,key,p,cmp,price,⟨I⟩,_,_,_,_,u,seed,ad,mem,_,D,adm,sh,best⟩ :=
    Pool.input R names cert verify col.words col.marks col.earlier h mix
  obtain ⟨checks,_,_,_,_,more⟩ := R5WLinkPrices.checked_layers R names col.book.finalCheck
    col.words col.earlier
  have sound := R5WPrices.sound decoder R names col.words col.earlier checks (fun i => (more i).2.1)
  have large := R5WMixedRows.unbounded R names col.words col.earlier
  letI := numBot (H := H) h
  obtain ⟨E,K,S,_,_,_,P,post,lt⟩ := s M g names R h mix d t col.book col.words
    large pass checks sound (fun i => (more i).2.2.1) src laws key p cmp price
    u ad mem D adm sh (best.selected I.size)
  obtain ⟨y,ay,ticket,step⟩ := seed
  refine P.stop names adm ⟨y,by rw [adm];exact ay,fun i => post _ (ticket i),?_⟩
  intro i j l
  obtain ⟨x,v,a,b,e⟩ := step i j l
  exact (show (P.T P.first).key (y j) < (P.T P.first).key (y i) from by
    rw [a,b];exact lt _ _ (a ▸ ticket j) (b ▸ ticket i) e)

theorem provable (s : F.Supply n) : Bare.proves (Bare.plus n) F.order :=
  F.proves (F.excludes s)

theorem covered (s : F.Supply (n+1)) (ok : ∀ x : Earlier k b, F.keep (Encodable.encode
    (R4Validity.enc x.val.val))) : Height.Covered n (branch k b) :=
  ⟨F.order,F.provable s,⟨F.embedding ok⟩⟩

end Screen

/-- 实际输出上的检查正确性、物理归纳与实切表供给彼此独立。 -/
structure Data (k b : ℕ) where
  screen : Screen
  P : BTBMS.Forest → Prop
  start : P (slots k b)
  step : ∀ {x y : BTBMS.Forest} {n : ℕ}, BTBMS.IsStd x → x ≠ .empty →
    BTBMS.expand x n = some y → P x → P y
  sound : ∀ x, BTBMS.IsStd x → P x → screen.keep (Encodable.encode (R4Validity.enc x))
  supply : screen.Supply (k+2)

theorem cover (w : Data k b) : Height.Covered (k+1) (branch k b) :=
  w.screen.covered w.supply (w.screen.checked w.start w.step w.sound)

theorem reverse (w : ∀ b, Nonempty (Data k b)) :
    R5TriProbe.R (dst k true) ≤ OneY.PairPTO.seedRank (k+3) :=
  (Height.reverse (k+1) k true).mp fun b => (w b).elim cover

theorem pair (w : ∀ b, Nonempty (Data k b))
    (forward : Nonempty (OneY.PairPTO.geomComparator (k+2) ↪r R5WEqualityWindow.pred (dst k true).val)) :
    R5Translator.EqualRank (R5ZYLiftPosition.b (k+2)) (target k true) :=
  (Height.pair_test k).mpr ⟨forward,fun b => (w b).elim cover⟩
end R5ZHZYCover
