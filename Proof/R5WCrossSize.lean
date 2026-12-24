import R5WCrossSizePay
import R5WCrossStepRun

/-! 在同一个解码器、历史和尾操作上重选闭母列、跨层原表的零名列。 -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5WCrossSize
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WCode R5WHistory R5KProgram
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WFreeze (Keys Seed smallLt)
noncomputable section
variable {U K A B : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  (R : RawModel (Tests V)) [LinearOrder K] [LinearOrder A] [LinearOrder B]
  {n m : ℕ} {M : Thin.Model true (n+1) V} {u : Num V → Old V}
  {Q : Raw (Tests V)} (names : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V K) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q)
  (J : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    J.admissible = Admissible M.toHeadData)
  {D : Decoder m} {f : Num V → Num V}
  {d : R5WKeys.TextOrder R M.toHeadData A} {P : R5WKeys.Parts M.toHeadData A B}
local notation "H₀" => M.toHeadData
local notation "S₀" => R5WCrossStep.bareSetup R names ad k (rank R names p) h J adm
local notation "g₀" => Classical.choose (execute M S₀)
local notation "Z₀" => Setup.raw S₀ (Setup.first S₀)

theorem candidate (s : R5WKeys.Checked R D) (c : R5WKeys.Complete R d P) (r : R5WKeys.Reads R P k)
    (src : Source R D f) (w : ∀ i, R5WBlocks.member H₀ R f (u i)) (seed : Seed R H₀ D u) :
    let S := S₀
    letI := numOrder H₀
    letI := numBot (H := H₀) h
    ∃ y, (S.raw S.first).candidate J ↑(zero H₀) y := by
  intro S
  obtain ⟨y,ok,t,lt⟩ := seed
  have post : Posts R u (Z₀) := R5WCrossStep.posts names ad k (rank R names p)
    (R5WKeys.barePhysical R names) src w
  have step (i j) (l : smallLt H₀ i j) : (Z₀).key (y j) < (Z₀).key (y i) := by
    obtain ⟨a,b,ea,eb,e⟩ := lt i j l
    rw [ea,eb]
    exact (R5WKeys.agrees s c r (R5WKeys.bareMatch R names ad k p h J adm)
      (R5WKeys.barePhysical R names) src w a b (ea ▸ t j) (eb ▸ t i)).mpr e
  letI := numOrder H₀
  letI := numBot (H := H₀) h
  exact ⟨y,by rw [adm];exact ok,fun i => post _ (t i),fun {i j} l => step i j l⟩

omit [LinearOrder A] [LinearOrder B] in
theorem best (prio : OnSquares M (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y))
    (localKey : R5WFreeze.Safe.LocalKey H₀ k)
    (cand : let S := S₀; letI := numOrder H₀; letI := numBot (H := H₀) h
      ∃ y, (S.raw S.first).candidate J ↑(zero H₀) y) :
    let S := S₀
    let cost := rank R names p
    let g := g₀
    letI := numOrder H₀
    letI := numBot (H := H₀) h
    ∃ y, Best (S.raw S.first) J cost.rank ↑(zero H₀) y ∧
      (∀ x, S.hit (S.raw S.first) ↑(zero H₀) x ↔ ∃ i, y i = x) ∧
      ∀ i, S.picked (view V g) S.first (y i) := by
  intro S cost g
  have ph := R5WCrossStep.preliminary R names ad k (rank R names p) h J adm prio localKey
  letI := numOrder H₀
  letI := numBot (H := H₀) h
  have sheet := Sheet.fixed (S.data.pool (↑(zero H₀)))
  obtain ⟨y,read,r,_,_,step,done⟩ := sheet.column S.names S.h S.p S.first S.D S.adm cand
  have ok := compress S.names S.h S.p (bad_edges M S.names S.h sheet S.first (ph.bottom _) S.D S.adm)
    ph.priority read step
  refine ⟨y,done ok,fun x => exists_congr (fun i => r i x),?_⟩
  intro i
  exact (S.first_picked (execute M S).choose_spec.1 _).mpr (.inl ⟨i,(r i _).mpr rfl⟩)

variable {L : Type} [LinearOrder L]

def Chosen (f : Num V → Num V) (key : Old V → L) (q : Ranking H₀) :=
  let S := S₀
  let g := g₀
  let T := R5WBlocks.pool R f H₀ key q
  let cost := rank R names p
  letI := numOrder H₀
  letI := numBot (H := H₀) h
  J.shift = (PA.numbers Q).plus ∧ Best T J q.rank () u ∧
    (∀ x, S.picked (view V g) S.first x → (S.raw S.first).selected J x) ∧
    ∃ y, Best (S.raw S.first) J cost.rank ↑(zero H₀) y ∧
      (∀ x, S.hit (S.raw S.first) ↑(zero H₀) x ↔ ∃ i, y i = x) ∧
      ∀ i, S.picked (view V g) S.first (y i)

variable {T : BitTest (good m)} {E : Extra m}

omit [LinearOrder A] [LinearOrder B] [LinearOrder K] [LinearOrder L] in
theorem first (cert : Certified D T) (v : Verified D (R5WKeys.checks D E))
    (old : Admissible H₀ (OldInduction.old H₀ ∘ f)) (ok : ∀ i, Marked R D (f i))
    (fall : ∀ i j, i < j → Earlier R (f j) (f i)) (mix : NatPlus.Mixed H₀ Q) :
    ∃ t, Book R H₀ D (R5WKeys.checks D E) f t ∧ Source R D f ∧ R5WKeys.Checked R D ∧
    ∃ (L : Type) (_ : LinearOrder L) (key : Old V → L) (q : Ranking H₀),
      R5WPool.Compares H₀ R D f key ∧ Priced R H₀ q ∧
    ∃ (u : Num V → Old V) (ad : Admissible H₀ u), (∀ i, R5WBlocks.member H₀ R f (u i)) ∧ Seed R H₀ D u ∧
    ∃ (J : letI := numOrder H₀; letI := numBot (H := H₀) h; Tails (Num V) (Old V))
      (adm : letI := numOrder H₀; letI := numBot (H := H₀) h; J.admissible = Admissible H₀)
      (p : Ranking H₀), OnSquares M (fun x y => (rank R names p).rank x ≤ (rank R names p).rank y) ∧
    ∀ {A B K : Type} [LinearOrder A] [LinearOrder B] [LinearOrder K]
      {d : R5WKeys.TextOrder R H₀ A} {P : R5WKeys.Parts H₀ A B} (k : Keys V K),
      R5WKeys.Complete R d P → R5WKeys.Reads R P k → Chosen R names ad k p h J adm f key q := by
  obtain ⟨t,b,src,_,more,L,o,key,q,cmp,cost,_,_,_,_,_,u,seed,ad,mem,_,J,adm,shift,closed⟩ :=
    input R names cert v old ok fall h mix
  have check := R5WKeys.checked R names old fall (fun i => (more i).2.2.2.2.1)
  obtain ⟨p,prio⟩ := priority R M names
  refine ⟨t,b,src,check,L,o,key,q,cmp,cost,u,ad,mem,seed,J,adm,p,prio,?_⟩
  intro A B K _ _ _ d P k c r
  have localKey := R5WKeys.localKey names r
  have cand := candidate R names ad k p h J adm check c r src mem seed
  exact ⟨shift,closed,R5WCrossStep.optimal R names ad k (rank R names p) h J adm prio localKey,
    best R names ad k p h J adm prio localKey cand⟩
end
end R5WCrossSize
