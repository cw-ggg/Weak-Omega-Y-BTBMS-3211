import R5WGoodPartFirst
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5WGoodPart
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open BoundedDef HullTriangle R4Forest R5WInternal R5WFreeze R5WChanges R5WChart Classical
open R5WLogic HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B C K L : Type} {V : ℕ → U → U → Prop}
  {n : Nat} {M : Thin.Model true (n+1) V} {Q : Raw (Tests V)}
  [LinearOrder K] [LinearOrder L] [LinearOrder A] [LinearOrder B] [LinearOrder C]
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
variable {u : Num V → Old V} (names : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V K) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q)
  (J₀ : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    J₀.admissible = Admissible M.toHeadData)

local notation "S₀" => bareSetup R names ad k p h J₀ adm
local notation "g₀" => Classical.choose (execute M S₀)
local notation "Y₀" => R5WFreeze.selected R names ad k p h J₀ adm
local notation "Z₀" => Setup.raw S₀ (Setup.first S₀)
local notation "picked₀" => Setup.picked S₀ (view V g₀) (Setup.first S₀)

variable {D : R5WCode.Decoder n} {P : R5WKeys.Parts M.toHeadData A B}
  {F : Alphabet A C} {f : Num V → Num V} {key : Old V → L} {cost : Ranking M.toHeadData}

open R5WBranches (numeral)

theorem closed_name (src : R5WBranches.Source R D f) {x : Old V}
    (mem : R5WBlocks.member M.toHeadData R f x) : (Z₀).name x = ⊥ := by
  obtain ⟨i,z,e,l,rfl⟩ := mem
  have r := R5WBranches.root R (src.marked i).2.1 (src.inspect i) e l
  have no := R5WBranches.none_of_closed R (src.marked i).2.1.1 r.bound r.closed
  by_contra t
  obtain ⟨_,q⟩ := WithBot.ne_bot_iff_exists.mp t
  let x := OldInduction.old M.toHeadData z
  let j := ((rows R names).bare (grid M)).cut (R5WChart.first _) x
  obtain ⟨y,g,load,_⟩ := (label_iff R (x := x) (k := j)).mp q.symm
  rcases load.2 with ⟨v,i,reply,_⟩|⟨_,_,b⟩
  · obtain rfl := OldInduction.old_inj M.toHeadData v
    exact no i reply
  exact pack_ne b

include names in
theorem closed_edge (key : Old V → L) (cmp : R5WPool.Compares M.toHeadData R D f key)
    (oldF : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ f)) :
    ∃ g : Old V, ∀ x y, Graph.Entry (part V) g x y ↔
      R5WBlocks.member M.toHeadData R f x ∧ R5WBlocks.member M.toHeadData R f y ∧ key y < key x := by
  obtain ⟨a⟩ := R5WBlocks.addresses M.toHeadData R f names
  obtain ⟨b,t⟩ := a.range oldF
  obtain ⟨test⟩ := R5WBlocks.test_closed R f names (R5WPool.numeric_less M.toHeadData R D f cmp)
  exact test.square M.toHeadData t

local notation "T₀" => R5WBlocks.pool R f M.toHeadData key cost
local notation "chi" => R5WRead.letter Z₀ T₀ (Table.name Z₀) (fun _ => false)

variable (read : R5WKeys.Reads R P k)
    (prio : OnSquares M (fun x y => (R5WFreeze.rank R names p).rank x ≤ (R5WFreeze.rank R names p).rank y))

include read prio in
theorem same_test
    (cmp : R5WPool.Compares M.toHeadData R D f key)
    (oldF : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ f)) :
    ∃ same : Old V → Old V → Prop,
      Test M.toHeadData (up {old} old) (fun z => same z.1 z.2) ∧
      ∀ x y, ((Z₀).name x = ⊥ → (T₀).member x) → ((Z₀).name y = ⊥ → (T₀).member y) →
        (same x y ↔ chi x = chi y) := by
  obtain ⟨g,t⟩ := closed_edge R names key cmp oldF
  let H := M.toHeadData
  have input := bare_inputs R names ad k p h J₀ adm prio (R5WKeys.localKey names read) (S₀).first
  have v : Var {old} (old (V := V)) := rfl
  have edge : Test H (up {old} old) (fun z => Graph.Entry (part V) g z.1 z.2) :=
    .ofDef (Safe.entry_old_def (x := Prod.fst) (y := Prod.snd) (z := fun _ => g)
      (.const _ (.old g.property)) ((v.fst _).term H) (Bare.Endpoint.Local.Term.snd _ _ _))
  have reverse := lift₂ (x := Prod.snd) (y := Prod.fst) edge (Var.snd _ _) (v.fst _)
  have other := lift₂ (x := Prod.snd) (y := Prod.fst) input.key (Var.snd _ _) (v.fst _)
  have closed := (input.fixed ⊥).fst (old (V := V))
  let Z := Z₀
  let eq := fun x y => Z.name x = Z.name y ∧
    (Z.name x = ⊥ → ¬Graph.Entry (part V) g x y ∧ ¬Graph.Entry (part V) g y x) ∧
    (Z.name x ≠ ⊥ → ¬Z.key x < Z.key y ∧ ¬Z.key y < Z.key x)
  refine ⟨eq,input.same.and ((closed.imp (edge.neg.and reverse.neg)).and
    (closed.neg.imp (input.key.neg.and other.neg))),?_⟩
  intro x y mx my
  change eq x y ↔ R5WRead.letter Z T₀ Z.name (fun _ => false) x = R5WRead.letter Z T₀ Z.name (fun _ => false) y
  by_cases l : Z.name x = Z.name y
  · by_cases q : Z.name x = ⊥
    · have r := l.symm.trans q
      have a : R5WBlocks.member M.toHeadData R f x := mx q
      have b : R5WBlocks.member M.toHeadData R f y := my r
      simp [eq,R5WRead.letter,q,r,t,a,b,R5WBlocks.pool]
      exact le_antisymm_iff.symm
    simp [eq,R5WRead.letter,← l,q]
    exact and_comm.trans le_antisymm_iff.symm
  exact iff_of_false (fun e => l e.1) (fun e => l (congrArg (fun z : R5WRead.Letter H K L => (ofLex z).1) e))
end
end R5WGoodPart
