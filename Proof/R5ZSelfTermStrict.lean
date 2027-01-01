import R5ZSelfTerm

namespace R5ZSelfTerm
open R5Z.Cantor R5Z.Cantor.Queries R5ZHeadWF R5ZTipDepth
open LiftRun (yRun bRun)
open LiftRun.Self (source target)
open R5ZSelfReadY (original w)
open R5ZSelfPassBT (B₀ H)
open Weak (Word)
open BTBMS (Forest)
set_option maxHeartbeats 3800000
set_option maxRecDepth 20000

section
variable {X Z : Type} [LinearOrder X] {A : Site X} {D : Site Z} {F : Face X} {G : Face Z}
    {g : X → Option Z} {x d : X} {N : Names X}

/-- 压名后所求的头缺失时，根字母失败，不依赖尾表及字母树预算。 -/
theorem letter_none (tree : A.tree d = .node d (.tail A.empty) (.tail A.empty))
    (dense : F.dense d = some d) (miss : g d = none) (ys : List Z) :
    A.letter D (F.alphabet G g) d ys = none := by
  have bad (lookup : X → Option Z) : A.q.applyBlock (F.alphabet G g) lookup d = none := by
    rw [applyBlock]
    cases (A.q.support d).mapM lookup with
    | none => rfl
    | some xs => rw [Option.bind_some,Face.alphabet,dense,Option.bind_some,miss];rfl
  unfold Site.letter Site.direct
  rw [tree]
  cases A.size d with
  | zero => rfl
  | succ n =>
    simp only [Named.mapAt,Named.mapStep,bad];rfl

theorem atom_none {q : Queries X} {C : Codec X} {E : Codec Z} {f : BlockMap X Z}
    (c : C.Correct N) (s : q.Step N) (fix : Fixed N x) (block : q.blocks x = [d])
    (supp : q.support d = []) (bad : f d [] = none) (load : List Z → Z) :
    q.value C E f load x = none := by
  have k : q.convert f load x = none := by
    rw [s.equation _ _ fix,prepare,block,List.mapM_cons,applyBlock,supp,List.mapM_nil,
      Option.pure_def,Option.bind_some,bad];rfl
  unfold Queries.value Codec.move
  cases e : changeNames (q.convert f load) (C.read x) with
  | none => rfl
  | some t =>
    have i : x ∈ leaves (C.read x).term := by
      rw [R5ZFullPairRank.atom c fix]; exact List.mem_cons_self
    obtain ⟨_,h⟩ := accepts.mp ⟨t,e⟩ _ i
    rw [k] at h;contradiction
end

variable {g : Heads.Forward} {j : Heads.Backward}

theorem missingY (e : g w = none) : Heads.fromY g original = none := by
  have dense : yFace.dense w = some w := by
    apply Heads.weak_model.law.identity _ source.fin.1
    change ∀ t ∈ weak.support w, _
    rw [source.support];simp
  have bad : Heads.letterY g w [] = none :=
    letter_none (A:=Site.ySite) (D:=Site.bSite) (G:=bFace) source.tree dense e []
  unfold Heads.fromY checkY
  split
  · exact atom_none Codec.words_ok weak_step source.fixed source.blocks source.support bad _
  rfl

theorem missingB (e : j H = none) : towardY (Heads.letterB j) B₀ = none := by
  have dense : bFace.dense H = some H := by
    apply Heads.ordinary_model.law.identity _ target.real
    change ∀ t ∈ ordinary.support H, _
    rw [target.support];simp
  have bad : Heads.letterB j H [] = none :=
    letter_none (d:=H) (A:=Site.bSite) (D:=Site.ySite) (G:=yFace) target.tree dense e []
  exact atom_none Codec.forests_ok ordinary_step target.fixed target.blocks target.support bad _

theorem unread {X Z : Type} {A : LiftRun X} {D : LiftRun Z} {P : Machine X Z} {x : X}
    (s : A.stable x = true) (e : P.read x = none) (n : ℕ) : run A D P n x = none := by
  cases n with
  | zero => rfl
  | succ n =>
    change step A D P (run A D P n) x = none
    rw [step,LiftRun.step,if_pos s,R5ZTipDepth.resolve,e];rfl

theorem oldY (n : ℕ) : LiftRun.Tower.toOrdinary n original = none :=
  missingY (g:=run yRun bRun R5ZTowerTerm.YMachine n) (unread source.stable LiftRun.Self.nextY n)

theorem oldB (n : ℕ) : LiftRun.Tower.toWeak n B₀ = none := by
  let r := run bRun yRun R5ZTowerTerm.BMachine n
  have k : towardY (Heads.letterB r) B₀ = none := missingB (unread target.stable LiftRun.Self.nextB n)
  change checkBT _ (Heads.letterB r) B₀ = none
  rw [checkBT,k];rfl

/-- 零预算对同一对词还没有读出。 -/
theorem zero : LiftRun.Self.toOrdinary 0 original = none ∧ LiftRun.Self.toWeak 0 B₀ = none := by
  refine ⟨missingY (g:=run yRun bRun YMachine 0) rfl,?_⟩
  let r := run bRun yRun BMachine 0
  have k : towardY (Heads.letterB r) B₀ = none := missingB rfl
  change checkBT _ (Heads.letterB r) B₀ = none
  rw [checkBT,k];rfl

open R5ZTipStruct (Ext)

theorem native : Fixed Y original ∧ Fixed B B₀ ∧ R5ZSupportBT.Native B₀ :=
  ⟨source.fixed,target.fixed,R5ZSelfPassBT.native⟩

theorem strict (n : ℕ) :
    Ext (LiftRun.Tower.toOrdinary (n+1)) (LiftRun.Self.toOrdinary (n+1)) ∧
    Ext (LiftRun.Tower.toWeak (n+1)) (LiftRun.Self.toWeak (n+1)) ∧
    LiftRun.Self.toOrdinary (n+1) original = some B₀ ∧ LiftRun.Self.toWeak (n+1) B₀ = some original ∧
    ∀ m, LiftRun.Tower.toOrdinary m original = none ∧ LiftRun.Tower.toWeak m B₀ = none :=
  ⟨(LiftRun.Self.retains _).1,(LiftRun.Self.retains _).2,(LiftRun.Self.both n).1,
    (LiftRun.Self.both n).2,fun m => ⟨oldY m,oldB m⟩⟩

theorem retains : Ext R5ZTowerTerm.decideY decideY ∧ Ext R5ZTowerTerm.decideBT decideBT := by
  constructor
  · intro x y h
    obtain ⟨n,e⟩ := R5ZTowerTerm.decideY_graph.mp h
    exact decideY_graph.mpr ⟨n,(LiftRun.Self.retains n).1 _ _ e⟩
  intro y x h
  obtain ⟨t,n,e⟩ := R5ZTowerTerm.decideBT_graph.mp h
  exact decideBT_graph.mpr ⟨t,n,(LiftRun.Self.retains n).2 _ _ e⟩

theorem witness : decideY original = some B₀ ∧ decideBT B₀ = some original ∧
    R5ZTowerTerm.decideY original = none ∧ R5ZTowerTerm.decideBT B₀ = none := by
  obtain ⟨f,g⟩ := LiftRun.Self.both 0
  refine ⟨decideY_graph.mpr ⟨1,f⟩,decideBT_graph.mpr ⟨native.2.2,1,g⟩,?_,
    R5ZTowerTerm.decideBT_reject.mpr (.inr oldB)⟩
  exact oldY _
end R5ZSelfTerm
