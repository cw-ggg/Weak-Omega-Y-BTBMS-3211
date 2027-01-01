import R5ZFrontLand

/-! 两个方向分别使用本侧的层数。 -/
namespace R5ZFrontLand
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun R5ZHeadWF R5ZFrontBound
open Named (Books)
open Weak (Word)
open BTBMS (Forest)
set_option maxHeartbeats 2200000

section
variable {X : Type} [LinearOrder X] {F : Face X} {A : LiftRun X} {P : X → Prop}
  {h : Option X} {b : Books X X} {w : List X}

theorem localize (p : PriorCalls A F h P b w) :
    PriorCalls A F h (fun x => J F h x ∧ P x) b w := by
  refine ⟨fun _ i => ⟨(p.raw _ i).1,p.raw _ i⟩,?_⟩
  intro r fresh x m
  obtain ⟨y,e,j,q⟩ := p.actual r fresh x m
  exact ⟨y,e,j,j,q⟩

/-- `Level` 母序的压紧等价。只对母序使用完整换名不变性。 -/
theorem level_dense {N : Names X} {S : X → Prop} (a : Rules A F N S) (n : ℕ)
    {x z : X} (v : F.Fin x) (e : F.dense x = some z) : A.Level F n x ↔ A.Level F n z := by
  have low := Reletter.indexed a.model.ready.toCorrect (a.model.law.valid _ v.1)
  refine ⟨fun h => a.inv n _ h _ low _ e ((R5ZFrontNames.finite_dense a.model v e).mp v),?_⟩
  intro l
  obtain ⟨r,t⟩ := fresh a.model (F.q.support x)
  have onz := R5ZTipDescent.change_on a.model
    (spread_mono a.model (a.model.law.valid _ v.1).order v.2 t) l.fin.2
  exact a.inv n _ l _ onz _ (dense_restore a.model v e t) v
end

/-- 若早层已取得初段配对，可直接给出两向局部自然性。落界本身不要求逆函数。 -/
theorem level_names {n m : ℕ} {P : Word → Prop} {Q : Forest → Prop}
    {f : Word → Option Forest} {g : Forest → Option Word}
    (pair : Frontier.Pair yFace bFace (yRun.Level yFace n) (bRun.Level bFace m) f g P Q) :
    NaturalOn yFace Y bFace B P f ∧ NaturalOn bFace B yFace Y Q g :=
  R5ZFrontNames.both rulesY.model rulesB.model wellY wellB (fun l => l.fin) (fun l => l.fin)
    (level_dense rulesY n) (level_dense rulesB m) pair

section
variable {U P : Word → Prop} {V Q : Forest → Prop} {f : Word → Option Forest}
  {h : Option Word} {k : Option Forest} {x : Word} {y : Forest}
  {b : Books Word Word} {w : List Word} {c : Books Forest Forest} {v : List Forest}

theorem landY (cut : Cut bRun bFace V k) (p : PriorCalls yRun yFace h P b w)
    (seg : Segment yFace bFace P Q f) (into : ∀ z, Q z → J bFace k z)
    (nat : NaturalOn yFace Y bFace B P f)
    (j : J yFace h x) (u : yRun.raise x = some (b,w))
    (e : yRun.transfer bRun f b w = some (c,v)) (real : bFace.real y)
    (l : bRun.raise y = some (c,v)) : J bFace k y ∧ Tracks yFace bFace x y :=
  land rulesY rulesB Site.weak_empty p seg into nat (fun _ i => cut.live i) j u e real l iffB

theorem levelY {n : ℕ} (src : Cut yRun yFace U h) (cut : Cut bRun bFace V k)
    (seg : Segment yFace bFace (fun z => J yFace h z ∧ yRun.Level yFace n z) Q f)
    (into : ∀ z, Q z → J bFace k z)
    (nat : NaturalOn yFace Y bFace B (fun z => J yFace h z ∧ yRun.Level yFace n z) f)
    (j : J yFace h x) (lev : yRun.Level yFace (n+1) x) (u : yRun.raise x = some (b,w))
    (e : yRun.transfer bRun f b w = some (c,v)) (real : bFace.real y)
    (l : bRun.raise y = some (c,v)) : J bFace k y ∧ Tracks yFace bFace x y := by
  have p := prior rulesY R5ZLiftJointY.renameTree (fun _ => List.not_lt_nil _)
    R5ZTipDescent.weak R5ZTipDepth.crownY src j lev u
  exact landY cut (localize p) seg into nat j u e real l
end

section
variable {U P : Forest → Prop} {V Q : Word → Prop} {f : Forest → Option Word}
  {h : Option Forest} {k : Option Word} {x : Forest} {y : Word}
  {b : Books Forest Forest} {w : List Forest} {c : Books Word Word} {v : List Word}

theorem landB (cut : Cut yRun yFace V k) (p : PriorCalls bRun bFace h P b w)
    (seg : Segment bFace yFace P Q f) (into : ∀ z, Q z → J yFace k z)
    (nat : NaturalOn bFace B yFace Y P f)
    (j : J bFace h x) (u : bRun.raise x = some (b,w))
    (e : bRun.transfer yRun f b w = some (c,v)) (real : yFace.real y)
    (l : yRun.raise y = some (c,v)) : J yFace k y ∧ Tracks bFace yFace x y :=
  land rulesB rulesY Site.ordinary_empty p seg into nat (fun _ i => cut.live i) j u e real l iffY

theorem levelB {n : ℕ} (src : Cut bRun bFace U h) (cut : Cut yRun yFace V k)
    (seg : Segment bFace yFace (fun z => J bFace h z ∧ bRun.Level bFace n z) Q f)
    (into : ∀ z, Q z → J yFace k z)
    (nat : NaturalOn bFace B yFace Y (fun z => J bFace h z ∧ bRun.Level bFace n z) f)
    (j : J bFace h x) (lev : bRun.Level bFace (n+1) x) (u : bRun.raise x = some (b,w))
    (e : bRun.transfer yRun f b w = some (c,v)) (real : yFace.real y)
    (l : yRun.raise y = some (c,v)) : J yFace k y ∧ Tracks bFace yFace x y := by
  have p := prior rulesB R5ZLiftJointBT.renameTree (fun _ => BTBMS.Closure.not_lt_empty_E5 _)
    R5ZTipDescent.ordinary R5ZTipDepth.crownB src j lev u
  exact landB cut (localize p) seg into nat j u e real l
end
end R5ZFrontLand
