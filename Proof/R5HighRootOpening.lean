import R5HighRootColumn

/-! 从预先给定的单名成员与比较式生成第一表。首切只要求这三项式的正确性。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5HighRoot.Search
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighBody R5HighCuts R5WDescent R5WChoose R4Forest
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B} {L : Type} [LinearOrder L]
  [LinearOrder (Num B.V)] [Zero (Num B.V)] {R : RawModel (Tests B.V)} {m : ℕ}
  {D : R5WCode.Decoder m} {d : Num B.V → Num B.V} {A : Raw (Tests B.V)}
  {T : Obj B → Oracle K (n+6) B} {b : R5HighUp.Bodies K n}
  (p : Search K 1) (X : Request R B.H D d A) (k : R5WFreeze.Keys B.V L)
local infixr:67 " ::: " => Hist.cons

def query : Code K 1 := reindex p.hit (1 ::: 0 ::: (fun i => i+2))

def start : Code K 1 := R5HighRoot.start p.query

def Agrees (z : Obj B) : Prop := ∀ u, p.Valid (Syntax.empty K B)
  (ordObj B u ::: R5HighBody.base (bottom K B) z) X.inputs (X.raw k) ↑u

variable {p X k} (q : p.Agrees X k z) (w : R5HighUp.Ready B)
  (st : R5HighAux.Old.Stored B T) (sol : Solves b.tables z (T z)) (eq : b.start = p.start)
include q

theorem Agrees.hits : Hits X k p.query z := root_hits X k p z q

include sol eq in
theorem Agrees.row (x : Obj B) : T z 0 (bottom K B) x ↔
    (∃ u, flag B u = x ∧ (X.slice k).kept u) ∨ (∃ y, chosen B y = x ∧ (X.slice k).selected y) :=
  R5HighRoot.row X k _ eq sol q.hits x

include w st sol

theorem Agrees.selected :
    let F := X.raw k
    let P := X.inputs
    let f := X.slice k
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    ∀ x, f.selected x → F.selected P.D x := by
  intro F P f
  have read := q
  letI := numOrder B.H
  letI := numBot (H:=B.H) P.h
  intro x hit
  have one (a : O B.H) (t : P.hit F ↑a x) : F.selected P.D x := by
    obtain ⟨v,c,_⟩ := hit_bad P.h P.p F ↑a x P.D t
    obtain ⟨y,best,_,seen⟩ := column w st sol (read a) ⟨v,c⟩
    obtain ⟨i,e⟩ := (seen x).mp t
    rw [← e]
    exact best.selected P.p.sizeFirst i
  exact hit.elim (one _) fun ⟨_,_,t⟩ => one _ t

include eq in
theorem Agrees.zeroColumn {I J : Type} [LinearOrder I] [LinearOrder J]
    {ord : R5WKeys.TextOrder R B.H I} {s : R5WKeys.Parts B.H I J}
    (ch : R5WKeys.Checked R D) (cp : R5WKeys.Complete R ord s) (rd : R5WKeys.Reads R s k) :
    let F := X.raw k
    let P := X.inputs
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    ∃ v, Best F P.D P.p.rank ↑(zero B.H) v ∧
      ∀ x, T z 0 (bottom K B) (chosen B x) ∧ F.name x = ↑(zero B.H) ↔ ∃ i, v i = x := by
  obtain ⟨v,best,_,seen⟩ := column w st sol (q (zero B.H)) (X.candidate k ch cp rd)
  refine ⟨v,best,fun x => ?_⟩
  rw [members X k _ eq sol q.hits,← seen]
  constructor
  · rintro ⟨h|⟨u,keep,t⟩,e⟩
    · exact h
    obtain rfl : u = zero B.H := WithBot.coe_injective ((X.inputs.name t).symm.trans e)
    exact t
  intro t
  exact ⟨.inl t,X.inputs.name t⟩

/- 当同一正名的末切母列严格下降，物理读回只需给出逐项和逐对的 Body 字段。 -/
include eq in
theorem Agrees.retained {a : O B.H} {g : Obj B} {y : Num B.V → Obj B}
    (issue : Issued B.H a g) (rep : Represents B.H g y)
    (hold : T z 0 (bottom K B) (flag B a)) (last : Fibre B.H L (O B.H)) :
    let F := X.raw k
    let P := X.inputs
    let C := R5WBlocks.pool R d B.H X.key X.r
    let f := X.slice k
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    ((∀ x, f.selected x → F.selected P.D x) →
      Nonempty (R5WRead.Body P.D F last C P.slots a (fun x => ∃ i, At B.H g i x))) →
    StrictAnti (last.key ∘ y) → ∃ v, Best F P.D P.p.rank ↑a v ∧
      ∀ i, T z 0 (bottom K B) (chosen B (v i)) := by
  have facts := (mother X k _ eq sol q.hits issue rep).mp hold
  have keep := (flags X k _ eq sol q.hits a).mp hold
  have optimal := q.selected w st sol
  have read := q a
  have marked := members X k _ eq sol q.hits
  intro F P C f
  letI := numOrder B.H
  letI := numBot (H:=B.H) P.h
  intro body desc
  obtain ⟨data⟩ := body optimal
  obtain ⟨v,can,_⟩ := R5WRead.readback w.names P.h issue rep
    (ok:=fun x => ∃ i, At B.H g i x) (fun i => ⟨i,(rep.2 i _).mpr rfl⟩)
    (fun i => (facts.2 i).2.2) P.D P.adm data desc
  obtain ⟨u,best,_,seen⟩ := column w st sol read ⟨v,can⟩
  exact ⟨u,best,fun i => (marked _).mpr (.inr ⟨a,keep,(seen _).mpr ⟨i,rfl⟩⟩)⟩
end
end R5HighRoot.Search
