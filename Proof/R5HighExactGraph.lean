import R5HighPriceEvents
import R5HighUpEntry

/-! 段图只在实字处有值。另验图的每一成员都是以数为首坐标的序偶。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5HighExact
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function
open R5HighBody R5HighAux.Old R5WPrices R5WGoodPart
noncomputable section
local infixr:67 " ::: " => Hist.cons
variable {B : Base} {K r : ℕ} {I : Oracle K r B} {v : Env B}

def clean : Code K r := allObj (implies (belongs 0 1) (someNum (.ex
  (pureCode K r (Def.pair (slot_term 2) (slot_term 1) (slot_term 0))).choose)))

theorem clean_eval : clean.eval I v ↔ Graph.Clean (part B.V) (v 0) (NatPlus.wObj B.H) := by
  have pair (w : Env B) :
      (pureCode K r (Def.pair (slot_term 2) (slot_term 1) (slot_term 0))).choose.eval I w ↔
      Graph.Pair (part B.V) (w 2) (w 1) (w 0) :=
    (pureCode K r (Def.pair (slot_term 2) (slot_term 1) (slot_term 0))).choose_spec I w
  simp only [clean,allObj_eval,implies_eval,belongs_eval,someNum_eval,ex_eval,pair,Hist.cons]
  constructor
  · intro h z hz
    obtain ⟨i,y,p⟩ := h z hz
    exact ⟨_,y,NatPlus.mem B.H i,p⟩
  intro h z hz
  obtain ⟨x,y,l,p⟩ := h z hz
  obtain ⟨i,rfl⟩ := NatPlus.numbers B.H x l
  exact ⟨i,y,p⟩

/-- 内层环境为 y,i,g,k,x，字母式只读 y,i,k,x。 -/
def graph (p : Code K r) : Code K r :=
  let q := reindex p (0 ::: 1 ::: (fun j => j+3))
  .both clean (allNum (allObj (.both (implies entry q) (implies q entry))))

variable {A J C : Type} [LinearOrder A] [LinearOrder J] [LinearOrder C]
  {P : R5WKeys.Parts B.H A J} {F : Alphabet A C}

theorem graph_iff (b : Letters P F) (w : Num B.V → WithBot C) (g : Obj B)
    {p : Code K r} (read : ∀ i y, p.eval I (y ::: num B i ::: v) ↔ Letter b (w i) y) :
    (graph p).eval I (g ::: v) ↔ Exact b w g := by
  simp only [graph,R5HighBody.both_eval,clean_eval,allNum_eval,allObj_eval,implies_eval,
    entry_eval,← iff_iff_implies_and_implies]
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun y => iff_congr Iff.rfl ?_)
  exact Iff.trans (use_eval _ _ (by funext t; rcases t with _|_|t <;> rfl)) (read i y)

end
end R5HighExact
