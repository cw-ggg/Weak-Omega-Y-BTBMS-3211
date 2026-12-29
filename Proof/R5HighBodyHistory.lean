import R5HighBodyRank

/-! 名册中旧层定义的三个测试，直接使用 Levels 的语法及真值引理。 -/
set_option autoImplicit false
namespace R5HighBody
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open HullCatalog (Run Describes Add)
variable {X : Base → Type} {Γ : Ctx X} {i : Arr X Ord} {c g b a d t f p y : Var X}

theorem history_def (l : Term Γ c) (r : Term Γ g) (q : Term Γ b) :
    Def Γ (fun B z => Levels.History.Runs (part B.V) (c B z) (g B z) (b B z)) := by
  refine ⟨_,Levels.Syntax.history_matrix Truth.checks,
    fun n => if n = 0 then c else if n = 1 then g else b,?_,fun B _ => Levels.history_real (Truth.checked _)⟩
  intro n _; dsimp only; split_ifs <;> assumption

theorem row_def (gl : Term Γ g) (il : Term Γ (fun B z => ordObj B (i B z)))
    (al : Term Γ a) (dl : Term Γ d) (tl : Term Γ t) :
    Def Γ (fun B z => Levels.Row (part B.V) (g B z) (ordObj B (i B z)) (a B z) (d B z) (t B z)) := by
  have m : Matrix false (Levels.atRow 3 4 5 6) := .exists' _ rfl (.both (.mem _ _)
    (.exists' _ rfl (.exists' _ rfl (.both (Pure.pair_matrix _ _ _)
      (.both (Pure.pair_matrix _ _ _) (Pure.pair_matrix _ _ _))))))
  refine ⟨_,m,fun n => if n = 1 then g else if n = 3 then (fun B z => ordObj B (i B z))
    else if n = 4 then a else if n = 5 then d else t,?_,fun _ _ => Levels.atRow_real 3 4 5 6⟩
  intro n _; dsimp only; split_ifs <;> assumption

theorem run_def (il : Term Γ (fun B z => ordObj B (i B z)))
    (al : Term Γ a) (dl : Term Γ d) (tl : Term Γ t) :
    Def Γ (fun B z => Run B.H (i B z) (a B z) (d B z) (t B z)) := by
  refine Def.exObj ?_
  intro Y Δ π m _ l
  refine Def.exObj ?_
  intro Z Θ ρ n _ r
  refine Def.exObj ?_
  intro W Λ μ o _ s
  let j := m.trans (n.trans o)
  exact (history_def ((n.trans o) l) (o r) s).and
    (row_def (i:=fun B x => i B (π B (ρ B (μ B x)))) (o r) (j il) (j al) (j dl) (j tl))

theorem defines_def (al : Term Γ a) (dl : Term Γ d) (tl : Term Γ t)
    (fl : Term Γ f) (pl : Term Γ p) (yl : Term Γ y) :
    Def Γ (fun B z => Levels.Defines (part B.V) (Truth.tests (part B.V))
      (a B z) (d B z) (t B z) (f B z) (p B z) (y B z)) := by
  have m : Matrix false (Levels.defines Truth.checks) :=
    Val.all_matrix _ (Val.iff_matrix (.mem _ _) (.both (.mem _ _) (.exists' _ rfl
      (.both (.mem _ _) (.both Truth.checks.changePure (Pure.entry_matrix _ _ _))))))
  refine ⟨_,m,fun n => if n = 8 then a else if n = 9 then d else if n = 10 then t
    else if n = 12 then f else if n = 13 then p else y,?_,fun _ _ => Levels.Reads.defines_real (Truth.checked _)⟩
  intro n _; dsimp only; split_ifs <;> assumption

theorem describes_def (il : Term Γ (fun B z => ordObj B (i B z)))
    (fl : Term Γ f) (pl : Term Γ p) (yl : Term Γ y) :
    Def Γ (fun B z => Describes B.H (i B z) (f B z) (p B z) (y B z)) := by
  refine Def.exObj ?_
  intro Y Δ π m _ l
  refine Def.exObj ?_
  intro Z Θ ρ n _ r
  refine Def.exObj ?_
  intro W Λ μ o _ s
  let j := m.trans (n.trans o)
  exact (run_def (i:=fun B x => i B (π B (ρ B (μ B x)))) (j il) ((n.trans o) l) (o r) s).and
    (defines_def ((n.trans o) l) (o r) s (j fl) (j pl) (j yl))

theorem add_def (al : Term Γ a) (bl : Term Γ b) (yl : Term Γ y) :
    Def Γ (fun B z => Add (part B.V) (a B z) (b B z) (y B z)) := by
  refine Def.allObj ?_
  intro Y Δ π m _ s
  exact (Def.mem s (m yl)).iff ((Def.mem s (m al)).or (Def.eq s (m bl)))

end R5HighBody
