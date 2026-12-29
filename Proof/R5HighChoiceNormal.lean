import R5HighChoiceSpec

/-! 保留两条数字母列，把其余码改为旧目录中最早编号加在 ω 之后。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
namespace R5HighChoice
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WInternal HeadClock R4Forest R5WDescent R5WPool R5WBlocks R5WBranches R5HighUp R5HighPay
open HeadClock.OldDef (Base Obj)
open _root_.OmegaY.PTO.Gap.Thin.Canonical BoundedDef HullTriangle
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B}

def Earliest (q : Ranking B.H) := ∀ x, HullCatalog.Value B.H (q.code x) x ∧
  ∀ a, a < q.code x → ¬HullCatalog.Value B.H a x

/-- 在目录选择时保留最小性结论。 -/
theorem catalogue (b : Ready B) : ∃ q : Ranking B.H, Earliest (B:=B) q := by
  let H := B.H
  have catalog (r : Old B.V) : Def B.V {mark} (fun a => HullCatalog.Value H a r) :=
    HullCatalog.value_def (i := id) (z := fun _ => r) (.inl rfl) (Term.const r.val)
  choose c good low using fun r => least_ord (catalog r) (HullCatalog.all_covered H b.vl r)
  have inj : Injective c := by
    intro x y e
    exact HullCatalog.value_unique (good x) (e.symm ▸ good y)
  let Γ := up {old (V := B.V)} (mark (H := H))
  have t : Term {BoundedDef.old} (old (V := B.V)) := .inl rfl
  have u : Def B.V Γ (fun z => HullCatalog.Value H z.2 z.1) :=
    HullCatalog.value_def (Term.snd _ _) (t.fst _)
  have q : Def B.V Γ (fun z => ∀ a, a < z.2 → ¬ HullCatalog.Value H a z.1) := by
    refine allOrd ?_
    intro Y Δ π m a w
    exact (lt_mark (x := a) (y := fun y => (π y).2) w (m.term (Term.snd _ _))).imp
      (HullCatalog.value_def (i := a) (z := fun y => (π y).1) w (m.term (t.fst _))).neg
  have r : Eval B.V {BoundedDef.old} mark c := by
    refine (u.and q).congr ?_
    rintro ⟨x,a⟩
    dsimp only
    exact ⟨fun ⟨v,l⟩ => le_antisymm (le_of_not_gt fun lt => low x a lt v)
      (le_of_not_gt fun lt => l _ lt (good x)),by rintro rfl; exact ⟨good x,low x⟩⟩
  exact ⟨⟨c,c,r,r,inj⟩,fun x => ⟨good x,low x⟩⟩

local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)]

def Normal (e : Entry B.H K n z) := ∃ q : Ranking B.H, Earliest (B:=B) q ∧
  e.X.r.code = patch B.H id (high q)

/-- 闭池和同层一空请求中的每个可比较项均是数字。 -/
theorem normalize (b : Ready B) (e : Entry B.H K n z) :
    ∃ e' : Entry B.H K n z, Normal (B:=B) e' ∧ e'.X.u = e.X.u ∧ e'.X.v = e.X.v ∧ e'.d = e.d := by
  obtain ⟨q,hq⟩ := catalogue b
  let X := e.X
  let p : Ranking B.H := ⟨X.r.size,patch B.H id (high q),X.r.sizeDef,
    patch_eval (run_graph e.R X.names Raw.PR.id) (high_eval q),patch_injective q⟩
  have cost : R5WCrossSize.Priced e.R B.H p := fun i => ⟨(X.cost i).1,patch_at id (high q) i⟩
  have same (x) (h : ∃ i, x = numeral B.H i) : p.rank x = X.r.rank x := by
    obtain ⟨i,rfl⟩ := h
    unfold Ranking.rank
    rw [(cost i).2,(X.cost i).2]
  obtain ⟨I⟩ := R5WCrossSize.rerank e.R X.names cost X.input
  letI := numBot (H:=B.H) X.h
  have closed : Best (pool e.R e.d B.H X.key p) X.F p.rank () X.u := by
    have r (x) (h : member B.H e.R e.d x) : p.rank x = X.r.rank x := by
      obtain ⟨_,i,_,_,s⟩ := h
      exact same x ⟨i,s⟩
    refine ⟨X.closed.valid,?_⟩
    intro i x h l
    have m : member B.H e.R e.d x := by
      obtain ⟨v,w,rfl⟩ := h
      exact (w.2.1 _).1
    rw [r _ (X.mem i),r _ m]
    exact X.closed.min i x h l
  have first : Best (R5WMixed.fibre e.R B.H X.u X.front p) X.F p.rank ↑(zero B.H) X.v := by
    have r (x) (h : (R5WMixed.fibre e.R B.H X.u X.front p).member x) : p.rank x = X.r.rank x := by
      obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h.resolve_right id
      exact same _ ⟨_,rfl⟩
    refine ⟨X.first.valid,?_⟩
    intro i x h l
    have m : (R5WMixed.fibre e.R B.H X.u X.front p).member x := by
      obtain ⟨v,w,rfl⟩ := h
      exact (w.2.1 _).1
    rw [r _ (X.first.valid.2.1 i).1,r _ m]
    exact X.first.min i x h l
  let Y := { X with r := p, cost := cost, input := I, closed := closed, first := first, graph := X.graph }
  exact ⟨{ e with X := Y },⟨q,hq,rfl⟩,rfl,rfl,rfl⟩

omit [Zero (Num B.V)] in
theorem fromCuts (P : R5HighAux.Old.Tables K (n+6))
    (run : ∀ x : Case P, letI := numOrder x.B.H
      ∀ [Zero (Num x.B.V)] (e : Entry x.B.H K n x.z), Normal (B:=x.B) e → e.opening.Continues (n+1) K) :
    R5TriProbe.R (R5TriProbe.child (K+1) n) < rho (child (root (K+2)) (2*n+60)) := by
  by_contra h
  obtain ⟨x,o,e,_,_⟩ := uncontinued P h
  letI := numOrder x.B.H
  letI := o
  obtain ⟨e',he',_⟩ := normalize x.ready e
  exact e'.opening.good x.ready.fuse (run x e' he') e'.bad

end
end R5HighChoice
