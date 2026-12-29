import R5HighBodyHistory

/-! 全部模型、时刻和行号共用的纯签发测试。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5HighBody
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef
open OneY.PairPTO.ACA.Second R5HighAux.Old
open HullCatalog (tag0 tag1 tag2 tag3 Action Edge)
variable {X : Base → Type} {Γ : Ctx X} {a : Arr X Ord} {t z : Var X}

theorem tag0_graph (Γ : Ctx X) : Value Γ (fun B _ => tag0 B.H) := zero_graph _
theorem tag1_graph (Γ : Ctx X) : Value Γ (fun B _ => tag1 B.H) := next_graph (tag0_graph _)
theorem tag2_graph (Γ : Ctx X) : Value Γ (fun B _ => tag2 B.H) := next_graph (tag1_graph _)
theorem tag3_graph (Γ : Ctx X) : Value Γ (fun B _ => tag3 B.H) := next_graph (tag2_graph _)

theorem action_def (l : Term Γ t) (r : Term Γ (fun B y => obj B.H (a B y))) (s : Term Γ z) :
    Def Γ (fun B y => Action B.H (t B y) (a B y) (z B y)) := by
  unfold Action
  refine Def.or ?_ (Def.or ?_ (Def.or ?_ ?_))
  · refine Def.exOrd ?_
    intro Y Δ π m i u
    exact (combine_eq (w:=i) (u:=fun B x => a B (π B x)) (tag0_graph _) u.graph (m r).graph).and
      (Def.eq u (m s))
  · refine Def.exOrd ?_
    intro Y Δ π m i u
    refine Def.exOrd ?_
    intro Z Θ ρ n j v
    refine Def.exObj ?_
    intro W Λ τ o _ p
    refine Def.exObj ?_
    intro S Ω μ h _ q
    let b := o.trans h
    let c := n.trans b
    let d := m.trans c
    have ij := combine_graph (v:=fun B x => i B (ρ B (τ B (μ B x))))
      (w:=fun B x => j B (τ B (μ B x))) (c u).graph (b v).graph
    exact (combine_eq (u:=fun B x => a B (π B (ρ B (τ B (μ B x)))))
      (tag1_graph _) ij (d r).graph).and ((Def.entry (d l) (c u) (h p)).and
        ((Def.entry (d l) (b v) q).and (Def.pair (d s) (h p) q)))
  · refine Def.exOrd ?_
    intro Y Δ π m i u
    refine Def.exOrd ?_
    intro Z Θ ρ n j v
    refine Def.exObj ?_
    intro W Λ τ o _ p
    refine Def.exObj ?_
    intro S Ω μ h _ q
    let b := o.trans h
    let c := n.trans b
    let d := m.trans c
    have ij := combine_graph (v:=fun B x => i B (ρ B (τ B (μ B x))))
      (w:=fun B x => j B (τ B (μ B x))) (c u).graph (b v).graph
    exact (combine_eq (u:=fun B x => a B (π B (ρ B (τ B (μ B x)))))
      (tag2_graph _) ij (d r).graph).and ((Def.entry (d l) (c u) (h p)).and
        ((Def.entry (d l) (b v) q).and (add_def (h p) q (d s))))
  · refine Def.exOrd ?_
    intro R Ξ φ f w k
    refine Def.exOrd ?_
    intro Y Δ π m i u
    refine Def.exOrd ?_
    intro Z Θ ρ n j v
    refine Def.exObj ?_
    intro W Λ τ o _ p
    refine Def.exObj ?_
    intro S Ω μ h _ q
    let b := o.trans h
    let c := n.trans b
    let d := m.trans c
    let e := f.trans d
    let wx := fun B x => w B (π B (ρ B (τ B (μ B x))))
    have ij := combine_graph (v:=fun B x => i B (ρ B (τ B (μ B x))))
      (w:=fun B x => j B (τ B (μ B x))) (c u).graph (b v).graph
    exact (combine_eq (u:=fun B x => a B (φ B (π B (ρ B (τ B (μ B x)))))) (tag3_graph _)
      (combine_graph (v:=wx) (d k).graph ij) (e r).graph).and
      ((Def.entry (e l) (c u) (h p)).and ((Def.entry (e l) (b v) q).and
        (describes_def (i:=wx) (d k) (h p) q (e s))))

theorem good_def (l : Term Γ t) : Def Γ (fun B y => HullCatalog.Good B.H (t B y)) := by
  have d : Def Γ (fun B y => ∃ b, ¬∀ x, Edge (t B y) b x → Action B.H (t B y) b x) := by
    refine Def.exOrd ?_
    intro Y Δ π m b w
    refine Def.neg (Def.allObj ?_)
    intro Z Θ ρ n _ h
    exact (Def.entry ((m.trans n) l) (n w) h).imp
      (action_def (a:=fun B x => b B (ρ B x)) ((m.trans n) l) (n w) h)
  exact d.neg.congr fun B x => by rw [not_exists]; simp only [not_not,HullCatalog.Good]

theorem catalog_def (l : Term Γ (fun B y => ordObj B (a B y))) (s : Term Γ z) :
    Def Γ (fun B y => HullCatalog.Value B.H (a B y) (z B y)) := by
  refine Def.exObj ?_
  intro Y Δ π m _ h
  exact (good_def h).and (Def.entry h (m l) (m s))

theorem issued_def (l : Term Γ (fun B y => ordObj B (a B y))) (s : Term Γ z) :
    Def Γ (fun B y => R5WDescent.Issued B.H (a B y) (z B y)) := by
  refine Def.exOrd ?_
  intro Y Δ π m c v
  refine Def.exOrd ?_
  intro Z Θ ρ n b w
  let k := m.trans n
  exact (catalog_def (a:=fun B x => c B (ρ B x)) (n v) (k s)).and
    (combine_eq (v:=fun B x => c B (ρ B x)) (w:=b) (u:=fun B x => a B (π B (ρ B x)))
      (n v).graph w.graph (k l).graph)

theorem issue_slots : Def (Set.range slot) (fun B v =>
    ∃ a, ordObj B a = v 0 ∧ R5WDescent.Issued B.H a (v 1)) := by
  refine Def.exOrd ?_
  intro Y Δ π m a h
  exact (Def.eq h (m (slot_term 0))).and (issued_def (a:=a) h (m (slot_term 1)))

variable {K r : ℕ} {B : Base}
noncomputable def issued : Code K r := (pureCode K r issue_slots).choose

theorem issued_eval (J : Oracle K r B) (v : Env B) (a : O B.H) (g : Obj B) :
    issued.eval J (Hist.cons (ordObj B a) (Hist.cons g v)) ↔ R5WDescent.Issued B.H a g := by
  rw [issued,(pureCode K r issue_slots).choose_spec]
  simp only [Hist.cons,ordObj,(obj_inj B.H).eq_iff,exists_eq_left]

end R5HighBody
