import R5HighBodyRead

/-! 原申请名的序数对编码。三角形的大小用旧部序同构定义。 -/
set_option autoImplicit false
namespace R5HighBody
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef
open HullTriangle (Triangle rank measure combine)
variable {X : Base → Type} {Γ : Ctx X} {v w : Arr X Ord}

theorem rank_graph (a : Value Γ v) (b : Value Γ w) :
    Value Γ (fun B x => rank (v B x) (w B x)) := by
  let T (B : Base) (x : X B) := (measure (v B x) (w B x)).choose_spec.choose
  have t (B : Base) (x : X B) : Triangle B.H (v B x) (w B x) (T B x) ∧
      PairLex.Size (part B.V) (T B x) (obj B.H (rank (v B x) (w B x))) :=
    (measure (v B x) (w B x)).choose_spec.choose_spec
  refine size_graph (f:=T) ?_ (fun B x => (t _ _).1.pairs) (fun B x => (t _ _).2)
  apply set_graph
  have d : Def (up Γ) (fun B z => ∃ i j, Graph.Pair (part B.V) z.2 (obj B.H i) (obj B.H j) ∧
      j ≤ i ∧ (i < v B z.1 ∨ i = v B z.1 ∧ j < w B z.1)) := by
    apply Def.exOrd
    intro Y Δ π m i p
    apply Def.exOrd
    intro Z Θ ρ l j q
    have y := m.trans l
    have r := a.fst.comp y
    exact (Def.pair (y (Term.snd _)) (l p) q).and
      (((Def.mem (l p) q).neg.congr (fun B _ => (not_congr (lt_iff B.H _ _).symm).trans not_lt)).and
        (((l p).graph.mem r).or ((((l p).graph.eq r).congr (fun B _ => (obj_inj B.H).eq_iff)).and
          (q.graph.mem (b.fst.comp y)))))
  exact d.congr fun B z => ((t B z.1).1 _).symm

theorem combine_graph (a : Value Γ v) (b : Value Γ w) :
    Value Γ (fun B x => combine (v B x) (w B x)) := by
  have z : Value Γ (fun B _ => zero B.H) := zero_graph _
  have le : Def Γ (fun B x => w B x ≤ v B x) := (a.mem b).neg.congr fun B _ => (not_congr (lt_iff B.H _ _).symm).trans not_lt
  have l := rank_graph (next_graph (rank_graph a b)) z
  have r := rank_graph (next_graph (rank_graph b a)) (next_graph z)
  refine Def.congr ((le.fst.and l).or (le.neg.fst.and r)) ?_
  intro B x
  unfold combine HullTriangle.tag
  by_cases h : w B x.1 ≤ v B x.1 <;> simp [h]

theorem combine_eq {u : Arr X Ord} (a : Value Γ v) (b : Value Γ w) (c : Value Γ u) :
    Def Γ (fun B x => combine (v B x) (w B x) = u B x) :=
  ((combine_graph a b).eq c).congr fun B _ => (obj_inj B.H).eq_iff

end R5HighBody
