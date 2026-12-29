import R5HighEmbed
import R5HighAuxMask

/-! 末位宽二映射的纯旧部一阶定义，不依赖模型或表。 -/
set_option autoImplicit false
namespace R5HighEmbed
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef
open Aux (Keys)
open R5HighAux.Old (Time digits)
open Function
variable {X : Base → Type} {Γ : Ctx X} {v : Arr X Ord} {K : ℕ}

theorem bit_graph (Γ : Ctx X) (b : Bool) : Value Γ (fun B _ => bit B b) := by
  cases b
  · exact zero_graph Γ
  exact next_graph (v:=fun B _ => zero B.H) (zero_graph Γ)

theorem width_graph (Γ : Ctx X) : Value Γ (fun B _ => width B) :=
  next_graph (bit_graph Γ true)

theorem cut_graph (b : Bool) (a : Value Γ v) :
    Value Γ (fun B x => cut B (v B x) b) := by
  let T (B : Base) (x : X B) := (stripSize B.H (width B) (v B x) (bit B b)
    (bit_lt B b)).choose_spec.choose
  have t (B : Base) (x : X B) :
      Strip B.H (width B) (v B x) (bit B b) (T B x) ∧
      PairLex.Size (part B.V) (T B x) (obj B.H (cut B (v B x) b)) :=
    (stripSize B.H (width B) (v B x) (bit B b) (bit_lt B b)).choose_spec.choose_spec
  refine size_graph (f:=T) ?_ (fun B x => (t _ _).1.pairs B.H) (fun B x => (t _ _).2)
  apply set_graph
  have d : Def (up Γ) (fun B z => ∃ i j, Graph.Pair (part B.V) z.2 (obj B.H i) (obj B.H j) ∧
      j < width B ∧ (i < v B z.1 ∨ i = v B z.1 ∧ j < bit B b)) := by
    apply Def.exOrd
    intro Y Δ π m i p
    apply Def.exOrd
    intro Z Θ ρ l j q
    have y := m.trans l
    have r := a.fst.comp y
    exact (Def.pair (y (Term.snd _)) (l p) q).and ((q.graph.mem (width_graph _)).and
      (((l p).graph.mem r).or ((((l p).graph.eq r).congr (fun B _ => (obj_inj B.H).eq_iff)).and
        (q.graph.mem (bit_graph _ b)))))
  exact d.congr fun B z => ((t B z.1).1 _).symm

theorem digit_graph {t : Arr X (Time K)} (b : Bool)
    (a : ∀ i, GraphOf Γ (fun B x => digits B (t B x) i)) (i : Fin (K+1)) :
    GraphOf Γ (fun B x => digits B (encode B K (toLex (t B x,b))) i) := by
  by_cases e : i = Fin.last K
  · subst i
    simp only [digits,comp_apply,last]
    exact cut_graph (v:=fun B x => ofLex (t B x) (Fin.last K)) b (a _)
  simp only [digits,comp_apply,beforeLast _ _ _ e]
  exact a i

def Graph (b : Bool) (B : Base) (u w : Keys K (Obj B)) :=
  ∃ t, digits B t = u ∧ digits B (encode B K (toLex (t,b))) = w

theorem graph_def (b : Bool) {u w : ∀ B, X B → Keys K (Obj B)}
    (h : ∀ i, Term Γ (fun B x => u B x i)) (l : ∀ i, Term Γ (fun B x => w B x i)) :
    Def Γ (fun B x => Graph b B (u B x) (w B x)) := by
  change Def Γ (fun B x => ∃ v : Keys K (Ord B), digits B (toLex v) = u B x ∧
    digits B (encode B K (toLex (toLex v,b))) = w B x)
  apply NameCode.existsVec
  intro Y Δ π m v a
  apply Def.and
  · refine (Def.finite (p:=fun i B y => ordObj B (v B y i) = u B (π B y) i)
      (fun i => Def.eq (a i) (m (h i)))).congr ?_
    exact fun _ _ => funext_iff.symm
  refine (Def.finite (p:=fun i B y => digits B (encode B K (toLex (toLex (v B y),b))) i =
      w B (π B y) i) (fun i => (digit_graph (t:=fun B y => toLex (v B y)) b
        (fun j => (a j).graph) i).eq (m (l i)).graph)).congr ?_
  exact fun _ _ => funext_iff.symm

theorem graph_bound {B : Base} {Y : Type} {Δ : Set (Y → B.U)} (b : Bool)
    {u w : Y → Keys K (Obj B)} (h : ∀ i, BoundedDef.Term Δ (fun y => (u y i).val))
    (l : ∀ i, BoundedDef.Term Δ (fun y => (w y i).val)) :
    BoundedDef.Def B.V Δ (fun y => Graph b B (u y) (w y)) := by
  let Z := fun B => Keys K (Obj B) × Keys K (Obj B)
  let Θ := NameCode.scope (X:=Z) B Δ (fun y => (u y,w y))
  exact NameCode.applyAt (graph_def (Γ:=Θ) b (u:=fun _ y => y.1) (w:=fun _ y => y.2) h l)
end R5HighEmbed
