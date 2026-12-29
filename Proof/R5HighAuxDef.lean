import R5HighAuxSolution
import OneYTruth.Gap.ScriptClass

/-! 带两对对象实参的行表是 Aux 可定义关系。 -/
set_option autoImplicit false
namespace R5HighAux
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux Function
open SetTree (Obj Point Term elem)
variable {K r : ℕ} {N R O X : Type} {B : Frame K (r+1) 2 N R O}
  {A : SetTree.Arithmetic B.test B.sets} {Γ : Ctx N R O X}

theorem row_point (i : Fin r) {u : X → Lex (Keys K O)} {d : X → O} {p q : X → Point A}
    (l : ∀ i, Term Γ.ord (fun x => ofLex (u x) i)) (b : Term Γ.ord d)
    (a : SetTree.Visible (ground B Γ) p) (w : SetTree.Visible (ground B Γ) q) :
    Def B Γ (fun x => row B i (d x) (u x) (elem (p x)) (elem (q x))) := by
  obtain ⟨f,s,m⟩ := recover a.1
  obtain ⟨g,t,e⟩ := recover w.1
  let os (i : ℕ) := if h : i < K+1 then (fun x => ofLex (u x) ⟨i,h⟩) else d
  have h (i) : Term Γ.ord (os i) := by
    unfold os
    split
    · exact l _
    exact b
  let ns := init (fun x => (p x).root) (fun x => (q x).root)
  let rs := init f g
  have n (i) : Term Γ.num (ns i) := by unfold ns init; split <;> [exact a.2; exact w.2]
  have r (i) : Term Γ.real (rs i) := by unfold rs init; split <;> assumption
  refine ⟨query i,ns,rs,os,n,r,h,fun x => ?_⟩
  let v := env ns rs os x
  have k : represents B v 0 (p x) := ⟨congrArg Subtype.val (congrFun m x),rfl⟩
  have k' : represents B v 1 (q x) := ⟨congrArg Subtype.val (congrFun e x),rfl⟩
  have j : v.ord ∘ keys K = ofLex (u x) := by
    funext i
    simp only [v,env,comp_apply,keys,os,dif_pos i.isLt]
  have z : v.ord (K+1) = d x := by simp [v,env,os]
  rw [query_iff i k k',j,z,toLex_ofLex]

variable [LinearOrder O] [Nonempty N] [Nonempty O] [Nonempty R]
  {S : Signature K (r+1) 2} (h : Good B S)
include h in
theorem row_def (i : Fin r) {u : X → Lex (Keys K O)} {d : X → O} {p q : X → Obj A}
    (l : ∀ i, Term Γ.ord (fun x => ofLex (u x) i))
    (b : Term Γ.ord d) (a : Object Γ p) (w : Object Γ q) :
    Def B Γ (fun x => row B i (d x) (u x) (p x) (q x)) := by
  have f : Def B Γ (fun x => ∃ z, p x = z ∧ ∃ y, q x = y ∧ row B i (d x) (u x) z y) := by
    refine exPoint h ?_
    intro Y Δ π m z j
    refine (arithmetic h (a.test _ (m.ground B) z j)).and (exPoint h ?_)
    intro Z Θ σ t y k
    exact (arithmetic h (w.test _ ((m.trans t).ground B) y k)).and
      (row_point (u:=u ∘ π ∘ σ) i (fun i => (m.trans t).ord (l i))
        ((m.trans t).ord b) (j.comp (t.ground B)) k)
  exact f.congr fun _ => by simp

open Script (wrap wrap_def wrap_inj vecZ vecO everyDef)

theorem row_class (first : S.body 0 = Ranking.body K r 1) (d : O) (i : Fin r) :
    ∃ y : Tower.U B A, ∀ (u : Keys K (Obj A)) z p,
    Tower.mem (.inl (wrap u (SetTree.pair z p))) y ↔
      row B i d (toLex (Ranking.rank h first d ∘ u)) z p := by
  let rank := Ranking.rank (A:=A) h first d
  let P := fun w : Obj A => ∃ u : Keys K (Obj A), ∃ z p,
    wrap u (SetTree.pair z p) = w ∧ ∃ v : Keys K O, (∀ i, rank (u i) = v i) ∧
      row B i d (toLex v) z p
  have f : Class (B:=B) P := by
    intro X Γ w a
    unfold P comp
    apply vecZ h
    intro Y Δ π t u b
    apply exObj h
    intro Z Θ σ l z c
    apply exObj h
    intro W Ξ α s p g
    have j := wrap_def (v:=u ∘ σ ∘ α) (fun i => (b i).comp ((l.trans s).ground B))
      ((c.comp (s.ground B)).pair g)
    refine (arithmetic h (j.eq (a.comp ((t.trans (l.trans s)).ground B)))).and ?_
    apply vecO
    intro T Φ τ m v e
    refine Def.and (everyDef ?_) (row_def (u:=fun x => toLex (v x)) h i e (Term.const d)
      (c.comp ((s.trans m).ground B)) (g.comp (m.ground B)))
    intro j
    exact Ranking.graph h first ((b j).comp ((l.trans (s.trans m)).ground B)) (e j) (Term.const d)
  obtain ⟨y,g⟩ := Tower.classObj f
  refine ⟨y,fun u z p => (g _).trans ?_⟩
  constructor
  · rintro ⟨w,⟨s,t,q,a,v,e,r⟩,b⟩
    obtain ⟨rfl,l⟩ := wrap_inj (a.trans (Sum.inl.inj b).symm)
    obtain ⟨rfl,rfl⟩ := SetTree.Build.pair_split l
    have eq : rank ∘ s = v := funext e
    rwa [← eq] at r
  intro r
  exact ⟨_,⟨u,z,p,rfl,rank ∘ u,fun _ => rfl,r⟩,rfl⟩

#print axioms row_def
#print axioms row_class
end R5HighAux
