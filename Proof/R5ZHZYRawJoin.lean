import R5ZHZYRawFields
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace R5ZHZYRaw
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5ZHZYCore
open OneY.PairPTO.ACA Second Bare.Endpoint R5WDescent R5WChoose
open R5HighFuse (Tables Vec)
open R5ZHZYScan
noncomputable section
variable {U Y I : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n m : ℕ}
  {s : Y → Vec V n} {T : Y → Tables V 1 1} {k b : ℕ} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {d : Num V → Num V} {u : Num V → Old V} {X : Input H R d u (k+1) b}
  (D : Clock X)

abbrev now (D : Clock X) : Trial X D → Vec V 1 := fun t _ => D.name t.e
abbrev Earlier (D : Clock X) := Free H (push (now D)) (Trial.S ∘ Prod.fst)
  (fun t => ∃ e, e < t.1.e ∧ D.name e = t.2)
abbrev Cursor (D : Clock X) := Value H (push (now D)) (Trial.S ∘ Prod.fst)
  (cursor X (Trial.e ∘ Prod.fst) Prod.snd)

theorem source (p : Earlier D) : Free H (push (now D)) (Trial.S ∘ Prod.fst)
    (fun t => t.1.e = X.plan.first → (X.plan.raw t.1.e).member t.2) := by
  have f : Free H (now D) Trial.S (fun t => t.e = X.plan.first) := by
    apply (Free.ex (D:=fun t z => ∃ e, e < t.e ∧ D.name e = z) p).neg.congr
    intro t
    constructor
    · exact fun h => le_antisymm (le_of_not_gt fun l => h ⟨_,_,l,rfl⟩) (X.plan.bottom _)
    rintro h ⟨_,e,l,_⟩
    exact l.not_ge (h ▸ X.plan.bottom e)
  exact (f.sub ((Copy.refl _).up id)).imp (stock X (.here _))

theorem join (ev : Local.Eval H {Local.old} mark X.p.code) (p : Earlier D) (c : Cursor D) :
    ∃ z, RawData D z := by
  let h := now D
  let L := tagOf H
  let o := obj H
  have v := ((Copy.refl h).up id).up id
  have a := ((Copy.refl h).up L).up id
  have l := label (X:=X) (e:=Trial.e ∘ Prod.fst ∘ Prod.fst) (.here _)
    (l:=Prod.snd ∘ Prod.fst) (Var.last h L).up (liftVal c (a.old (.here _)))
  have j := less (X:=X) (e:=Trial.e ∘ Prod.fst ∘ Prod.fst) (Var.here h).up (.here _)
    (liftVal c (v.old (Var.here h).up)) (liftVal c (v.old (.here _)))
  have r := rank X (T:=Trial.S ∘ Prod.fst ∘ Prod.fst) ev (Var.here h).up (.here _)
  have f := issue (T:=Trial.S ∘ Prod.fst ∘ Prod.fst) (a:=Prod.snd ∘ Prod.fst) (Var.last h o).up (.here _)
  have g := slots X (T:=Trial.S ∘ Prod.fst ∘ Prod.fst) (a:=Prod.snd ∘ Prod.fst) (.here _) (Var.last h o).up
  obtain ⟨z₂,h₂⟩ := source D p
  obtain ⟨z₁,h₁⟩ := p
  obtain ⟨z₃,h₃⟩ := l
  obtain ⟨z₄,h₄⟩ := j
  obtain ⟨z₅,h₅⟩ := r
  obtain ⟨z₆,h₆⟩ := f
  obtain ⟨z₇,h₇⟩ := g
  let pair := NameCode.pair H
  let z := pair (pair z₁ z₂) (pair (pair z₃ z₄) (pair z₅ (pair z₆ z₇)))
  let w := env D z
  have hz : Const w Trial.S z := varRead ⟨1,fun _ => rfl⟩
  have v₀ : Copy h w id := fun _ => ⟨0,fun _ => rfl⟩
  have v₁ := (v₀.up id).old (Var.here w)
  have v₂ := (v₁.up id).old (Var.here (push w))
  have v₃ := (((v₀.up L).more L (t:=Prod.snd) (Var.last w L)).up id).old (Var.here (extend w L))
  have v₄ := (((v₀.up o).more o (t:=Prod.snd) (Var.last w o)).up id).old (Var.here (extend w o))
  obtain ⟨a₁,a₂⟩ := split (split hz).1
  obtain ⟨a₃,a₄⟩ := split (split (split hz).2).1
  obtain ⟨a₅,b₆⟩ := split (split (split hz).2).2
  obtain ⟨a₆,a₇⟩ := split b₆
  have t₁ := (Copy.refl w).up id
  have t₂ := t₁.up id
  have t₃ := ((Copy.refl w).up L).up id
  have t₄ := ((Copy.refl w).up o).up id
  exact ⟨z,h₁ _ v₁ (pull a₁ t₁),h₂ _ v₁ (pull a₂ t₁),h₃ _ v₃ (pull a₃ t₃),
    h₄ _ v₂ (pull a₄ t₂),h₅ _ v₂ (pull a₅ t₂),h₆ _ v₄ (pull a₆ t₄),h₇ _ v₄ (pull a₇ t₄)⟩
end
end R5ZHZYRaw
