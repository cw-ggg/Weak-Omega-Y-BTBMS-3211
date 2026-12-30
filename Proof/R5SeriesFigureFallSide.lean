import R5SeriesFigureFallForms

/-! 用同一接口读回当前上界、单出口内部指标及其后的指数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Series.Figure.Gate.Fall
open R5Translator (EqualRank)
open BTBMS (Forest)
open R5Series.Figure.Gate.Zero (Fits Form)
variable {K j r a m n : ℕ} {p q s t : Data} {δ : Bool}

structure Side (α : Type) extends Zero.Side α where
  after : Bool → α → α
  agree : ∀ {K p q}, Index K p → Index K q → key p = key q → p = q
  tier_eq : ∀ {K p}, Outer K p → tier (key p) = K
  read_at : ∀ {j p s t}, Read j p s t → index (key t) = j ∧ head (key t) = p ∧ body (key t) = body (key s)
  wider : ∀ p, size (key p) < size (key (four p))
  shrink : ∀ {K j r p s q δ}, Mark K j r p s → Index K q → q.2 < (four s).2 →
    size (key s) < size (key (project δ s q)) ∧ (δ = true → size (key q) < size (key (project δ s q)))
  read_back : ∀ {K j r p s q δ}, Mark K j r p s → Index K q → q.2 < (four s).2 →
    after δ (key (project δ s q)) = key q

namespace Side

def weak : Side (List ℕ) where
  toSide := Zero.Side.weak
  after δ y := if δ then undoY (spanY y) y else unY (spanY y) y
  agree b d e := Prod.ext e ((b.equal d).mp e)
  tier_eq m := m.tier.1
  read_at w := ⟨w.left,w.first,by have h := congrArg Prod.fst w.body_eq;exact h⟩
  wider p := by change p.1.length < (p.1 ++ [4]).length;simp
  shrink b d h := ⟨(project_sizes _ b d h).1,(project_sizes _ b d h).2.2.1⟩
  read_back := by
    intro K j r p s q δ b d h
    have e := congrArg Prod.fst (restore_project δ b d h)
    cases δ <;> exact e

def ordinary : Side Forest where
  toSide := Zero.Side.ordinary
  after _ x := pullB (spanB x) 0 x
  agree b d e := Prod.ext ((b.equal d).mpr e) e
  tier_eq m := m.tier.2
  read_at w := ⟨w.right,w.second,by have h := congrArg Prod.snd w.body_eq;exact h⟩
  wider p := by change p.2.cols.length < (four p).2.cols.length;simp [four,BTBMS.Tree.cols]
  shrink := by
    intro K j r p s q δ b d h
    obtain ⟨_,v,_,t⟩ := project_sizes δ b d h
    have l := d.positive
    rw [Nest.Floor.wide,Nest.Floor.wide,Nest.Floor.wide] at v
    rw [Nest.Floor.wide,Nest.Floor.wide] at t
    rw [Nest.Floor.wide] at l
    exact ⟨by change s.2.cols.length < (project δ s q).2.cols.length;omega,fun _ => t⟩
  read_back := by
    intro K j r p s q δ b d h
    have e := congrArg Prod.snd (restore_project δ b d h)
    cases δ <;> exact e

variable {α : Type} {v : Side α} {f : α → Option Data} {y : α}

theorem load (v : Side α) (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (z : Read j p (pack j r p q) t) :
    v.index (v.key t) = j ∧ v.head (v.key t) = p ∧ v.body (v.key t) = v.key q ∧
      v.size (v.key (pack j r p q)) = j+v.size (v.key q) := by
  obtain ⟨i,b,e⟩ := v.read_at z
  obtain ⟨_,_,x,m⟩ := v.read a g d.short.1 l
  exact ⟨i,b,e.trans x,m⟩

end Side
end R5Series.Figure.Gate.Fall
