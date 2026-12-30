import R5SeriesFigureCycleForms

/-! 迭代次数及二次分解的双向读回接口。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Series.Figure.Gate.Cycle
open Fall (Mark Read four project)
open BTBMS (Forest)
variable {K j r m n : ℕ} {p q s t : Data} {δ : Bool}

structure Side (α : Type) extends old : Fall.Side α where
  stages : α → ℕ
  times : α → ℕ
  back : Bool → α → α
  stage : ∀ {j n m p s t}, Position j n m p s t → stages (key t) = n
  number : ∀ {j n m p s t}, Position j n m p s t → times (key t) = m
  size_row : ∀ s n m, size (key (point s n m)) = size (key s)+2*n+m
  size_crest : ∀ s, size (key (crest s)) = size (key s)+3
  smaller : ∀ {K j r p s q δ n m}, Mark K j r p s → Index K q → q.2 < (four (point s n m)).2 →
    size (key (point s n m)) < size (key (project δ (point s n m) q)) ∧
    (δ = true → size (key q) < size (key (project δ (point s n m) q)))
  recovered : ∀ {K j r p s q δ n m}, Mark K j r p s → Index K q → q.2 < (four (point s n m)).2 →
    back δ (key (project δ (point s n m) q)) = key q

namespace Side

def weak : Side (List ℕ) where
  old := Fall.Side.weak
  stages := stageY
  times := countY
  back := backY
  stage a := a.left_stage
  number a := a.left_count
  size_row := point_len
  size_crest s := by change (crest s).1.length = _;rw [crest_word,List.length_append];rfl
  smaller b d h := ⟨(sizes _ b d h).1,(sizes _ b d h).2.2.1⟩
  recovered := by
    intro K j r p s q δ n m b d h
    have e := congrArg Prod.fst (restore_project δ b d h);exact e

def ordinary : Side Forest where
  old := Fall.Side.ordinary
  stages := stageB
  times := countB
  back _ := backB
  stage a := a.right_stage
  number a := a.right_count
  size_row s n m := by
    have e := point_width s n m;rw [Nest.Floor.wide,Nest.Floor.wide] at e;exact e
  size_crest s := by change (crest s).2.cols.length = s.2.cols.length+3;simp [crest,top,Wave.peak,BTBMS.Tree.cols]
  smaller := by
    intro K j r p s q δ n m b d h
    obtain ⟨_,v,_,t⟩ := sizes δ b d h
    have l := d.positive
    rw [Nest.Floor.wide,Nest.Floor.wide,Nest.Floor.wide] at v
    rw [Nest.Floor.wide,Nest.Floor.wide] at t
    rw [Nest.Floor.wide] at l
    exact ⟨by change (point s n m).2.cols.length < (project δ (point s n m) q).2.cols.length;omega,fun _ => t⟩
  recovered := by
    intro K j r p s q δ n m b d h
    have e := congrArg Prod.snd (restore_project δ b d h);exact e

variable {α : Type}

theorem place (v : Side α) (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (z : Read j p (pack j r p q) t) :
    v.index (v.key t) = j ∧ v.head (v.key t) = p ∧ v.body (v.key t) = v.key q ∧
      v.size (v.key (pack j r p q)) = j+v.size (v.key q) := by
  obtain ⟨i,b,e⟩ := v.read_at z
  obtain ⟨_,_,x,h⟩ := v.read a g d.short.1 l
  exact ⟨i,b,e.trans x,h⟩

end Side
end R5Series.Figure.Gate.Cycle
