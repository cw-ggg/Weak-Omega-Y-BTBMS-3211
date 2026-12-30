import R5SeriesFigureWaveForms

/-! 迭代次数及二次分解的双向读回接口。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Series.Figure.Gate.Wave
open Fall (Mark Read four project)
open BTBMS (Forest)
variable {K j r m n : ℕ} {p q s t : Data} {δ : Bool}

structure Side (α : Type) extends old : Fall.Side α where
  times : α → ℕ
  back : Bool → α → α
  number : ∀ {j n p s t}, Position j n p s t → times (key t) = n
  size_row : ∀ s n, size (key (row s n)) = size (key s)+n
  size_peak : ∀ s, size (key (peak s)) = size (key s)+2
  smaller : ∀ {K j r p s q δ n}, Mark K j r p s → Index K q → q.2 < (four (row s n)).2 →
    size (key (row s n)) < size (key (project δ (row s n) q)) ∧
    (δ = true → size (key q) < size (key (project δ (row s n) q)))
  recovered : ∀ {K j r p s q δ n}, Mark K j r p s → Index K q → q.2 < (four (row s n)).2 →
    back δ (key (project δ (row s n) q)) = key q

namespace Side

def weak : Side (List ℕ) where
  old := Fall.Side.weak
  times := countY
  back := backY
  number a := a.left_count
  size_row := row_len
  size_peak s := by change (s.1 ++ [4,5]).length = s.1.length + 2;simp
  smaller b d h := ⟨(sizes _ b d h).1,(sizes _ b d h).2.2.1⟩
  recovered := by
    intro K j r p s q δ n b d h
    have e := congrArg Prod.fst (restore_project δ b d h);exact e

def ordinary : Side Forest where
  old := Fall.Side.ordinary
  times := countB
  back _ := backB
  number a := a.right_count
  size_row s n := by
    have e := row_width s n;rw [Nest.Floor.wide,Nest.Floor.wide] at e;exact e
  size_peak s := by change (peak s).2.cols.length = s.2.cols.length+2;simp [peak,BTBMS.Tree.cols]
  smaller := by
    intro K j r p s q δ n b d h
    obtain ⟨_,v,_,t⟩ := sizes δ b d h
    have l := d.positive
    rw [Nest.Floor.wide,Nest.Floor.wide,Nest.Floor.wide] at v
    rw [Nest.Floor.wide,Nest.Floor.wide] at t
    rw [Nest.Floor.wide] at l
    exact ⟨by change (row s n).2.cols.length < (project δ (row s n) q).2.cols.length;omega,fun _ => t⟩
  recovered := by
    intro K j r p s q δ n b d h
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
end R5Series.Figure.Gate.Wave
