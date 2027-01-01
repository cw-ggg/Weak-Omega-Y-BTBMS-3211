import R5ZHistRunInverse
/-! 只在删冠且尚有下一棵时核验同胞首列。留冠分支的实际边界自动成立。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x d z i : ℕ} {A B P : Stack} {a b c : Column} {D G V F E J : Forest} {s Q : List Key}
    {t u : Patch} {L : Log} {K : Menu} {U : List Patch} {r : ColAddr}

theorem move_inj (x d : ℕ) : Function.Injective (move x d) := by
  intro a b h
  have eq : shift x d (single a) = shift x d (single b) := by
    rw [single,single,Phys.shift_cols,Phys.shift_cols,List.map_singleton,List.map_singleton,h]
  exact (List.cons.inj (Tree.node.inj (shift_inj x d eq))).1

/-- 在删冠情形，下一根与该冠均放回相邻位置比较。 -/
def SiblingAfter (x : ℕ) (b : Column) (t : Patch) :=
  t.cut x b ≠ t.kept → ∀ c, t.suffix.cols.head? = some c →
    single c ≤ single (headColumn x (x+1) b t.fee)

theorem sibling_bound (h : Host A b) (w : Write A b t) (k : SiblingAfter A.length b t) :
    ∀ c, t.suffix.cols.head? = some c → single c ≤ single (headColumn A.length (A.length+1) b t.fee) := by
  by_cases off : t.cut A.length b = t.kept
  · intro c m
    obtain ⟨R,f⟩ := List.head?_eq_some_iff.mp m
    have eq := w.tail
    rw [off,w.read.layout,PhysBT.shift_cols,f,List.map_cons,List.append_cancel_left_eq] at eq
    have step := (List.cons.inj eq).1
    rw [← crown_shift h.ear w.key.1] at step
    exact ((move_inj _ _ step) ▸ le_rfl)
  exact k off

theorem border (h : Host A b) (w : Write A b t) (f : Fit (A.length+1) (t.result A.length))
    (k : SiblingAfter A.length b t) : Low A.length t := by
  intro c T eq u
  have n := (row_at f.2 eq).2
  have low := crown_below h.ear h.sorted w.key.1 w.key.2.1 t.new.cols
  have gt := separate (high_iff.mpr ⟨n,u⟩) low
  rw [Patch.result,Tree.cols,PhysBT.shift_cols,List.append_cancel_left_eq] at eq
  cases f : t.suffix.cols with
  | nil => rw [f] at eq;contradiction
  | cons a R =>
    rw [f,List.map_cons] at eq
    obtain ⟨rfl,_⟩ := List.cons.inj eq
    have z := shift_le_shift_D3 (A.length+1) t.new.cols.length (sibling_bound h w k a (by rw [f];rfl))
    rw [single,single,Phys.shift_cols,Phys.shift_cols,List.map_singleton,List.map_singleton,crown_shift h.ear w.key.1] at z
    exact gt.not_ge z

/-- 实物只查各件附高的水平列没有离开本宿主。 -/
def Framed (z : ℕ) (V : Forest) := ∀ P a H, Place z V P a H →
  ∀ p F, (p,F) ∈ a → ∀ c ∈ F.cols, PhysBT.below (z+P.length) c = true

theorem framed_inner (h : Framed z (forest (P ++ a::B))) {p : ℕ} (m : (p,F) ∈ a) :
    Framed (z+P.length+1) F := by
  intro U c J v q V e d y
  have k := h _ _ _ (inside B m v) q V e d y
  rw [show z+(P ++ [a] ++ U).length=z+P.length+1+U.length by simp;omega] at k
  exact k

theorem within (n : Formed V) (h : Framed (x+1) V) (high : ∀ c ∈ V.cols, PhysBT.below x c = true) : Within x V := by
  induction n generalizing x with
  | @node R ne ok ih =>
    intro B c H v
    rcases v.cases' with ⟨T,e,_⟩|⟨P,a,T,p,F,U,e,m,g,rfl⟩
    · have u := high c (by change c ∈ R;rw [e];simp)
      cases c with
      | nil => contradiction
      | cons k c => exact ⟨_,rfl,of_decide_eq_true u⟩
    have y : a ∈ R := by rw [e];simp
    rw [e] at h
    obtain ⟨q,b,l⟩ := ih a y _ m (framed_inner h m) (h _ _ _ (here _ _ _ _) _ _ m) _ _ _ g
    rw [show x+1+(P ++ [a] ++ U).length=x+1+P.length+1+U.length by simp;omega]
    exact ⟨_,b,by omega⟩

theorem actual_within (w : Write A b t) (f : Fit (A.length+1) t.before)
    (fr : Framed (anchor A.length t+1) (area A.length t)) : Within (anchor A.length t) (area A.length t) :=
  within (w.area_fit f).1 fr (high_below w.read.selection.run)

end R5Z.HistRun
