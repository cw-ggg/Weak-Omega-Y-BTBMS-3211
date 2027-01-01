import R5ZBareClockPort
import R5ZBareClockFuel
/-! 非末端的任意合法付款、有限准备、一次真截尾都在原生词上实现。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZBareClock
open OneY OneY.Numeric OneY.PairPTO OneY.PairPTO.Native
variable {n m l c u k j : ℕ} {D E : Scores} {f e : ℕ → ℕ} {t : ZeroY.Expr}

theorem pay (a : Fuel 1 2 n D f t (l+1)) (top : Top n D f t)
    (cu : c < u) (un : u < n) (hk : k < 2) (pj : j+1 ≤ D k c u) :
    ∃ g v, ExpansionPath t v ∧ Fuel 1 2 (n+(u-c)) (Scores.copy D c u k j) g v l ∧
      Top (n+(u-c)) (Scores.copy D c u k j) g v := by
  let x := t.values.length - 1
  have inside : ∀ {i}, i < n → f i < x := fun hi => Nat.lt_trans (Nat.lt_succ_self _) (a.inside hi)
  have len : t.values.length = x + 1 := by have := a.inside un; unfold x; omega
  have alive : (word t).row.forest.Ancestor (f u) x :=
    (ParentForest.Ancestor.direct (F := (word t).row.forest) (a.follower un)).trans (a.active un)
  have one : k = 1 → j = 0 := by
    rintro rfl; have := (top cu un).1;omega
  have row : actual k j < scores (word t) k (f c) (f u) := by
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · exact a.scale.pay (by decide : 0 < 1) cu un pj
    exact (top cu un).2 (by omega)
  obtain ⟨t', path, len', _, _, p, root⟩ := endpoint t len (.inl alive) (a.scale.increasing cu un) row
  have tr := transition (s := 2) a.scale.increasing inside cu un len' p root
  obtain ⟨v,d,h⟩ := expend a cu un rfl len' p root (a.scale.simulate cu un (lower tr))
    (High.copy top cu un hk one tr)
  exact ⟨_,v,(path.tail 1).trans d,h⟩

theorem prepare (p : Scores.Prepare 2 n D m E e) (l : ℕ) :
    ∃ L, ∀ {f t}, Fuel 1 2 n D f t L → Top n D f t →
      ∃ g v, ExpansionPath t v ∧ Fuel 1 2 m E g v l ∧ Top m E g v := by
  induction p generalizing l with
  | refl => exact ⟨l,fun a b => ⟨_,_,.refl _,a,b⟩⟩
  | step _ cu un hk pj ih =>
    obtain ⟨L,run⟩ := ih (l+1)
    refine ⟨L,?_⟩
    intro f t a b
    obtain ⟨g,v,path,h,z⟩ := run a b
    obtain ⟨g',v',d,r⟩ := pay h z cu un hk pj
    exact ⟨g',v',path.trans d,r⟩

theorem run (a : Port 1 2 n D f t) (top : Top n D f t) (h : Scores.Round 2 n D m E) :
    ∃ g v, StrictDescent v t ∧ Port 1 2 m E g v ∧ Top m E g v := by
  obtain ⟨w,F,e,p,lt,rfl⟩ := h
  obtain ⟨L,go⟩ := prepare p 0
  obtain ⟨b,first,v,u⟩ := supply a top L
  obtain ⟨g,s,path,last,q⟩ := go v u
  obtain ⟨r,tail,_,next⟩ := shrink last.toLive q lt
  refine ⟨g,r,?_,next⟩
  rcases (path.trans tail).eq_or_strictDescent with eq|d
  · exact eq ▸ first
  exact Relation.TransGen.trans d first
end R5ZBareClock
