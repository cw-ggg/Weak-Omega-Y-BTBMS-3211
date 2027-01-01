import R5ZChainArmsEntry

/-! 首标记切。旧顶价在第 k 份内变成新标记自己的双头价。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open TBMS.Native TBMSY.BTBMS.NER WeakE.Cover WeakE.Cover.Search
open R5ZChain.HZY
open R5ZChain.HZY.Zero (Aligned)
open WeakE (Segment)
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open R5Series (board)
variable {X Y : Segment} {x c p i j n m k : ℕ} {w : List Letter} {z : Cut}

/-- 只含整数比较和字典序。 -/
def strip (x : ℕ) : Graph := fun w i j => 2 ≤ j ∧ j < i ∧ i ≤ x ∧ w ≤ top

theorem initial_graph (d : Chain X x) : Models X (strip x) := by
  rintro w i j ⟨l,e,u,g⟩;exact weaken (straight d l e u) g

abbrev after (x k : ℕ) := Next (strip x) x 2 k middle

theorem interiors (l : 2 ≤ j) (v : j < i) (u : i < x) (a : k ≤ n) :
    after x n (high (2+k*(x-2))) (i+k*(x-2)) (j+k*(x-2)) := by
  have s : after x n (raisePrice x 2 k top) (slide x 2 k i) (slide x 2 k j) :=
    .lift a u (small_top l) ⟨l,v,u.le,le_rfl⟩
  rw [show slide x 2 k i = i+k*(x-2) from if_neg (by omega),
    show slide x 2 k j = j+k*(x-2) from if_neg (by omega)] at s
  exact s

theorem bridges (l : 2 ≤ j) (v : j < x) (a : k < n) :
    after x n [Cap.label (2+k*(x-2)),Cap.label 1] (x+k*(x-2)) (j+k*(x-2)) := by
  have m : Small middle j := by
    intro z u;simp at u;rcases u with rfl|rfl <;> exact Cap.legal (by omega)
  have s : after x n (raisePrice x 2 k middle) (x+k*(x-2)) (slide x 2 k j) :=
    .seam a (by simp) m le_rfl ⟨l,v,le_rfl,middle_top.le⟩
  rw [show slide x 2 k j = j+k*(x-2) from if_neg (by omega)] at s
  exact s

noncomputable abbrev third (n m k : ℕ) := OmegaY.PTO.child (point n m) k
abbrev size (n m : ℕ) := 3+n*2+m

theorem native_third (n m k : ℕ) : board (third n m k) = R5Series.term (third_peak n m) k :=
  R5Series.native _ (width n m) _ _

theorem third_size (n m k : ℕ) : (board (third n m k)).n = size n m + 2 + k*(size n m-2) := by
  rw [native_third,R5Series.term_n,OmegaY.Normalization.Scale.Table.border,
    show locX n m = size n m+2 by unfold locX size;omega,show size n m+2-4=size n m-2 by omega]

theorem marker (d : Actual X z (size n m)) (k : ℕ) : ∃ Y : Segment, ∃ t : Cut,
    Y.val = code t ∧ Aligned (board (third n m (k+1))) (code t) ∧ R t < R z ∧
    Response X Y (size n m) 2 (k+1) middle ∧ Models Y (after (size n m) (k+1)) := by
  have l : 2 < size n m := by unfold size;omega
  obtain ⟨Y,r⟩ := respond (budget_top l) d.chain.2.1 d.chain.1
    (straight d.chain le_rfl l le_rfl) (Nat.succ_pos k)
  obtain ⟨t,g,w⟩ := Height.written d.same.symm r.path
  refine ⟨Y,t,g.symm,?_,w,r,models_next (initial_graph d.chain) r⟩
  rw [g,Aligned,Zero.Frame,r.size,third_size]
  simp only [Nat.succ_eq_add_one]
  exact ⟨⟨by omega,by omega,old_prefix r.keep l.le d.pre⟩,by omega⟩
end R5ZChainArms
