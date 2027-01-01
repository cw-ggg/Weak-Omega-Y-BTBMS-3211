import R5ZChainLeafCopies
import R5ZChainLeafMass

/-! 同根末叶串的局部树。各宿主的内容可执行原生步，空宿主只删不支付高边。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain.HZY.Segment
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open Ordinal
open scoped Ordinal
noncomputable section
variable {T V : Table} {a x n i : ℕ} {s : List ℕ}

def stack (a x : ℕ) (s : List ℕ) : ℕ → List ℕ :=
  Nat.rec (a :: s) (fun n r => (a+(n+1)*(x-a)) :: r)

theorem stack_zero : stack a x s 0 = a :: s := rfl

theorem stack_succ : stack a x s (n+1) = (a+(n+1)*(x-a)) :: stack a x s n := rfl

def cost (T : Table) (s : List ℕ) : Ordinal.{0} :=
  List.rec (motive:=fun _ => Table → Ordinal.{0}) (fun _ => 0)
    (fun a _ r V => r (V.take a) + ω ^ mass V a) s T

theorem cost_nil : cost T [] = 0 := rfl

theorem cost_cons : cost T (a::s) = cost (T.take a) s + ω ^ mass T a := rfl

inductive Valid : Table → List ℕ → Prop
  | nil {T : Table} : Valid T []
  | cons {T : Table} {a : ℕ} {s : List ℕ} (pos : 0 < a) (lt : a < T.n) (c : Closed T a)
      (tail : Valid (T.take a) s) : Valid T (a::s)

abbrev State := Table × List ℕ
inductive Step : State → State → Prop
  | erase {T : Table} {a : ℕ} {s : List ℕ} (w : T.n = a+1) : Step (T.take a,s) (T,a::s)
  | inside {T V : Table} {a : ℕ} {s : List ℕ} (e : Edge (a+1) V T) : Step (V,a::s) (T,a::s)
  | outside {T : Table} {x a : ℕ} {s : List ℕ} (w : T.n = x+1) (p : T.Peak x G a) (n : ℕ) :
      Step (term p n,stack a x s n) (T,a::s)

theorem goes {u v : State} (e : Step u v) : Goes u.1 v.1 := by
  cases e with
  | erase w => exact goes_take w
  | inside h => exact h.goes
  | outside w p n => exact (term_step p w le_rfl n).goes

theorem wfStep : WellFounded Step := Subrelation.wf (fun e => goes e)
    (InvImage.wf Prod.fst Table.wellFounded)
local instance : IsWellFounded State Step := ⟨wfStep⟩

def localRank (T : Table) (s : List ℕ) : Ordinal.{0} := IsWellFounded.rank Step (T,s)

theorem next_rank {u v : State} (e : Step u v) : localRank u.1 u.2 < localRank v.1 v.2 :=
  IsWellFounded.rank_lt_of_rel e

theorem rank_bound {α : Ordinal.{0}} (h : ∀ V r, Step (V,r) (T,s) → localRank V r < α) :
    localRank T s ≤ α := by
  apply not_lt.mp
  rw [localRank,IsWellFounded.rank_eq,Ordinal.lt_iSup_iff]
  rintro ⟨⟨⟨V,r⟩,e⟩,l⟩;exact (h V r e).not_ge (Order.lt_succ_iff.mp l)

theorem fixed (e : Edge (a+1) V T) : V.take a = T.take a ∧ a < V.n := by
  cases e with
  | take w l => exact ⟨take_take _ (by omega),by rw [take_n];omega⟩
  | copy w p l t b =>
    rw [term_eq p t b]
    have k := p.left
    exact ⟨term_cut _ _ (by omega),by rw [term_n,border];omega⟩

theorem top_take (p : T.Peak x G a) (n : ℕ) :
    (term p (n+1)).take (a+(n+1)*(x-a)) = term p n := by
  rw [← border_succ p.left];exact term_head p n

theorem replicate (p : T.Peak x G a) (c : Closed T a) (b : 0 < a) (u : Valid (T.take a) s) (n : ℕ) :
    Valid (term p n) (stack a x s n) ∧ cost (term p n) (stack a x s n) =
    cost (T.take a) s + ω ^ mass (T.take x) a * (↑n+1) := by
  have ax := p.left
  induction n with
  | zero =>
    rw [term_zero,stack_zero,cost_cons,take_take _ ax.le,Nat.cast_zero,zero_add,mul_one]
    exact ⟨.cons b (by rw [take_n];have := p.bound;omega) (c.trim _) (by rw [take_take _ ax.le];exact u),rfl⟩
  | succ n ih =>
    rw [stack_succ]
    refine ⟨.cons (by omega) (by rw [term_n,border];omega) (clone p c b _) (by rw [top_take];exact ih.1),?_⟩
    rw [cost_cons,top_take,ih.2,same_mass p c b,Nat.cast_succ,add_assoc,mul_add _ ((n : Ordinal)+1) 1,mul_one]

theorem move {W : State} (q : Valid T s) (e : Step W (T,s)) :
    Valid W.1 W.2 ∧ cost W.1 W.2 < cost T s := by
  cases e with
  | erase w =>
    cases q;rename_i b k c t
    simp only [cost_cons,mass,wt_empty w.le,opow_zero]
    exact ⟨t,by rw [← Order.succ_eq_add_one];exact Order.lt_succ _⟩
  | inside h =>
    cases q;rename_i b b1 c t
    obtain ⟨d,_,l⟩ := c.step h
    obtain ⟨f,k⟩ := fixed h
    refine ⟨.cons b k d (by rw [f];exact t),?_⟩
    simp only [cost_cons,f];exact (isNormal_add_right _).strictMono ((isNormal_opow one_lt_omega0).strictMono l)
  | outside w p n =>
    cases q;rename_i b b1 c t
    obtain ⟨u,k⟩ := replicate p c b t n
    obtain ⟨_,_,l⟩ := (c.classify w p.left p).resolve_left (by omega)
    refine ⟨u,?_⟩
    dsimp only;rw [k,cost_cons,l,opow_add,opow_one,← Nat.cast_succ]
    exact (isNormal_add_right _).strictMono ((isNormal_mul_right (opow_pos _ omega0_pos)).strictMono
      (natCast_lt_omega0 _))

theorem exact_cost (q : Valid T s) : localRank T s = cost T s := by
  induction T using Table.wellFounded.induction generalizing s with
  | h T ih =>
    have f {V : Table} {r : List ℕ} (e : Step (V,r) (T,s)) : localRank V r = cost V r :=
      ih V (goes e) (move q e).1
    refine le_antisymm (rank_bound fun V r e => (f e).trans_lt (move q e).2) ?_
    have k {V : Table} {r : List ℕ} (e : Step (V,r) (T,s)) : cost V r < localRank T s :=
      (f e).symm.trans_lt (next_rank e)
    clear f
    cases q with
    | nil => exact zero_le
    | @cons _ a s b u c t =>
      obtain ⟨x,w⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T.n ≠ 0)
      rw [cost_cons]
      rcases (show a ≤ x by omega).eq_or_lt with rfl|l
      · rw [mass,wt_empty w.le,opow_zero,← Order.succ_eq_add_one]
        exact Order.succ_le_iff.mpr (k (.erase w))
      obtain ⟨h,i,p⟩ := c.control w l
      rcases c.classify w l p with m|⟨rfl,rfl,m⟩
      · rw [mass,wt_limit p w m,(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,
          (isNormal_add_right _).map_iSup bddAbove_of_small]
        apply Ordinal.iSup_le;intro n
        have g := k (.inside (term_step p w m n))
        rw [cost_cons,term_cut _ _ l.le] at g;exact g.le
      have o : ω ^ mass (T.take x) i * ω = ⨆ n : ℕ, ω ^ mass (T.take x) i * (n : Ordinal) := by
        conv => lhs;rhs;rw [← Ordinal.iSup_natCast]
        exact (isNormal_mul_right (opow_pos _ omega0_pos)).map_iSup bddAbove_of_small
      rw [m,opow_add,opow_one,o,(isNormal_add_right _).map_iSup bddAbove_of_small]
      apply Ordinal.iSup_le;intro n
      have g := k (.outside w p n)
      rw [(replicate p c b t n).2] at g
      exact ((isNormal_add_right _).monotone ((isNormal_mul_right (opow_pos _ omega0_pos)).monotone
        (self_le_add_right _ _))).trans g.le
end
end R5ZChain.HZY.Segment
