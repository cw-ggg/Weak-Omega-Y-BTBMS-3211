import R5ZChainLeafWindow

/-! 正指标可以固定到下一个空宿主。沿途不丢掉上一支的前缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZChain.HZY.Segment
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OmegaY.Expansion.Dynamics (GeneratedExpr Path)
open OmegaY.PTO (child rho)
open Ordinal
noncomputable section
local notation "B" => R5Series.board
variable {v t u : GeneratedExpr} {a b d k : ℕ}

theorem nonempty (v : GeneratedExpr) (l : a < (B v).n) : v.val.val ≠ [] := by
  rw [R5Series.board,code_n,len] at l;intro e;rw [e] at l;simp at l

theorem branch_prefix (c : Closed (B v) a) (l : a+1 < (B v).n) (k : ℕ) :
    (B (child v k)).n < (B (child v (k+1))).n ∧
    (B (child v (k+1))).take (B (child v k)).n = B (child v k) := by
  obtain ⟨x,w⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (B v).n ≠ 0)
  obtain ⟨h,i,p⟩ := c.control w (by omega)
  rw [R5Series.native _ w p,R5Series.native _ w p,term_n,term_n,term_head]
  have := p.left;rw [border,border,Nat.succ_mul];exact ⟨by omega,rfl⟩

theorem phase (c : Closed (B v) a) (l : a+1 < (B v).n) (f : 0 < a) (k : ℕ) :
    ∃ b, a ≤ b ∧ b < (B (child v (k+1))).n ∧ Closed (B (child v (k+1))) b ∧
      mass (B (child v (k+1))) b < mass (B v) a ∧ col (B (child v (k+1))) b = col (B v) a ∧
      ∀ d, d < (B v).n → d < (B (child v (k+1))).n ∧
        (B (child v (k+1))).take d = (B v).take d := by
  obtain ⟨x,w⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (B v).n ≠ 0)
  obtain ⟨h,i,p⟩ := c.control w (by omega)
  rw [R5Series.native _ w p]
  have ix := p.left
  have q : x < (term p (k+1)).n := by rw [term_n,border,Nat.succ_mul];omega
  have r (d : ℕ) (t : d < (B v).n) : d < (term p (k+1)).n ∧
      (term p (k+1)).take d = (B v).take d := by
    have y := term_head p k
    rw [← take_take _ (show d ≤ border x i k by unfold border;omega),y]
    refine ⟨by omega,take_eq ?_ (by rw [term_n,border];omega) (by rw [take_n];omega)⟩
    intro g j m l;rw [take_bit,and_iff_right l];exact term_pre p k (by omega)
  rcases c.classify w (by omega) p with m|⟨rfl,rfl,_⟩
  · obtain ⟨e,y,o⟩ := c.step (term_step p w m (k+1))
    refine ⟨a,le_rfl,by omega,e,o,?_,r⟩
    apply column_eq;intro g j
    have z := congrArg (fun T : Table => T g j a) y
    simp only [take_bit,Nat.lt_succ_self,true_and] at z;exact iff_of_eq z
  exact ⟨_,Nat.le_add_right _ _,by rw [term_n,border,Nat.succ_mul];omega,clone p c f _,
    (same_mass p c f _).trans_lt (wt_take p.left p.bound),host p _,r⟩

inductive Drain (k : ℕ) : GeneratedExpr → ℕ → GeneratedExpr → ℕ → Prop
  | stop {s : GeneratedExpr} {a : ℕ} (w : (B s).n = a+1) : Drain k s a s a
  | run {s t : GeneratedExpr} {a b d : ℕ} (l : a+1 < (B s).n)
      (z : a ≤ d) (c : Closed (B (child s (k+1))) d)
      (m : mass (B (child s (k+1))) d < mass (B s) a)
      (h : col (B (child s (k+1))) d = col (B s) a)
      (r : Drain k (child s (k+1)) d t b) : Drain k s a t b

theorem finish (c : Closed (B v) a) (l : a < (B v).n) (p : 0 < a) (k : ℕ) :
    ∃ t b, Drain k v a t b := by
  induction v using (InvImage.wf (fun v => R5Series.board v) Table.wellFounded).induction generalizing a with
  | h v ih =>
    rcases (show a+1 ≤ (B v).n from l).eq_or_lt with e|e
    · exact ⟨_,_,.stop e.symm⟩
    obtain ⟨d,z,u,y,m,h,_⟩ := phase c e p k
    obtain ⟨r,q⟩ := every (s:=[]) (.cons p l c .nil) e (k+1)
    obtain ⟨t,b,w⟩ := ih _ (goes q) y u (p.trans_le z)
    exact ⟨_,_,.run e z y m h w⟩

theorem Drain.data (r : Drain k v a t b) : a ≤ b ∧ (B t).n = b+1 ∧ col (B t) b = col (B v) a ∧
    Path v.val t.val := by
  induction r with
  | stop w => exact ⟨le_rfl,w,rfl,.refl _⟩
  | run l z _ _ h _ ih =>
    exact ⟨z.trans ih.1,ih.2.1,ih.2.2.1.trans h,((Path.refl _).tail _ (nonempty _ l)).trans ih.2.2.2⟩

theorem Drain.unique (r : Drain k v a t b) (s : Drain k v a u d) : t = u ∧ b = d := by
  induction r with
  | stop w => cases s with
    | stop => exact ⟨rfl,rfl⟩
    | run l => omega
  | @run v t a b i l z c _ h r ih =>
    cases s with
    | stop => omega
    | @run _ _ _ _ j _ _ c' _ h' s =>
      have ui : i < (B (child v (k+1))).n := by cases r <;> omega
      have uj : j < (B (child v (k+1))).n := by cases s <;> omega
      have w := h.trans h'.symm
      rcases lt_trichotomy i j with m|m|m
      · have f : col (B (child v (k+1))) j G i := c.linked m uj
        rw [← w] at f;exact (lt_irrefl _ (Table.lt f)).elim
      · subst j;exact ih s
      have f : col (B (child v (k+1))) i G j := c'.linked m ui
      rw [w] at f;exact (lt_irrefl _ (Table.lt f)).elim

theorem Drain.keep (r : Drain k v a t b) (c : Closed (B v) a) (p : 0 < a) (l : d < (B v).n) :
    d < (B t).n ∧ (B t).take d = (B v).take d := by
  induction r with
  | stop => exact ⟨l,rfl⟩
  | run e z f _ _ _ ih =>
    obtain ⟨_,_,_,_,_,_,k⟩ := phase c e p k
    obtain ⟨u,m⟩ := k d l
    obtain ⟨q,h⟩ := ih f (p.trans_le z) u
    exact ⟨q,h.trans m⟩

theorem Drain.sandwich (r : Drain k v a t b) (c : Closed (B v) a) (p : 0 < a)
    (l : a+1 < (B v).n) : rho (child v k) < rho t ∧ rho t < rho v := by
  cases r with
  | stop => omega
  | run _ z f _ _ s =>
    obtain ⟨d,w⟩ := branch_prefix c l k
    obtain ⟨u,h⟩ := s.keep f (p.trans_le z) d
    have g := wt_take (Nat.zero_le _) u
    rw [h,w,core,core] at g
    exact ⟨g,(OmegaY.PTO.rho_le_path s.data.2.2.2).trans_lt (OmegaY.PTO.child_lt v (nonempty v l) _)⟩
end
end R5ZChain.HZY.Segment
