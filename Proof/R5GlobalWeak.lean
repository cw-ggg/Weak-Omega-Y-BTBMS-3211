import R5GlobalInterval

/-! 全部生成弱词中，首位以后没有 1 的词一定能接 2。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Global
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr Expr)
open OmegaY.PTO (rho)
open OneY.Normalization (push)
noncomputable section
variable {s y : GeneratedExpr} {A B : Table} {x a n : ℕ} {h : Addr}

theorem keep_link (p : A.Peak x h a) (l : Linked A 0 x)
    (f : term p (n+1) G 0 x) : Linked (term p (n+1)) 0 (term p (n+1)).n := by
  intro j b t
  rcases lt_or_ge j x with o|o
  · exact (term_pre p _ o).mpr (l b o)
  rcases Nat.eq_zero_or_pos a with rfl|a0
  · have z := p.left
    induction j using Nat.strongRecOn with
    | ind j ih =>
      rcases o.eq_or_lt with rfl|o
      · exact f
      have k : j-x < (term p n).n := by
        rw [term_n,border,Nat.succ_mul] at t;rw [term_n,border];omega
      have v : term p (n+1) G 0 (j-x) := by
        rcases lt_or_ge (j-x) x with u|u
        · exact (term_pre p _ u).mpr (l (by omega) u)
        exact ih (j-x) (by omega) (by omega) (by omega) (by omega)
      have e := take_bit.mp (show (term p (n+1)).take (border x 0 n) G 0 (j-x) from
        take_bit.mpr ⟨by rwa [term_n] at k,v⟩)
      have u : term p n G 0 (j-x) := by
        rw [← term_head p n];exact take_bit.mpr e
      have m := (periodic p n).carry k u
      rw [push_at,push_right (Nat.zero_le _),Nat.sub_zero,Nat.zero_add,Nat.sub_add_cancel o.le] at m
      rw [show G.map (push 0 x) = bare x 0 by unfold G bare;rw [Addr.map_tip,push_at,Nat.zero_add];rfl] at m
      exact Table.trans f m (Addr.tip_left _ z _ _).le
  obtain ⟨i,o',u,e⟩ := inherited p a0 b (t.trans_eq (term_n p _))
  exact (e Nat.zero_lt_one).mpr (l o' u)

theorem enter (p : (board y).Peak x h a) (w : (board y).n = x+1)
    (u : 0 < (board s).n) (l : Linked (board s) 0 (board s).n)
    (e : (term p n).take (board s).n = board s) (b : x ≤ (board s).n) : ∃ v, WeakRoom s v := by
  have z : (board s).n ≤ (term p n).n := by
    have m := congrArg Table.n e;rw [take_n] at m;omega
  have pre (i : ℕ) (q : i < (board s).n) : (board s).bit G 0 i → term p n G 0 i := by
    intro v;rw [← e] at v;exact (take_bit.mp v).2
  have f : Linked (board y) 0 x := fun ⦃i⦄ r t =>
    (term_pre p n t).mp (pre i (t.trans_le b) (l r (t.trans_le b)))
  rcases b.eq_or_lt with c|c
  · apply grow (s:=s) (A:=board y) (w.trans (congrArg Nat.succ c)) _ ⟨y,rfl⟩ _ u
    · rw [← c,← term_cut p n le_rfl];rw [← c] at e;exact e
    intro i r t
    rcases (show i ≤ x by omega).eq_or_lt with rfl|o
    · have t0 := minG p.bit
      rcases Nat.eq_zero_or_pos a with rfl|a0
      · exact lower p.bit (Loc.head _ _ _) t0
      exact Table.trans (f a0 p.left) p.bit t0
    exact f r o
  have k : (term p n).n < (term p (n+1)).n := by
    rw [term_n,term_n];exact border_strict p.left (Nat.lt_succ_self _)
  have r := Nat.zero_lt_of_lt p.left
  have y0 := pre x c (l r c)
  rw [← term_head p n] at y0 e
  have a0 := keep_link p f (take_bit.mp y0).2
  rw [take_take _ (by rwa [term_n] at z)] at e
  rw [← native y w p (n+1)] at e a0 k
  exact from_longer (z.trans_lt k) e a0 u

theorem support_step (y : GeneratedExpr) (n : ℕ) (ne : y.val.val ≠ [])
    (u : 0 < (board s).n) (l : Linked (board s) 0 (board s).n)
    (e : (board (OmegaY.PTO.child y n)).take (board s).n = board s) :
    (board y).take (board s).n = board s ∨ ∃ v, WeakRoom s v := by
  obtain ⟨x,w⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr ne).ne'
  have b := (code_n y.val).trans w
  rcases split_last (board y) x with t|⟨h,a,p⟩
  · rw [show board (OmegaY.PTO.child y n) = (board y).take x from blank_code w t n] at e
    have r := congrArg Table.n e;rw [take_n,take_n] at r
    rw [take_take _ (by omega)] at e;exact .inl e
  rw [native y b p] at e
  rcases le_total (board s).n x with q|q
  · rw [term_cut p n q] at e;exact .inl e
  exact .inr (enter p b u l e q)

theorem support (s : GeneratedExpr) (u : 0 < (board s).n)
    (l : Linked (board s) 0 (board s).n) : ∃ v, WeakRoom s v := by
  obtain ⟨k,p⟩ := s.property
  let t := OmegaY.PTO.root (k+1)
  have a : rho s < rho t := (OmegaY.PTO.rho_le_path (s:=OmegaY.PTO.root k) (t:=s) p).trans_lt
    (OmegaY.PTO.b_strict (Nat.lt_succ_self _))
  have q := OmegaY.Expansion.Dynamics.Path.of_desc ((OmegaY.PTO.rho_lt_iff _ _).mp a)
  have f : ∀ y : Expr, OmegaY.Expansion.Dynamics.Path t.val y →
      (code y).take (board s).n = board s → ∃ v, WeakRoom s v := by
    intro y r
    induction r with
    | refl =>
      intro e
      have z : (board s).n < (board t).n := by
        by_contra! b
        change (board t).take _ = _ at e
        rw [take_long b] at e
        exact a.ne (congrArg OmegaY.PTO.rho (Subtype.ext (code_injective e.symm)))
      apply from_longer z e _ u
      intro i r b
      have w : (board t).n = 2 := base_size _
      obtain rfl : i = 1 := by omega
      have v := (base_peak (k+1)).bit
      exact lower v (Loc.head _ _ _) (minG v)
    | @tail y h n ne ih =>
      intro e
      let v : GeneratedExpr := ⟨y,⟨k+1,h⟩⟩
      exact (support_step v n ne u l e).elim ih id
  exact f _ q (take_long le_rfl)

def Atom (w : List ℕ) := w ≠ [] ∧ 1 ∉ w.tail

theorem zero_link (v : ∀ i, 0 < i → i < A.n → ¬ A.Blank i) : Linked A 0 A.n := by
  intro i b t
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨h,j,p⟩ := (split_last A i).resolve_left (v i b t)
    rcases Nat.eq_zero_or_pos j with rfl|m
    · exact lower p.bit (Loc.head _ _ _) (minG p.bit)
    exact Table.trans (ih j p.left m (p.left.trans t)) p.bit (minG p.bit)

theorem atom_link (u : Atom s.val.val) : Linked (board s) 0 (board s).n := by
  apply zero_link
  intro i hi w z
  have b : i < s.val.val.length := by rw [board,code_n] at w;exact w
  let v := OmegaY.Expansion.Dynamics.take s.val (i+1)
  have r : (code v).Blank i := by rw [show code v = _ from code_take _ _];exact fun ⦃_ _⦄ t => z (take_bit.mp t).2
  have f : len v = i+1 := by change (s.val.val.take _).length = _;rw [List.length_take];omega
  have t : 1 ∈ v.val.tail := by
    have k : 0 < (v.val.take i).length := by rw [List.length_take];unfold len at f;omega
    have e := last_blank f r
    rw [e]
    cases y : v.val.take i with
    | nil => rw [y] at k;contradiction
    | cons => simp
  change 1 ∈ (s.val.val.take (i+1)).tail at t
  apply u.2
  cases e : s.val.val with
  | nil => exact (u.1 e).elim
  | cons a b => rw [e,List.take_succ_cons,List.tail_cons] at t;exact List.mem_of_mem_take t

theorem atom_room (u : Atom s.val.val) : ∃ v, WeakRoom s v := by
  apply support s _ (atom_link u)
  rw [board,code_n];exact List.length_pos_iff.mpr u.1

end
end R5Global
