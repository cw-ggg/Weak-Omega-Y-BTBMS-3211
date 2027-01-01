import R5ZChainBranch
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

variable {s : Expr} {u v : ℕ}

theorem actual_dom (o : A.Ordered) (l : 0 < x) (b : x ≤ A.n) (w : Law A W n) (y : x ≤ n)
    (u : Ready A x U) (v : Ready A x V) (a : Dom U V x) : fee W U ≤ fee W V := by
  by_contra! z
  have k := a.antisymm (fee_dom o l b w y v u z.le)
  have e : U = V := by
    apply column_eq;intro g i
    rcases lt_or_ge i x with p|p
    · exact k p
    exact iff_of_false (fun t => p.not_gt (u.1.shape t).2) (fun t => p.not_gt (v.1.shape t).2)
  rw [e] at z;exact lt_irrefl _ z

theorem rising_edge (a : 0 < i) (b : i+1 < len s) (e : s.val[i]? = some u)
    (f : s.val[i+1]? = some v) (z : u < v) : ∃ h, code s h i (i+1) := by
  obtain ⟨W,w⟩ := supply (code s) (len s)
  have p := actual_fee a (by omega : i < len s) e w (by omega)
  have q := actual_fee (by omega) b f w b.le
  by_contra! t
  let A := code s
  have o := code_order s
  have r : Ready A i (col A (i+1)) := by
    have m := A.fits (i+1)
    refine ⟨⟨?_,m.branch,m.lower,m.finite,m.localOrder⟩,fun _ h => o (Nat.lt_succ_of_lt h)⟩
    intro g j l
    refine ⟨loc l,?_⟩
    rcases (Nat.le_of_lt_succ (Table.lt l)).eq_or_lt with rfl|k
    · exact (t g l).elim
    exact k
  have := actual_dom o a (by rw [code_n];omega) w (by omega) r
    ⟨A.fits i,fun _ h => o h⟩ (o (Nat.lt_succ_self i))
  unfold A at *;omega

theorem falling_no (a : 0 < i) (b : i+1 < len s) (e : s.val[i]? = some u)
    (f : s.val[i+1]? = some v) (z : v ≤ u) (p : Loc (code s) i G) (t : code s h i (i+1)) : False := by
  obtain ⟨W,w⟩ := supply (code s) (len s)
  have c := actual_fee a (by omega : i < len s) e w (by omega)
  have q := actual_fee (by omega) b f w b.le
  have g := Table.lower t p (minG t)
  have x := successive w b g
  have k : 0 < W (G,i+1) := by rw [w b];omega
  omega

/-- 若所有可匹配起点均有相邻边，则增一可达足以准入任意正降位。 -/
theorem drop_after (b : len s = x+1+1) (a : 0 < x) (e : s.val[x]? = some u)
    (f : s.val[x+1]? = some v) (z : v ≤ u) (p : Loc (code s) x G)
    {t : Expr} {g : Addr} {i : ℕ} (y : Generated t) (k : (code t).Peak x g i)
    (m : (code s).Same k.down (x+1))
    (q : ∀ r, r < x → Match (code s) r (code s) x r → ∃ h, code s h r (r+1)) : Generated s := by
  apply (return_iff _).mp
  intro r d j h
  have l := h.bound_end;rw [code_n,b] at l
  have c := h.start;have w := h.width
  rcases lt_or_ge (r+d) x with o|o
  · exact h.before k m ((return_iff _).mpr y) o
  obtain rfl : x = r+d := by omega
  obtain ⟨h',t'⟩ := q r (by omega) (fun ⦃_ _⦄ l => (h.prior.late c le_rfl l).symm)
  exact falling_no a (by omega) e f z p (required h t' le_rfl c)
end
end R5ZChain
