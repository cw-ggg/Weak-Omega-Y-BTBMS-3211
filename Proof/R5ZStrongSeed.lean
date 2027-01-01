import R5ZStrongRun
import R5ZLetterFour

/-! 两位 ε 种子的强代表。先在两根表上逐次降峰，再按开根程序读回。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.StrongRun
open OmegaY.Normalization Scale Table Machine R5Series
open OmegaY.Expansion Dynamics
open OmegaY.PTO (b root)
open R5Z.Letter

variable {t : Expr} {j : ℕ}

theorem seed_digit (w : len t = 3) (v : (code t) G 0 1) (c : Cross (code t) 1 1)
    (p : (code t).Peak 2 (bare 1 j) 1) : t.val = t.val.take 2 ++ [j+4] := by
  induction j generalizing t with
  | zero => exact four_last w v c p (fun h y => by have := Table.lt y;omega)
  | succ j ih =>
    have d : p.down.Peak 2 (bare 1 j) 1 := by
      refine ⟨p.edge_iff.mpr ⟨Loc.head _ _ _,bare_mono _ (Nat.lt_succ_self j)⟩,?_⟩
      intro g i y
      have l : i ≤ 1 := Nat.le_of_lt_succ (Table.lt y)
      refine ⟨?_,fun _ => l⟩
      rcases l.eq_or_lt with rfl|r
      · obtain ⟨a,h⟩ := (p.right_iff le_rfl).mp y
        rcases low_or_own c a with ⟨k,rfl⟩|rfl
        · exact (bare_mono 1).monotone (Nat.le_of_lt_succ ((bare_mono 1).lt_iff_lt.mp h))
        exact (Addr.tip_left _ Nat.one_pos _ _).le
      rw [(c r le_rfl ((p.left_iff r).mp y)).1]
      exact (Addr.tip_left _ Nat.one_pos _ _).le
    have a := c.down p le_rfl
    have y := (p.down_same (by decide : 1 < 2)).mpr v
    obtain ⟨r,m,h,z,f⟩ := R5Global.last_peak w p
    have u : len r = 3 := by rw [← code_n,← h,p.down_n]
    rw [h] at a d y
    have e := congrArg List.getLast? (z.symm.trans (ih u y a d))
    simp at e
    have : m+2 = j+1+4 := by omega
    rwa [this] at f

theorem moved_seed (j : ℕ) : ∃ t : Expr,
    t.val = [1,2,j+4] ∧ Shift (base j) (code t) := by
  obtain ⟨A,h⟩ := start_move j
  obtain ⟨t,rfl⟩ := (moved_domain h).ordered.represent
  have e := moved_domain h
  have p : (code t).Peak 2 (bare 1 j) 1 := h.slide.peak (Single.push Nat.one_pos 1) (base_peak j)
  have a := seed_digit ((code_n _).symm.trans h.width) e.link e.cross p
  obtain ⟨u,v⟩ := e.strong.toThin.start
  have w : t.val.take 2 = [1,2] := by rw [v];rfl
  rw [w] at a
  refine ⟨t,a,by rw [base_size];decide,by rw [base_size];exact h.width,e.link,?_,by rw [base_size];exact h.slide⟩
  intro k y
  exact ((base_peak 0).high ((h.pre (by decide : 1 < 2)).mp y)).1

theorem strong_seed (j : ℕ) : strong [1,j+3] = [1,2,j+5] := by
  obtain ⟨t,a,z⟩ := moved_seed j
  have k : ¬ (2 ∈ [1,j+3] ∨ [1,j+3].length ≤ 1) := by simp
  rw [strong,if_neg k]
  change changeLast Nat.succ (readQuick (insertRoot (quickInput (root j).val)).cache) = _
  rw [readQuick_eq,(z.records (quickInput_ok (root j).val)).cache.read,a]
  rfl

theorem seed_epsilon (j : ℕ) : Epsilon (root (j+1)).val :=
  ⟨(root (j+1)).property,by rw [generated_rank];exact R5PointWeak.seed_fixed j⟩

theorem seed_spec (h : t.val = [1,2,j+5]) :
    OpenStrong (root (j+1)).val t ∧ Letter.Strong t ∧ Relative t ∧
      normal t = (root (j+1)).val ∧ rank t = b (j+1) := by
  have e := seed_epsilon j
  have g := (graph (t:=t) e).mp ((strong_seed j).trans h.symm)
  obtain ⟨a,c,d⟩ := (strong_iff e).mp g
  exact ⟨g,a,c,d,(strong_rank e g).trans (generated_rank (root (j+1)))⟩

theorem seed_output (j : ℕ) : ∃ t : Expr, t.val = [1,2,j+5] ∧
    OpenStrong (root (j+1)).val t ∧ Letter.Strong t ∧ Relative t ∧
      normal t = (root (j+1)).val ∧ rank t = b (j+1) := by
  have h : (output _ (seed_epsilon j)).val = [1,2,j+5] := strong_seed j
  exact ⟨_,h,seed_spec h⟩

/-- 强代表只有相对许可。若全局生成，则其正规形必须等于自身。 -/
theorem seed_not_generated (h : t.val = [1,2,j+5]) : ¬ Generated t := by
  intro v
  have g := (seed_spec h).2.2.2.1
  have a : normal t = t := (normal_iff _ _).mpr ⟨v,rfl⟩
  have z := congrArg (fun s : Expr => s.val.length) (a.symm.trans g)
  change t.val.length = 2 at z
  rw [h] at z
  exact (by decide : 3 ≠ 2) z

end R5Z.StrongRun
