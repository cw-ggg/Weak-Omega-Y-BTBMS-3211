import R5ZCheckInterpolation

/-! 真实两支族的输入读法和原生序。 -/
set_option maxHeartbeats 1200000
namespace R5ZCheck.Order
open R5ZCheck.Chain R5ZCheck.Shortcut R5ZCheck.Drops R5ZCheck.Matrix
open R5WReselectReview (point Cut)
open R5WEqualityWindow (term earlier forest)
open R5PointAnchor (child)

/-- 所有自然数的任意后缀，保留三元组个数对词长的贡献。 -/
theorem width (a b c i n u : ℕ) : (series a b c i n u).length = 3*n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    change ((_ : ℕ) :: _ :: _ :: series a b c i n (u+i)).length = _
    rw [List.length_cons,List.length_cons,List.length_cons,ih];omega

theorem threshold (r s : ℕ) : (render r s).length = 6*s+17 ∧
    (129 ≤ (render r s).length ↔ 20 ≤ s+1) := by
  rw [render_eq]
  simp only [word,List.length_append,List.length_cons,List.length_nil,width];omega

theorem longer (a b c i n m u : ℕ) (h : n < m) (h₀ : 4 < a)
    (v w : List ℕ) :
    series a b c i n u ++ ((u+n*i+4) :: v) < series a b c i m u ++ w := by
  induction n generalizing m u with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      change ((u+0*i+4) :: v) < ((a+u) :: _)
      exact .rel (by omega)
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [show u+(n+1)*i+4 = (u+i)+n*i+4 by rw [Nat.succ_mul];omega]
      exact .cons (.cons (.cons (ih m (u+i) (by omega))))

theorem lex_inner (r s t : ℕ) (h : s < t) : word r s < word r t := by
  have a : (s+1)*W r + 4 = V r + s*W r + 2 := by
    have b := crown_ge (r+2)
    change 2*(r+2)+3 ≤ H r at b
    rw [Nat.succ_mul];unfold W V M;omega
  unfold word
  rw [← a,← Nat.zero_add ((s+1)*W r)]
  refine List.Lex.append_left _ ?_ _
  exact longer _ _ _ _ _ _ _ (by omega) (show 4 < M r by unfold M;omega) _ _

def Before (r s a b : ℕ) := r < a ∨ r = a ∧ s < b

theorem lex {r s a b : ℕ} (h : Before r s a b) : render r s < render a b := by
  rw [render_eq,render_eq]
  rcases h with j|⟨rfl,j⟩
  · exact .cons (.rel (by omega : r+4 < a+4))
  exact lex_inner _ _ _ j

def raw (r s : ℕ) := encode (plan r s).1 (plan r s).2

noncomputable def root (r : ℕ) : Cut := ⟨term (r+1),earlier _⟩

theorem root_val (r : ℕ) : (root r).val.val = ordinary [] (r+2) := by
  change (term (r+1)).val = _;rw [forest];rfl

open BTBMS.Closure (std_inL expand_strictMono)

theorem source (r s : ℕ) : BTBMS.expand (root r).val.val (s+1) = some (raw r s) := by
  rw [native_step (root r) [] (r+1) (s+1) (root_val r)]
  simp [raw,plan,encode,digits]

theorem between (r s : ℕ) : (term r).val < raw r s ∧ raw r s < (term (r+1)).val := by
  have nonempty : (root r).val.val ≠ .empty := by rw [root_val];simp [ordinary,BTBMS.Tree.empty]
  have live : (root r).val.val.cols.getLast? ≠ some [] := by rw [root_val];simp [ordinary,BTBMS.Tree.cols]
  have zero : BTBMS.expand (root r).val.val 0 = some (term r).val := by
    rw [native_step (root r) [] (r+1) 0 (root_val r),forest];rfl
  refine ⟨expand_strictMono (std_inL (root r).val.property) live nonempty (Nat.succ_pos s)
    zero (source r s),?_⟩
  have a := source r s
  rw [R5PointAnchor.expand] at a
  rw [← Option.some.inj a]
  apply (R5TriProbe.compare _ (root r)).mp
  apply R5PointAnchor.smaller
  rw [R5PointAnchor.code,root_val,encoded]
  simp [KCheck.UnderK.Second.wrap]

theorem native {r s a b : ℕ} (h : Before r s a b) : raw r s < raw a b := by
  rcases h with j|⟨rfl,j⟩
  · have m : StrictMono fun k => (term k).val := strictMono_nat_of_lt_succ R5WEqualityWindow.step
    exact (between r s).2.trans ((m.monotone j).trans_lt (between a b).1)
  exact expand_strictMono (std_inL (root r).val.property)
    (by rw [root_val];simp [ordinary,BTBMS.Tree.cols])
    (by rw [root_val];simp [ordinary,BTBMS.Tree.empty]) (Nat.succ_lt_succ j)
    (source r s) (source r b)

theorem order (r s a b : ℕ) :
    (render r s < render a b ↔ Before r s a b) ∧
    (raw r s < raw a b ↔ Before r s a b) := by
  refine ⟨⟨fun h => ?_,lex⟩,⟨fun h => ?_,native⟩⟩
  · by_contra j
    by_cases p : r = a ∧ s = b
    · obtain ⟨rfl,rfl⟩ := p;exact lt_irrefl _ h
    have u : Before a b r s := by unfold Before at *;omega
    exact h.not_ge (lex u).le
  · by_contra j
    by_cases p : r = a ∧ s = b
    · obtain ⟨rfl,rfl⟩ := p;exact lt_irrefl _ h
    have u : Before a b r s := by unfold Before at *;omega
    exact h.not_ge (native u).le

/-- 弱输入的独立重建和紧凑输入的独立重建接受同一配对。 -/
theorem both (xs : List ℕ) (t : Tiers) : toB xs = some t ↔ toY t = some xs := by
  refine ⟨fun e => (Drops.sound e).1,?_⟩
  intro e
  unfold toY at e
  cases k : readBT t with
  | none => simp [k] at e
  | some p =>
    obtain ⟨gs,l⟩ := p
    cases gs with
    | nil => simp [k] at e
    | cons g gs =>
      obtain ⟨d,n⟩ := g
      cases gs with
      | cons a as => simp [k] at e
      | nil =>
        obtain ⟨u,rfl⟩ := (readBT_iff _ _).mp k
        simp [Legal] at u
        simp [k] at e
        obtain ⟨rfl,rfl⟩ := e
        have v : plan (l-1) (n-1) = ([(l+1,n)],l) := by simp [plan];omega
        rw [(Drops.inverse (l-1) (n-1)).1,v]

theorem graph (xs : List ℕ) (t : Tiers) : toY t = some xs ↔
    ∃ r s, xs = render r s ∧ t = compact (plan r s) ∧
      Materializes t (raw r s) ∧ BTBMS.IsStd (raw r s) ∧ raw r s < point.val := by
  constructor
  · intro e
    obtain ⟨_,r,s,rfl,rfl,_⟩ := Drops.sound ((both _ _).mpr e)
    exact ⟨r,s,(render_eq _ _).symm,rfl,(expansion _ _).mpr rfl,(standard _ _ (legal r s)).2⟩
  rintro ⟨r,s,rfl,rfl,_⟩
  exact (Matrix.inverse _ _).2.2

end R5ZCheck.Order
