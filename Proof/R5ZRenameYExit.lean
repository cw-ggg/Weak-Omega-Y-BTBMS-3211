import R5ZRenameYLocal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRenameY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun
variable {s t : Expr} {r i x m n b j e d : ℕ} {a c u v w z l pre : Word}

/-- 预测跨出整片时，真实列在挂点和所有更晚的分量都已清空。 -/
theorem exit_safe {A B : Table} (y : A.Over r d i) (h : b < r) (k : r < e)
    (hit : ∀ j, r ≤ j → j < e → A.Touch b j)
    (out : ∀ j, e ≤ j → ∀ a, b ≤ a → a < e → ¬ A.Touch a j)
    (same : Same B A e) (safe : ∀ ⦃d i⦄, ¬ B.Over r d i) : False := by
  have p := y.start
  have q := y.width
  rcases lt_or_ge (i+d) e with u|u
  · exact safe (y.change (same.restrict u))
  rcases lt_or_ge (r+d) e with g|g
  case inr =>
    obtain ⟨f,v⟩ := hit r le_rfl k
    exact out _ g _ le_rfl (h.trans k) (touch ((R5Z.Thin.over_return y h).mp v))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ e)
  obtain ⟨f,v⟩ := hit j (by omega) (by omega)
  obtain ⟨X,o,eq,bad⟩ := y.failed
  have t := (o.late (by omega : j < i+1) (by omega) h).mpr v
  have no : ¬A f b (j+d) := fun w => out _ le_rfl _ le_rfl (by omega) (touch w)
  rcases u.eq_or_lt with u|u
  · obtain rfl := Nat.add_right_cancel u
    obtain ⟨a,_,l,k,c,_⟩ := bad.1 (lt t) t no
    exact out _ le_rfl a l.le k (touch c)
  exact no ((eq u).mp t)

theorem piece_safe (h : Strong t) (o : owner pre (m+1) = some m) (pos : 1 < z.length)
    (eq : t.val = ((z ++ pre) ++ (m+1) :: l) ++ w) (a : Above m l) (stop : R5ZZoneYRun.Stop m w)
    (inside : (z ++ pre).length ≤ r) (last : r < ((z ++ pre) ++ (m+1) :: l).length)
    (sp : s.val = 1 :: 2 :: unbias m l) (q : Relative s) (y : (code t).Over r d i) : False := by
  let c := (z ++ pre) ++ (m+1) :: l
  have eq' : t.val = (z ++ pre) ++ (m+1) :: (l ++ w) := by rw [eq,List.append_assoc];rfl
  obtain ⟨b,_,k,v,_,g⟩ := owner_at o eq' (by omega)
  have eb : c.length ≤ len t := by rw [len,eq];simp [c]
  have low (j : ℕ) (u : b < j) (p : j < c.length) : m < num t.val j := by
    rcases lt_or_ge j (z ++ pre).length with f|f
    · exact g j u f
    have jm : t.val[j]'(p.trans_le eb) ∈ c.drop (z ++ pre).length := by
      apply List.mem_drop_iff_getElem.mpr
      refine ⟨j-(z ++ pre).length,by omega,?_⟩
      simp only [Nat.add_sub_of_le f]
      exact (show c <+: t.val from ⟨w,eq.symm⟩).getElem p
    rw [show c.drop (z ++ pre).length = (m+1)::l from List.drop_left] at jm
    rw [val_num (p.trans_le eb)]
    rcases List.mem_cons.mp jm with e|e
    · omega
    exact a _ e
  let v₀ := Dynamics.take t c.length
  have q₀ : v₀.val = c := by change t.val.take _ = _;rw [eq];exact List.take_left
  have same : Same (code v₀) (code t) c.length := by unfold v₀;rw [code_take];exact take_same _ _
  have thin : Letter.Thin v₀ := by
    have len₀ : 2 < c.length := by simp [c];omega
    exact (h.take len₀ eb).toThin
  have safe := (end_piece thin o q₀ (by omega) a sp q).2
  apply exit_safe y (k.trans_le inside) last _ _ same (fun ⦃_ _⦄ => safe inside)
  · intro j f p
    exact under_digits ((k.trans_le inside).trans_le f) (p.trans_le eb)
      (fun x u l => by rw [v];exact low x u (l.trans_lt p))
  intro j f x l p bit
  have n : c.length < len t := f.trans_lt (bit.bound.trans_eq (code_n _))
  have out : num t.val c.length ≤ m := by
    cases w with
    | nil => rw [len,eq,List.append_nil] at n;exact (lt_irrefl _ n).elim
    | cons y w => rw [at_append eq];exact stop _ rfl
  have u : m ≤ num t.val x := by
    rcases l.eq_or_lt with rfl|f
    · exact v.ge
    exact (low x f p).le
  exact no_touch _ p f (out.trans u) bit

theorem sweep_visible {zs : List (ℕ × Word)} (h : Strong t) (g : Sweep pre l zs)
    (eq : t.val = (z ++ pre) ++ l) (pos : 1 < z.length) (c : Clear t (z ++ pre).length)
    (q : ∀ m l, (m,l) ∈ zs → ∃ s : Expr, s.val = 1 :: 2 :: unbias m l ∧ Relative s)
    (a : (z ++ pre).length ≤ r) (y : (code t).Over r d i) : (code t) second 1 r := by
  induction g with
  | done =>
    have w := y.bound_end;have := y.start;rw [code_n,len,eq,List.append_nil] at w;omega
  | @skip pre l x m zs o f _ ih =>
    have p := skipped o eq (by omega) f
    have t₀ : 1 < (z ++ pre).length := by rw [List.length_append];omega
    rcases a.eq_or_lt with e|e
    · exact e ▸ clear_high h c t₀ p
    apply ih (by rw [←List.append_assoc z pre,List.append_assoc];simp [eq]) _ q
    · rw [←List.append_assoc,List.length_append,List.length_singleton];omega
    rw [←List.append_assoc,List.length_append,List.length_singleton];exact skip_clear h c t₀ p
  | @weak pre l x m zs o f _ ih =>
    subst x
    let u := l.takeWhile (· > m)
    let v := l.dropWhile (· > m)
    rcases lt_or_ge r ((z ++ pre) ++ (m+1) :: u).length with k|k
    · obtain ⟨s,e,p⟩ := q _ _ List.mem_cons_self
      exact (piece_safe (w:=v) h o pos (by simp [v,eq]) (above_take _ _) (stop_drop _ _) a k e p y).elim
    apply ih (by rw [←List.append_assoc z pre,List.append_assoc,List.cons_append,List.takeWhile_append_dropWhile];exact eq)
      _ (fun i j l => q i j (.tail _ l))
    · rw [←List.append_assoc];exact k
    rw [←List.append_assoc,List.length_append,List.length_cons,Nat.add_comm _ 1,←Nat.add_assoc]
    exact clear_body c eq rfl

theorem visible (p : Prepared w) (e : t.val = fullHead w) (a : 2 ≤ r) (y : (code t).Over r d i) :
    (code t) second 1 r ∧ (code t) second 1 (r+d) := by
  suffices b : (code t) second 1 r from ⟨b,(R5Z.Thin.over_return y a).mp b⟩
  have h := (input_raw e p.shape).strong
  obtain ⟨l,k,_⟩ := p.shape
  rw [k] at e
  have hl : (code t) second 1 2 :=
    (four_at (j:=2) h (by decide) h.wide (by simp [e,fullHead])).1.bit
  have c : Clear t 3 := by
    intro j _ m n _ _;rw [show j = 2 by omega];exact hl
  rcases a.eq_or_lt with rfl|m
  · exact hl
  have q := (scan_iff p.shape).mpr rfl
  have v := p.zones
  rw [k] at q;unfold ValidZones at v;rw [k] at v
  exact sweep_visible (z:=[1,2]) h q e (by decide) c v m y

/-- 两端均出现次行标记的返回，其预测按原生字面比较。 -/
def VisibleTests (t : Expr) := ∀ r d, 2 ≤ r → (code t) second 1 r → (code t) second 1 (r+d) →
    ∀ s : Expr, R5Z.Thin.Prediction (code t) (code s) r d → t.val ≤ s.val

theorem reduced (p : Prepared w) (e : t.val = fullHead w) : Internal w ↔ VisibleTests t := by
  constructor
  · rintro ⟨_,s,h,j⟩ r d a _ _ v y
    obtain rfl := Subtype.ext (h.trans e.symm)
    exact le_of_not_gt fun l => by obtain ⟨_,o⟩ := y.fails.mpr l;exact j a o
  intro h
  refine ⟨p.shape,t,e,?_⟩
  intro r d i a y
  obtain ⟨b,c⟩ := visible p e a y
  obtain ⟨s,q⟩ := R5Z.Thin.prediction (code_order _) y.width (bound c) (R5Z.Thin.over_return y)
  exact (h r d a b c s q).not_gt (q.fails.mp ⟨_,y⟩)

end R5ZRenameY
