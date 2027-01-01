import R5ZYZoneLowRoot
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

theorem weak_back (h : Strong t) (p : (code t).Peak j G b) (u : 0 < b)
    (z : j ≤ x) (v : (code t).Touch b x) : (code t).Return j x := by
  obtain ⟨g,k⟩ := v
  have up {i} (y : (code t) G i j) : (code t) G i x := by
    rcases ((p.high y).2 rfl).eq_or_lt with rfl|l
    · exact lower k (Loc.of_bit (h.link u (p.left.trans p.bound))) (minG k)
    exact Table.trans ((branch p.bit l le_rfl).mp y) k (minG k)
  intro g i a
  constructor
  · intro o;obtain rfl := (p.high o).1.antisymm (minG o);exact up o
  intro o
  rcases z.eq_or_lt with rfl|z
  · exact o
  by_contra f
  obtain ⟨_,_,_,_,q,l⟩ := code_order t z a o f
  obtain rfl := (p.high q).1.antisymm (minG q);exact l (up q)

theorem through_body (h : Strong t) {pre : Word} (o : owner pre (m+1) = some m)
    (eq : t.val = (z ++ pre) ++ (m+1) :: l) (len₀ : 1 < z.length)
    (q : material (m,l.takeWhile (· > m)) < t.val) (safe : Failure.Local (code t) z.length)
    (a : (z ++ pre).length ≤ 1+d) (u : 1+d ≤ (z ++ pre).length+(l.takeWhile (· > m)).length)
    (y : (code t).Over 1 d i) : False := by
  let j := (z ++ pre).length
  obtain ⟨b,r,k,f,_,t'⟩ := owner_at o eq (by omega)
  have l₀ : 1 < j := by simp only [j,List.length_append];omega
  have e : j < len t := by rw [len,eq];simp [j]
  have p := weak_peak k e (fun i v n => by rw [f];exact t' i v n)
    ((at_append eq).trans (by rw [f])) h.toThin r
  have nz : 0 < m := by have := larger (touch (h.link r (k.trans p.bound)));omega
  have g : ∀ i, ¬(code t).Over 1 (j-1) i := by
    apply low_safe (m:=m) h _ _ _ nz _ q <;> first | rw [Nat.add_sub_of_le l₀.le] | rw [Flat,Nat.add_sub_of_le l₀.le]
    · intro g i n;exact (p.high n).1.antisymm (minG n)
    · exact e
    · exact at_append eq
    rw [←List.drop_drop,eq,List.drop_left];rfl
  change j ≤ 1+d at a
  change 1+d ≤ j+_ at u
  rcases a.eq_or_lt with y₀|a
  · rw [show j-1=d by omega] at g;exact g _ y
  have r₀ : (code t).Touch b (1+d) := by
    apply under_digits (k.trans a) (by have := y.bound_end;have := y.start;rw [code_n] at *;omega)
    intro x l' c
    rcases lt_or_ge x j with l'₀|l'₀
    · rw [f];exact t' x l' l'₀
    have hx : x < len t := by have := y.bound_end;have := y.start;rw [code_n] at *;omega
    rw [f,val_num hx]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l'₀
    have a₀ : n < ((m+1) :: l.takeWhile (· > m)).length := by rw [List.length_cons];omega
    have q : t.val[j+n] ∈ ((m+1) :: l.takeWhile (· > m)) := by
      have k : t.val.drop j = (m+1) :: l := by rw [eq];exact List.drop_left
      have v : ((m+1) :: l.takeWhile (· > m)) <+: t.val.drop j := by rw [k];exact ⟨l.dropWhile (· > m),by simp⟩
      have e₀ := v.getElem a₀;rw [List.getElem_drop] at e₀;rw [←e₀];exact List.getElem_mem _
    rcases List.mem_cons.mp q with r|r
    · omega
    exact of_decide_eq_true (while_mem r)
  have b₀ := weak_back h p r a.le r₀
  apply R5Z.Thin.combine_return (d:=j-1) (L:=1+d-j) (j:=i) _ (by omega) (by omega) g
  · rw [Nat.add_sub_of_le l₀.le];exact fun ⦃_ _ _⦄ k => safe ((by simp [j] : z.length ≤ j).trans k)
  · rw [Nat.add_sub_of_le l₀.le];apply Failure.start (code_order _);rwa [Nat.add_sub_of_le a.le]
  rwa [show j-1+(1+d-j)=d by omega]

theorem sweep_safe {pre : Word} {zs : List (ℕ × Word)} (h : Strong t) (s : Sweep pre l zs)
    (eq : t.val = (z ++ pre) ++ l) (len₀ : 1 < z.length) (safe : Failure.Local (code t) z.length)
    (c : Clear t (z ++ pre).length) (q : ∀ u ∈ zs, material u < t.val)
    (a : (z ++ pre).length ≤ 1+d) (n : ¬ (code t) second 1 (1+d)) (y : (code t).Over 1 d i) : False := by
  induction s with
  | done =>
    have w := y.bound_end;have := y.start;rw [code_n,len,eq,List.append_nil] at w;omega
  | @skip pre l x m zs o f _ ih =>
    have p := skipped o eq (by omega) f
    have r : 1 < (z ++ pre).length := by rw [List.length_append];omega
    rcases a.eq_or_lt with r'|r'
    · exact n (r' ▸ clear_high h c r p)
    apply ih (by rw [←List.append_assoc z pre,List.append_assoc];simp [eq]) _ q
    · rw [←List.append_assoc,List.length_append,List.length_singleton];omega
    rw [←List.append_assoc,List.length_append,List.length_singleton];exact skip_clear h c r p
  | @weak pre l x m zs o f _ ih =>
    subst x
    rcases le_or_gt (1+d) ((z ++ pre).length+(l.takeWhile (· > m)).length) with u|u
    · exact through_body h o eq len₀ (q _ List.mem_cons_self) safe a u y
    apply ih (by rw [←List.append_assoc z pre,List.append_assoc,List.cons_append,List.takeWhile_append_dropWhile];exact eq)
      _ (fun i k => q i (List.mem_cons_of_mem _ k))
    · rw [←List.append_assoc,List.length_append,List.length_cons];omega
    rw [←List.append_assoc,List.length_append,List.length_cons,Nat.add_comm _ 1,←Nat.add_assoc]
    exact clear_body c eq rfl

end R5ZYZone
