import R5GlobalPowerFamily

/-! 旧入口的原始程序不能接受第五位是 3、长为 5+2n 的词。 -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace R5Global.Power
open R5Series
open R5Translator (Translation)
open OmegaY.Expansion.Dynamics (next_run next_zero next_prefix)
open BTBMS (Forest)
variable {s : List ℕ} {x : Forest} {K t : ℕ}

def Skip (s : List ℕ) := (∃ n, s.length = 5+2*n) ∧ s[4]? = some 3

theorem skipped (K n : ℕ) : Skip (sample K (2*n+1)).1 := by
  rw [form,List.replicate_succ]
  exact ⟨⟨n,by simp;omega⟩,rfl⟩

theorem not_program (a : Program.Key) (v : Skip (Program.weak a)) : False := by
  let w := Program.weak a
  obtain ⟨⟨n,l⟩,e⟩ := v
  have d : ∃ r, w.drop 4 = 3 :: r := by
    have g : (w.drop 4)[0]? = some 3 := by rw [List.getElem?_drop];exact e
    cases z : w.drop 4 with
    | nil => rw [z] at g;contradiction
    | cons c r => rw [z,List.getElem?_cons_zero] at g;exact ⟨r,by rw [Option.some.inj g]⟩
  obtain ⟨r,b⟩ := d
  have y := Program.readY_val a
  change Program.readY w = _ at y
  have m : w.length ≠ 2 := by unfold w;omega
  simp [Program.readY,b,m] at y
  rw [← y,Program.inner_size] at l;omega

theorem not_single (k : ℕ) (a : Option ℕ) (v : Skip (Single.weak k a)) : False := by
  obtain ⟨⟨n,l⟩,_⟩ := v
  cases a with
  | none => change 3 = _ at l;omega
  | some m =>
    rw [← Single.y_eq] at l
    change (OmegaY.PTO.child (Single.W k) m).val.val.length = _ at l
    rw [Single.W_width] at l;omega


theorem expand_at (y : OmegaY.Expansion.Dynamics.Expr) (n : ℕ) (l : y.val.length = 6)
    (a : y.val[4]? = some 4) : ((OmegaY.Expansion.expand y.val n).toOption.getD [])[4]? = some 4 := by
  obtain ⟨u,k⟩ := next_prefix y (Nat.zero_le n)
  rw [next_zero,l] at k
  rw [next_run y]
  change (OmegaY.Expansion.Dynamics.next y n).val[4]? = some 4
  rw [← k,List.getElem?_append_left (by rw [List.length_take,l];decide),List.getElem?_take_of_lt (by decide),a]

theorem at_four (l : 1 ≤ t ∧ t ≤ K+10) (a : Option ℕ) : (Ladder.weak t K a)[4]? = some 4 := by
  cases a with
  | none => rfl
  | some n =>
    let y := R5Series.high (K+1) t (by omega)
    have e : y.val.val = Ladder.word t K := high_val (K:=K+1) (t:=t) (by omega)
    have k := expand_at y.val n (by rw [e];rfl) (by rw [e];rfl)
    rw [e] at k
    exact k

theorem at_nine (K : ℕ) (a : Nine.Key) : (Nine.weak K a)[4]? = some 4 := by
  cases a with
  | mother => rfl
  | base => rfl
  | row n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        have u : Nine.weak K (.row (n+2)) = Ladder.weak 9 K (some (n+1)) := rfl
        exact (congrArg (fun w => w[4]?) u).trans (at_four (t:=9) (K:=K) (by omega) (some (n+1)))

theorem peaks_skip (e : R5Translator.peaks.toOrdinary s = some x) (l : Skip s) : False := by
  rw [R5Translator.peaks_iff,R5Translator.rows_iff,R5Translator.combined_iff,R5Translator.graph] at e
  rcases e with ((((⟨a,rfl,_⟩|⟨k,a,rfl,_⟩)|⟨k,a,rfl,_⟩)|⟨k,a,rfl,_⟩|⟨k,a,rfl,_⟩)|⟨k,a,rfl,_⟩)
  · exact not_program a l
  · exact not_single k a l
  · have h : Six.weak k a = Ladder.weak 6 k a := by cases a <;> rfl
    have u : Skip (Ladder.weak 6 k a) := h ▸ l
    exact (by decide : (some 3 : Option ℕ) ≠ some 4)
      (u.2.symm.trans (at_four (t:=6) (K:=k) (by omega) a))
  · exact (by decide : (some 3 : Option ℕ) ≠ some 4)
      (l.2.symm.trans (at_four (t:=7) (K:=k) (by omega) a))
  · exact (by decide : (some 3 : Option ℕ) ≠ some 4)
      (l.2.symm.trans (at_four (t:=8) (K:=k) (by omega) a))
  · exact (by decide : (some 3 : Option ℕ) ≠ some 4) (l.2.symm.trans (at_nine k a))

open R5Series.Figure (Data)
variable {p : Data}

theorem inside_skip (h : ∃ K, Figure.Nest.Inside K p) (v : Skip p.1) : False := by
  obtain ⟨k,u⟩ := h
  have a := v.2
  rw [← List.getElem?_take_of_lt (by decide : 4 < 5),u.matched.header] at a
  exact (by decide : (some 4 : Option ℕ) ≠ some 3) a

theorem cap_skip {f : Support} (h : f.limit.toOrdinary p.1 = some p.2)
    (c : Closure.Core p.1) : False := by
  obtain ⟨a,e,_⟩ := (endY_iff _ _ _ _ _).mp h
  exact c.2.2 a.1 (congrArg Prod.fst e)

theorem avoid (v : Skip p.1) (c : Closure.Core p.1) (h : Combined.Domain p) : False := by
  have e := Closure.only _ h c
  rw [Combined.source,Translation.merge_iff] at e
  rcases e with b|b
  · rw [Nested.base,Translation.merge_iff,Translation.merge_iff] at b
    rcases b with d|d|d
    · rw [R5Global.base,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff] at d
      rcases d with a|(a|a)|a
      · simp [nil,c.1.1] at a
      · exact peaks_skip a v
      · exact inside_skip (p:=p) (Figure.Nest.of_domain ((Figure.plus_graph _ _).mp a)) v
      exact cap_skip (p:=p) (f:=heads) a c
    · exact inside_skip (p:=p) ((Figure.Nest.graph _ _).mp d) v
    exact cap_skip (p:=p) (f:=Nested.heads) d c
  rcases (Nested.heads_iff (p:=p)).mp b with ⟨k,rfl⟩|d
  · have a : ([] : List ℕ)[4]? = some 3 := v.2;contradiction
  exact inside_skip d v

theorem new_pairs (K n : ℕ) : let q := sample K (2*n+1)
    sums.toOrdinary q.1 = some q.2 ∧ sums.toWeak q.2 = some q.1 ∧ R5Translator.EqualRank q.1 q.2 ∧
      Combined.sums.toOrdinary q.1 = none ∧ Combined.sums.toWeak q.2 = none := by
  let q := sample K (2*n+1)
  obtain ⟨a,b,r⟩ := result K (2*n+1)
  have no : ¬ Combined.Domain q := avoid (skipped K n) (core K _)
  refine ⟨a,b,r,?_,?_⟩
  · by_contra e
    obtain ⟨x,d⟩ := Option.ne_none_iff_exists'.mp e
    have v : q.2 = x := (r.identify (Combined.sums.sound d)).mp rfl
    exact no ((Combined.graph q.1 q.2).mp (by rw [v];exact d))
  by_contra e
  obtain ⟨s,d⟩ := Option.ne_none_iff_exists'.mp e
  have z := (Combined.inverse _ _).mpr d
  have v : q.1 = s := (r.identify (Combined.sums.sound z)).mpr rfl
  exact no ((Combined.graph q.1 q.2).mp (by rw [v];exact z))

theorem proper : {p | Combined.Domain p} ⊂ {p | Domain Combined.source p} := by
  refine ⟨fun _ h => inherited h,fun h => ?_⟩
  exact avoid (skipped 0 0) (core 0 _) (h (power _ (family 0 (2*0+1))))

end R5Global.Power
