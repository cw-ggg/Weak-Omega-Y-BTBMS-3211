import R5ZStableInflatePure
import R5ZHistPendingDomain

/-! 末降保持所有实列的成形、早父和列内序。根 0 的高段在末降后仍全高。 -/
set_option maxHeartbeats 1800000
namespace R5ZStableCrownBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5ZStableInflate
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {d D W V J H K : Forest} {s : List Key} {R P T B : Stack} {a c l : Column} {z p q x : ℕ}
theorem pre_lt {α : Type} [LinearOrder α] (P : List α) {A B : List α} (lt : A < B) : P ++ A < P ++ B := by
  induction P with
  | nil => exact lt
  | cons _ _ ih => exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,ih⟩)


theorem lower_line (old : Line z (l ++ [(p,H)])) (lt : q < p ∨ q = p ∧ K ≤ H)
    (inner : Fit (z+1) K) : Line z (l ++ [(q,K)]) := by
  refine ⟨by simp,?_,end_sorted _ ?_ ?_,?_⟩
  · intro v m
    rcases List.mem_append.mp m with u|u
    · exact old.ear _ (List.mem_append.mpr (.inl u))
    rw [List.mem_singleton.mp u]
    exact lt.elim le_of_lt (fun e => e.1.le) |>.trans_lt (old.ear (p,H) (by simp))
  · have h := old.ord
    rw [priceRow,List.map_append,tokens_append,Noninc,List.pairwise_append] at h
    exact h.1
  · intro i G m
    rcases before_fee old.ord m with e|⟨rfl,h⟩
    · exact .inl ((lt.elim le_of_lt (fun y => y.1.le)).trans_lt e)
    exact lt.imp_right fun u => ⟨u.1,u.2.trans h⟩
  intro v m
  rcases List.mem_append.mp m with u|u
  · exact old.inner _ (List.mem_append.mpr (.inl u))
  rw [List.mem_singleton.mp u];exact inner

theorem nudge_fit (a : Nudge x s z D V) (f : Fit z D) : Fit z V ∧ V < D := by
  induction a with
  | @bare z P l _ =>
    unfold lastBit at *
    obtain ⟨pre,row⟩ := fit_append.mp f
    refine ⟨fit_append.mpr ⟨pre,fit_cons.mpr ⟨lower_line (fit_cons.mp row).1 (.inl (Nat.lt_succ_self _))
      (fit_empty _),fit_empty _⟩⟩,same_prefix P ?_⟩
    rw [single_price 0,price_lt,tokens_append,tokens_append]
    exact pre_lt _ (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (Nat.lt_succ_self _))))
  | @inner z p P l H K _ ih =>
    unfold lastBit at *
    obtain ⟨pre,row⟩ := fit_append.mp f
    have line := (fit_cons.mp row).1
    obtain ⟨g,h⟩ := ih (line.inner (p,H) (by simp))
    refine ⟨fit_append.mpr ⟨pre,fit_cons.mpr ⟨lower_line line (.inr ⟨rfl,h.le⟩) g,fit_empty _⟩⟩,same_prefix P ?_⟩
    rw [single_price 0,price_lt,tokens_append,tokens_append]
    exact pre_lt _ (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,h⟩)))

theorem low_bill (b : Below x s z c) (e : ∀ v ∈ c, x ≤ v.1) :
    tokens (priceRow z c) ≤ tokens (bill x s) := by
  have all : ∀ v ∈ priceRow z c, v.1 = x := by
    intro v m
    refine le_antisymm (b.2.1 _ m) ?_
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp m
    exact e _ h
  have same : bill x (keys (priceRow z c)) = priceRow z c := by
    rw [bill,keys,List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro v m;exact Prod.ext (all v m).symm rfl
  have n := bill_sorted b.1 (show bill x (keys (priceRow z c)) <+: priceRow z c by rw [same])
  have k : keys (priceRow z c) ≤ s := by
    have t := le_of_not_gt (mt (charge_over (priceRow z c)).mp b.2.2)
    have f := List.takeWhile_append_of_pos (l₂:=[]) (p:=fun v : ℕ × Key => v.1 == x)
      (l₁:=priceRow z c) (fun v m => beq_iff_eq.mpr (all v m))
    simp only [List.append_nil,List.takeWhile_nil] at f
    rwa [charge,f,amount,nu_of_noninc n] at t
  conv_lhs => rw [← same]
  rcases k.eq_or_lt with y|y
  · rw [y]
  simpa using (higher_bill (R:=[]) (p:=x) (by simp) y []).le

theorem root_low (k : KeyOK 0 s) (P : Stack) : Below 0 s (1+P.length) (History.crown 0 [] s P) :=
  crown_below (by simp [Earlier]) (by simp [Noninc,tokens,priceRow]) k.2.2 k.1 P

theorem root_price (k : KeyOK 0 s) (P : Stack) :
    priceRow (1+P.length) (History.crown 0 [] s P) = bill 0 s := by
  rw [History.crown,head_relative (by omega) _ k.2.2,reply]
  simp [rest,priceRow]

theorem moved_price (k : KeyOK 0 s) (P : Stack) :
    priceRow (2+P.length) (move 0 1 (History.crown 0 [] s P)) = bill 1 s := by
  have h := moved_inner 1 (show 0 ≤ 1+P.length by omega) (History.crown 0 [] s P)
  unfold PhysBT.row at h
  rw [show 2+P.length=1+P.length+1 by omega,h,root_price k,← moved_bill,
    show fees 0 1 s = s from early_fixed _ le_rfl k.2.2];rfl

theorem last_scan (sc : Scanned 1 s (B ++ [a])) (h : TestHigh 1 s (2+B.length) c) :
    Scanned 1 s (B ++ [c]) := by
  intro U v T e
  rcases locate e with ⟨W,rfl,_⟩|⟨rfl,rfl,_⟩|⟨W,_,y⟩
  · exact sc U v (W ++ [a]) (by simp)
  · exact h
  simp at y

theorem bare_high (sc : Scanned 1 s (B ++ [l ++ [(1,Tree.empty)]]))
    (small : amount (priceRow (2+B.length) (l ++ [(1,Tree.empty)])) ≤ s) :
    Scanned 1 s (B ++ [l ++ [(0,Tree.empty)]]) := by
  apply last_scan sc
  rcases sc B _ [] rfl with ⟨u,m,t⟩|gt
  · cases l with
    | nil => exact ((Option.some.inj m).symm.le.not_gt t).elim
    | cons => exact .inl ⟨u,m,t⟩
  obtain ⟨i,_,g⟩ := (charge_over _).mp gt
  apply (g.not_ge (le_trans _ small)).elim
  unfold due cutQuery amount
  exact cutQuery_mono _ (Nat.le_max_left _ _) |>.trans_eq (by rw [cutQuery,List.take_of_length_le (le_max_right _ _)])

theorem inner_high (k : KeyOK 0 s) (fit : Fit 1 (forest P)) (sc : Scanned 0 s P)
    (drop : Drops 0 s 2 (shift 0 1 (forest P)) (lastBit B l p K))
    (eq : shift 0 1 (forest P) = lastBit B l p H) (new : Fit 2 (lastBit B l p K)) :
    Scanned 1 s (B ++ [l ++ [(p,K)]]) := by
  have m := Tree.node.inj ((Phys.shift_cols 0 1 P).symm.trans eq)
  have h := scanShift k.2.2 le_rfl sc 1
  rw [m] at h
  apply last_scan h
  obtain ⟨U,c,T,y,rfl,g,t⟩ := split_map m
  have nil : T = [] := by simpa using t
  subst T P
  have high := History.high_iff.mpr ⟨(read_fit fit (P:=U) rfl).ord,sc U c [] rfl⟩
  have comp := drop.landing.separate (same_prefix U (separate high (root_low k U)))
  rw [Phys.shift_cols,List.map_append,List.map_singleton,lastBit] at comp
  by_contra bad
  have low := fail_low (read_fit new (P:=U.map (move 0 1)) rfl).ord bad
  have all : ∀ v ∈ l ++ [(p,H)], 1 ≤ v.1 := by
    rw [g,move,mapCol_eq_map]
    rintro _ m'
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m'
    simp [shiftVal]
  have le := low_bill low (by
    intro v e
    rcases List.mem_append.mp e with e|e
    · exact all _ (List.mem_append.mpr (.inl e))
    rw [List.mem_singleton.mp e];exact all (p,H) (by simp))
  rw [List.length_map,← moved_price k U,← price_le] at le
  apply comp.not_ge
  rw [board_le,board,board,List.map_append,List.map_append]
  rw [board_le,board,board] at le
  rcases le.eq_or_lt with e|e
  · rw [e]
  exact (pre_lt _ e).le

theorem trial (k : KeyOK 0 s) (fit : Fit 1 (forest P)) (sc : Scanned 0 s P)
    (drop : Drops 0 s 2 (shift 0 1 (forest P)) V) : Fit 2 V ∧ Scanned 1 s V.cols := by
  have f := (fit_shift (d:=1) (w:=0) (by decide : 0 ≤ 1)).mpr fit
  have h := scanShift k.2.2 le_rfl sc 1
  rcases drop with n|⟨_,rfl⟩
  · have nf := (nudge_fit n f).1
    refine ⟨nf,?_⟩
    have d' : Drops 0 s 2 (shift 0 1 (forest P)) V := .inl n
    generalize eq : shift 0 1 (forest P) = G at n
    cases n with
    | bare b => rw [Phys.shift_cols] at eq;rw [Tree.node.inj eq] at h;exact bare_high h b
    | inner _ => exact inner_high k fit sc d' eq nf
  rw [PhysBT.shift_cols];exact ⟨f,h⟩

end R5ZStableCrownBT
