import R5ZFrontOrdinaryOrderTransfer
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace R5ZFrontEqualFee
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
open R5Z.History
open R5Z.HistLocal (first_sorted)
open R5Z.HistRun R5Z.HistStart R5ZSelfPassBT R5ZFrontOrdinaryOrder
open R5ZFullBTPair (firstRow D pureH short first_key end_cursor hit_short first_mark small_ok is_pure)
variable {x k i j : ℕ} {a b c u v : Column} {s t : List Key} {R V : Stack} {E J K : Forest}

/-- 降序扫描任意长清单。写入以后，清单中每个更小的开放键都须有空高段。
    这里使用的是写入后的实表，不沿用写入前的纯口判断。 -/
theorem after_write (M : Menu) (ord : M.Pairwise (· < ·))
    (run : M.foldr (fun q r => r.bind (putFee x b q)) (some [a]) = some V) :
    V = [a] ∨ ∃ s ∈ M, Allowed x b (forest [a]) s ∧ bill x s <+: priceRow (x+1) a ∧
      V = [crown x b s [],copy x a] ∧
      ∀ t ∈ M, t < s → Allowed x b (forest V) t → top x t V = [] := by
  induction M generalizing V with
  | nil => cases run;exact .inl rfl
  | cons q M ih =>
    rw [List.foldr_cons,Option.bind_eq_some_iff] at run
    obtain ⟨W,sub,step⟩ := run
    obtain ⟨less,ordered⟩ := List.pairwise_cons.mp ord
    by_cases skip : (!(openKey x b W q) || (top x q W).isEmpty) = true
    · have e : W = V := by delta putFee at step;rw [if_pos skip] at step;exact Option.some.inj step
      subst W
      rcases ih ordered sub with h|⟨s,m,o,p,y,g⟩
      · exact .inl h
      refine .inr ⟨s,.tail _ m,o,p,y,?_⟩
      intro t n lt gate
      rcases List.mem_cons.mp n with rfl|n
      · rw [←open_spec] at gate
        simpa [gate] using skip
      exact g _ n lt gate
    have op : Allowed x b (forest W) q := by
      rw [←open_spec];simp only [Bool.or_eq_true,Bool.not_eq_true',not_or] at skip
      exact Bool.eq_true_of_not_eq_false skip.1
    rcases ih ordered sub with rfl|⟨s,_,_,_,rfl,_⟩
    · have neq : V ≠ [a] := by
        delta putFee at step;rw [if_neg skip] at step
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at step
        obtain ⟨_,_,Z,z,_,_,rfl⟩ := step
        rw [copied z,List.map_singleton];simp
      obtain ⟨c,e,p,y⟩ := (fee_action step).resolve_left neq
      cases e
      refine .inr ⟨q,.head _,op,p,y,?_⟩
      intro t n lt
      rcases List.mem_cons.mp n with rfl|n
      · exact (lt_irrefl _ lt).elim
      exact (lt.asymm (less _ n)).elim
    delta putFee at step;rw [if_neg skip] at step;contradiction

/-- 任意实列中，早名的同父非增付款前缀在末槽给出实际候选。 -/
theorem listed (ok : KeyOK x s) (pre : bill x s <+: priceRow (x+1) a) (R : Stack) :
    s ∈ menu x (forest (a::R)) := by
  have l : 0 < s.length := List.length_pos_iff.mpr (fun e => List.not_lt_nil _ (e ▸ ok.2.1))
  obtain ⟨W,e⟩ := pre
  have p : R5Z.PhysBT.parent (priceRow (x+1) a) 0 = some x := by
    rw [←e];exact bill_at _ _ _ l
  have pay : due (priceRow (x+1) a) (s.length-1) = s := by
    rw [←e,due,Nat.sub_add_cancel l,cutQuery,keys_append,keys_bill,List.take_left,nu_of_noninc ok.1]
  have m : (priceRow (x+1) a)[s.length-1]? = some (x,s[s.length-1]'(by omega)) := by
    rw [←e,List.getElem?_append_left (by simp [bill];omega),bill,List.getElem?_map,
      List.getElem?_eq_getElem (by omega)];rfl
  simp only [menu,Tree.cols,List.head?_cons,Option.bind_some,p,↓reduceIte]
  rw [←pay]
  exact actual_key (x:=x) (here (x+1) [] a R) m (by simpa only [List.length_nil,Nat.add_zero,pay] using ok.2.1)
    (by simpa only [List.length_nil,Nat.add_zero,pay] using ok.2.2)

/-- 原列给到两份同样的正纯首价，就会在最高遍再开纯口。 -/
theorem repeated (sorted : Noninc (tokens (priceRow 2 a)))
    (pre : bill 1 [D k,D k] <+: priceRow 2 a) : pureTop 1 (firstRow k) (forest [a]) ≠ none := by
  have e : R5Z.PhysBT.parent (priceRow (1+1) a) 0 = some 1 := by
    obtain ⟨W,g⟩ := pre;rw [←g];rfl
  have g : amount (priceRow 1 (firstRow k)) = short k := R5ZFullBTPair.first_charge k
  obtain ⟨W,w⟩ := prefix_first pre
  have h : charge 1 (priceRow (1+1) a) = D k :: D k :: W :=
    (nu_of_noninc (first_sorted sorted)).trans w.symm
  have gt : short k < D k :: D k :: W := List.Lex.cons List.Lex.nil
  rw [pureTop,R5ZFullBTPair.first_mark]
  simp only [Tree.cols,List.head?_cons,Option.bind_some,e,show (firstRow k).isEmpty = false from rfl,
    Bool.false_eq_true,↓reduceIte,g,h,gt,guard,Option.bind_eq_bind,Option.pure_def]
  simp [short,is_pure]

end R5ZFrontEqualFee
