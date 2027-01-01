import R5ZFrontEqualFeeMenu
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

/-- 两件价不同，所以在任何当前表上都不能作为重复纯口跳过。 -/
theorem pair_open {h : Key} (different : h ≠ D k) (E : Forest) :
    Allowed 1 (firstRow k) E [D k,h] := by
  refine ⟨?_,fun _ e => ?_⟩
  · rw [port,if_neg]
    · rw [R5Z.BT.g,rest,end_cursor];rfl
    rw [hit,end_cursor,first_key]
    change nu (short k) ≠ [D k,h]
    rw [nu_of_noninc (small_ok 0 k).1];simp [short]
  obtain ⟨d,n,l,_⟩ := R5Z.HistEntry.purePower e
  have y := congrArg List.length l
  simp only [List.length_replicate,List.length_cons,List.length_nil] at y
  obtain rfl : n = 1 := by omega
  change [D k,h] = [d,d] at l
  simp only [List.cons.injEq] at l
  exact different (l.2.1.trans l.1.symm)

theorem crown_bill {h : Key} (ok : KeyOK 1 (D k::h::s)) :
    priceRow 2 (crown 1 (firstRow k) (D k::h::s) []) = bill 1 (D k::h::s) := by
  change priceRow 2 (headColumn 1 2 (firstRow k) (D k::h::s)) = _
  rw [head_relative (y:=2) (by decide) _ ok.2.2,reply,rest,end_cursor,first_key];simp

theorem high_prefix {h : Key} (ok : KeyOK 1 (D k::h::s)) (lt : t < D k::h::s) (R : Stack) :
    top 1 t (crown 1 (firstRow k) (D k::h::s) []::R) ≠ [] := by
  have e : test 1 t 2 (crown 1 (firstRow k) (D k::h::s) []) = true := by
    rw [test_spec];right;rw [crown_bill ok,charge]
    have eq : (bill 1 (D k::h::s)).takeWhile (fun u => u.1 == 1) = bill 1 (D k::h::s) := by
      have y := List.takeWhile_append_of_pos (l₁:=bill 1 (D k::h::s)) (l₂:=[])
        (p:=fun u => u.1 == 1) (by intro a m;obtain ⟨_,_,rfl⟩ := List.mem_map.mp m;rfl)
      simpa only [List.append_nil,List.takeWhile_nil] using y
    rw [eq,amount,keys_bill,nu_of_noninc ok.1];exact lt
  change (if test 1 t 2 _ then _ :: spanHigh 1 t 3 R else []) ≠ []
  rw [if_pos e];simp

/-- 单列入场，任意长的成功菜单。首两笔真价已在原清单上，若冠更长，
    就要对两列再作有效写入，违反 `putFee` 对真动作的形状检查。 -/
theorem fixed_width (ord : Noninc (tokens (priceRow 2 (copy 0 (start k u)))))
    (off : pureTop 1 (firstRow k) (forest [copy 0 (start k u)]) = none)
    (small : shallow [copy 0 (start k u)] = true)
    (run : putMenu 1 (firstRow k) [copy 0 (start k u)] = some V) :
    V = [copy 0 (start k u)] ∨ ∃ c, c.length = 2 ∧ c <+: copy 0 (start k u) ∧
      V = [c,copy 1 (copy 0 (start k u))] := by
  delta putMenu at run
  rw [actual_keys small] at run
  rcases after_write _ (menu_order _ _) run with e|⟨s,m,gate,pre,rfl,after⟩
  · exact .inl e
  have ok := menu_ok m
  cases s with
  | nil => exact (List.not_lt_nil _ ok.2.1).elim
  | cons d s =>
    have first := pre
    rw [charged_head] at first
    obtain rfl : d = D k := congrArg Prod.snd (List.cons_prefix_cons.mp first).1
    cases s with
    | nil => exact (Bool.false_ne_true ((hit_short k).symm.trans gate.1)).elim
    | cons h s =>
      have init : [D k,h] <+: D k::h::s := ⟨s,rfl⟩
      have pair : bill 1 [D k,h] <+: priceRow 2 (copy 0 (start k u)) := (init.map _).trans pre
      have diff : h ≠ D k := by rintro rfl;exact repeated ord pair off
      have good : KeyOK 1 [D k,h] := ⟨ok.1.sublist init.sublist,List.Lex.rel (R5ZFullBTPair.d_pos k),
        fun d n => ok.2.2 _ (init.subset n)⟩
      cases s with
      | nil =>
        refine .inr ⟨_,?_,paid ok pre,rfl⟩
        simpa only [priceRow,bill,List.length_map,List.length_cons,List.length_nil] using
          congrArg List.length (crown_bill ok)
      | cons q s =>
        have lt : [D k,h] < D k::h::q::s := List.Lex.cons (List.Lex.cons List.Lex.nil)
        exact (high_prefix ok lt _ (after _ (listed good pair []) lt (pair_open diff _))).elim

end R5ZFrontEqualFee
