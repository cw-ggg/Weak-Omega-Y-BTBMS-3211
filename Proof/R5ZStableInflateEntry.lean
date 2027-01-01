import R5ZStableInflatePass

/-! 一般稳定实头，第一笔最高档的实际判断与两裸路径。 -/
set_option maxHeartbeats 1800000
namespace R5ZStableInflate
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5Z.HistLocal R5ZStableBT
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {d : Forest} {c : Column} {T : Stack} {Y : Forest} {U : Column}

theorem active_two (e : FirstPath c) : PhysBT.send (priceRow 1 c) two = some 0 ∧ Public [[],c] 1 := by
  suffices a : PhysBT.send (priceRow 1 c) two = some 0 from ⟨a,.next (by decide : 0 < 1) a .stop⟩
  obtain ⟨k,l,H,T,rfl,j⟩ := e
  apply send_at
  · simpa using l
  · intro a m;exact congrArg Prod.snd (List.mem_replicate.mp m).2
  simpa using j

theorem first_kind (p : FirstPath c) (a : ∀ e ∈ c, e.1 = 0)
    (ord : Noninc (tokens (priceRow 1 c))) :
    (∃ n, c = bar 0 (n+3)) ∨ ∃ H U, c = (0,H)::U ∧ H ≠ Tree.empty := by
  cases c with
  | nil => obtain ⟨_,_,_,_,e,_⟩ := p;simp at e
  | cons e es =>
    obtain ⟨q,H⟩ := e
    obtain rfl : q = 0 := a _ List.mem_cons_self
    by_cases h : H = Tree.empty
    case neg => exact .inr ⟨H,es,rfl,h⟩
    subst H
    have all : ∀ v ∈ es, v = (0,Tree.empty) := by
      rintro ⟨q,X⟩ m
      obtain rfl : q = 0 := a _ (List.mem_cons_of_mem _ m)
      have e : toLex (0,relKey 1 X) ≤ toLex (0,relKey 1 Tree.empty) :=
        (List.pairwise_cons.mp ord).1 _ (List.mem_map_of_mem (List.mem_map_of_mem m))
      by_cases y : X = Tree.empty
      · rw [y]
      exact (e.not_gt (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,relKey_empty_lt (Forest.empty_lt y)⟩))).elim
    obtain ⟨k,_,X,V,b,g⟩ := p
    have t : X = Tree.empty := by
      have m : (0,X) ∈ (0,Tree.empty)::es := by rw [b];simp
      exact congrArg Prod.snd ((List.mem_cons.mp m).elim id (all _))
    have le : 2 ≤ es.length := by
      have r := congrArg List.length b
      rw [List.length_cons,List.length_append,List.length_replicate,List.length_cons] at r
      have := g.resolve_right (not_not.mpr t);omega
    left;refine ⟨es.length-2,?_⟩
    rw [bar,List.replicate_succ,show es.length-2+2=es.length by omega]
    exact congrArg ((0,Tree.empty)::·) (List.eq_replicate_iff.mpr ⟨rfl,all⟩)

theorem pure_first (s : Noninc (tokens (priceRow 1 ((0,Y)::U)))) (y : Y ≠ Tree.empty) (T : Stack) :
    pureTop 0 [] (forest (((0,Y)::U)::T)) =
      if positivePure (relKey 1 Y) then some [relKey 1 Y] else none := by
  let a := relKey 1 Y
  have pos : Tree.empty < a := relKey_empty_lt (a:=0) (Forest.empty_lt y)
  have b : charge 0 (priceRow 1 ((0,Y)::U)) = a :: firstBill 0 U := by
    change nu (firstBill 0 ((0,Y)::U)) = _
    rw [nu_of_noninc (first_sorted s)];rfl
  have high : two < a :: firstBill 0 U := List.Lex.rel pos
  have diff : ((two.zip (a::firstBill 0 U)).takeWhile fun v => decide (v.1 = v.2)).length = 0 := by
    simp [two,List.zip,pos.ne]
  have clear : nu (two ++ [a]) = [a] := by
    rw [nu_append_singleton,nu_of_noninc (show Noninc two from sorted_fee 2),nuStep];simp [two,pos]
  have no : mark (priceRow 0 []) = none := rfl
  have pay : PhysBT.parent (priceRow 1 ((0,Y)::U)) 0 = some 0 := rfl
  simp only [pureTop,no,Tree.cols,List.head?_cons,Option.bind_some,Option.pure_def,pay,
    b,List.isEmpty_nil,ite_true,high,guard,Option.bind_eq_bind,diff]
  change _ = if positivePure a then some [a] else none
  cases j : positivePure a <;> simp [j,clear]

/-- 挂点 0 的最高档关门或首件正纯，后者的 high 非空当且仅当首列还有第二槽。 -/
theorem first_gate (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d) :
    let R := (decodeHead d).cols.tail
    ∃ c T, R = c::T ∧ Public [[],c] 1 ∧
      ((∃ n, c = bar 0 (n+3)) ∧ pureTop 0 [] (forest R) = none ∨
       ∃ Y U, c = (0,Y)::U ∧ Y ≠ Tree.empty ∧
         pureTop 0 [] (forest R) = (if positivePure (relKey 1 Y) then some [relKey 1 Y] else none) ∧
         (top 0 [relKey 1 Y] R ≠ [] ↔ U ≠ [])) := by
  obtain ⟨c,get,a,p⟩ := first_active u h f
  have b := native_order (decode_std u h f) (R5ZFan.outer 1)
  rw [same_native get (by rfl : (R5ZFan.outer 1).num 0 = 1)] at b
  have hd : (decodeHead d).cols.tail.head? = some c := by rw [List.head?_eq_getElem?];exact get
  obtain ⟨T,eq⟩ := List.head?_eq_some_iff.mp hd
  refine ⟨c,T,eq,(active_two p).2,?_⟩
  rw [eq]
  rcases first_kind p a b with ⟨n,rfl⟩|⟨Y,U,rfl,y⟩
  · exact .inl ⟨⟨n,rfl⟩,no_pure _ _⟩
  refine .inr ⟨_,_,rfl,y,pure_first b y T,?_⟩
  have bill : charge 0 (priceRow 1 ((0,Y)::U)) = relKey 1 Y :: firstBill 0 U := by
    change nu (firstBill 0 ((0,Y)::U)) = _
    rw [nu_of_noninc (first_sorted b)];rfl
  let t := test 0 [relKey 1 Y] 1 ((0,Y)::U)
  have test_eq : t = true ↔ U ≠ [] := by
    unfold t
    rw [test_spec,TestHigh,bill]
    have pay : PhysBT.parent (priceRow 1 ((0,Y)::U)) 0 = some 0 := rfl
    rw [pay];cases U with
    | nil => simp [firstBill,keys,priceRow]
    | cons v U =>
      obtain ⟨q,V⟩ := v
      obtain rfl : q = 0 := a _ (.tail _ (.head _))
      exact iff_of_true (.inr (List.Lex.cons List.Lex.nil)) (by simp)
  change (if t then _ :: spanHigh 0 [relKey 1 Y] 2 T else []) ≠ [] ↔ _
  simp [test_eq]

end R5ZStableInflate
