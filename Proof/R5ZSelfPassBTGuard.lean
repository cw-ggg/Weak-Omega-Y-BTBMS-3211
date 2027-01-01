import R5ZSelfPassBTMenu
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZSelfPassBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5ZStableBT R5ZFullBTPair

/-- 任意单列末裸。没有相邻的前列可强制删列。 -/
theorem peel_one (A : Stack) (l : Column) (p : ℕ) :
    Peels A (forest [l ++ [(p,.empty)]]) (forest [l ++ [(p,.empty)]]) := by
  apply Peels.flat (P:=[]) (l:=l) (p:=p) (F:=Tree.empty) _ (.inl rfl)
  apply Strips.done
  rintro ⟨P,c,d,r,_⟩
  have len := congrArg List.length r
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  omega

theorem close_one {A : Stack} {l : Column} {p : ℕ}
    (q : Public (A ++ [l ++ [(p,.empty)]]) A.length)
    (e : PhysBT.complete A.length [] (l ++ [(p,.empty)]) = forest [l ++ [(p,.empty)]]) :
    Closes A (forest [l ++ [(p,.empty)]]) (forest [l ++ [(p,.empty)]]) := by
  apply Closes.flat (P:=[]) (l:=l) (p:=p) (H:=Tree.empty) (.inl rfl)
  have a := Horizontal.on (A:=A) (P:=[]) (c:=l ++ [(p,Tree.empty)]) (by simpa using q)
  rw [e] at a
  exact a

abbrev guardPort : Protect.Port :=
  ⟨1,short 0,I true,(big_ok 1 0 true).2.2,sorted _ _,(big_ok 1 0 true).2.1⟩

theorem cut_paid {g : Protect.Port} {a : Column} {R A : Stack}
    (v : Above g.x g.s g.start.z a) (hit : bill g.x g.s <+: priceRow g.start.z a) :
    Protect.Protected g A (forest (a::R)) Tree.empty := by
  rw [Protect.Protected,(HistGrowth.zero_cut g v R).mpr hit];exact .empty

theorem paid_high : Above guardPort.x guardPort.s guardPort.start.z (pay 1) := by
  refine ⟨(fit_cons.mp fit_old).1.ord,1,rfl,le_rfl,fun _ => ⟨2,?_,by decide +kernel⟩⟩
  · rintro (_|_|_|j) hj <;> first | rfl | omega

theorem paid_prefix : bill guardPort.x guardPort.s <+: priceRow guardPort.start.z (pay 1) :=
  List.prefix_iff_eq_take.mpr (by decide +kernel)

theorem cut : Protect.Protected guardPort [[],cap] old Tree.empty := cut_paid paid_high paid_prefix

theorem pub1 : Public [[],cap] 1 := .next (q:=0) (by decide) (by decide +kernel) .stop

theorem pub2 : Public [[],cap,pay 1] 2 := .next (q:=1) (by decide) (by decide +kernel)
    (.next (q:=0) (by decide) (by decide +kernel) .stop)

theorem pub3 : Public [[],cap,pairRow,pay 2] 3 := .next (q:=2) (by decide) (by decide +kernel)
    (.next (q:=1) (by decide) (by decide +kernel) (.next (q:=0) (by decide) (by decide +kernel) .stop))

theorem body_shift : shift 1 1 old = movedBody := by decide +kernel

theorem projected : Closes [[],cap] (project 1 movedBody) old := by
  rw [←body_shift,project_shift]
  exact close_one (l:=pairRow) (p:=1) pub2 (by decide +kernel)

theorem trial : Introduce [[]] cap due2 old movedBody := by
  refine ⟨old,movedBody,peel_one _ pairRow 1,?_,?_⟩
  · rw [List.length_singleton,body_shift]
    exact no_drop (P:=[]) (l:=R5ZFullBTPair.row 2 0 true) (p:=2) (by decide +kernel)
  have t : receive [[]] cap due2 = [[],cap,pairRow] := by decide +kernel
  rw [t]
  exact close_one (l:=R5ZFullBTPair.row 2 0 true) (p:=2) pub3 (by decide +kernel)

/-- 保护费不限于 D,I。整段都高、首根付满该前额且余下无同胞时，保留段空，试放必写入。 -/
theorem guard_insert {A : Stack} {b a : Column} {R : Stack} {s : List Key} {V : Forest}
    (g : Protect.Port) (x : g.x = A.length) (y : g.s = s)
    (gate : Allowed A.length b (forest (a::R)) s) (formed : Formed (forest (a::R)))
    (hi : top A.length s (a::R) = a::R) (v : Above g.x g.s g.start.z a)
    (hit : bill g.x g.s <+: priceRow g.start.z a) (put : Introduce A b s (forest (a::R)) V) :
    ApplyFee A b s (forest (a::R)) (forest (History.crown A.length b s [] :: V.cols)) := by
  refine .inr ⟨formed,gate,g,x,y,[],V,Tree.empty,?_⟩
  rw [Tree.cols,hi]
  refine ⟨by rw [PhysBT.shift_cols];simp [Tree.empty,Tree.cols],Forest.empty_lt (by simp [forest,Tree.empty]),
    cut_paid v hit,put,.inr ⟨by rintro ⟨_,_,h,_⟩;contradiction,?_⟩⟩
  dsimp only [List.length_nil]
  rw [shift_zero,PhysBT.shift_cols]
  simp [Tree.empty,Tree.cols]

theorem rise : ApplyFee [[]] cap due2 old splitBody := by
  have h := guard_insert (A:=[[]]) (R:=[]) guardPort rfl rfl long_gate.1 fit_old.1
    (by decide +kernel) paid_high paid_prefix trial
  rw [List.length_singleton,show History.crown 1 cap guardPort.s [] = pairRow from match_long 0 true] at h
  exact h
end R5ZSelfPassBT
