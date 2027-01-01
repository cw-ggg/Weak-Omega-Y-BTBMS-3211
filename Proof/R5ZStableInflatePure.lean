import R5ZStableInflate

/-! 首列正纯且有低槽的实际稳定实头。 -/
set_option maxHeartbeats 3000000
namespace R5ZStableInflate.Pure
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT R5ZRaisedBT
abbrev high (p : ℕ) : Column := [(p,forest [bar (p+1) 2]),(p,Tree.empty)]
abbrev input := forest [[],high 0]
abbrev name := encodeHead input
abbrev key := [pureFee 1]
abbrev lead : Column := [(0,forest [bar 1 2])]
abbrev output := forest [[],lead,high 1]

open R5WReselectReview (Cut)
open R5WEqualityWindow (term earlier)
open R5ZFan (Strong strong_raw doubleRoot lift lift_block)
open R5ZSupportBT (Native)

theorem native : Native input := by
  let a : Cut := ⟨term 1,earlier 1⟩
  have start : a.val.val = limitAt 1 := R5WEqualityWindow.forest 1
  have go (x : Cut) (n : ℕ) : (R5PointAnchor.child x n).val.val = (expand x.val.val n).getD Tree.empty := by
    rw [R5PointAnchor.expand];rfl
  refine ⟨[1,0,1,0,0,1,0].foldl R5PointAnchor.child a,?_⟩
  simp only [List.foldl_cons,List.foldl_nil,go,start]
  let a₁ := forest [[],[(0,forest [bar 1 2,[(1,Tree.empty),(0,forest [bar 3 2])]])]]
  let a₂ := forest [[],[(0,forest [bar 1 2,[(1,Tree.empty),(0,Tree.empty)]])]]
  let a₃ := forest [[],[(0,forest [bar 1 2,bar 1 1,[(3,forest [bar 4 2])]])]]
  let a₄ := forest [[],[(0,forest [bar 1 2,bar 1 1,bar 3 1])]]
  let a₅ := forest [[],[(0,forest [bar 1 2,bar 1 1])]]
  let a₆ := forest [[],lead ++ lead]
  have e0 : (expand (limitAt 1) 1).getD Tree.empty = a₁ := by
    rw [expand,show tailLayer (limitAt 1) = 1 by rfl']
    rw [show (limitAt 1).cols = [] :: [(0,forest [bar 1 2,bar 1 2])] :: [] by rfl]
    simp only [Int.toNat_one,show ¬ (1:ℤ)<0 by decide, ↓reduceIte,show isSpecial (limitAt 1) 1 = false by rfl,show rootLayer (limitAt 1) (rootAt (limitAt 1) 1) 1 = some (0,1) by rfl]
    rw [show rootAppendingStart ((Tree.cols (skipLayers (limitAt 1) 0)).getD 1 []) (rootAt (limitAt 1) 1)
          ((Tree.cols (skipLayers (skipLayers (limitAt 1) 0) (1 - 0))).getLast?.getD []) (tailNum (limitAt 1) 1) = 0 by
          change scanCount [_] [_] = 0
          rw [scanCount.eq_3]
          exact scanCount.eq_2 _ _]
    simp [limitAt,Tree.cols,iterDown,replaceAt,mapLast,skipLayers,nextLayer,lastEntry?,List.getLast?,rootAt,tailNum,leftCount,ascendReplace]
    rfl
  have e1 : (expand a₁ 0).getD Tree.empty = a₂ := by
    rw [expand,show tailLayer a₁ = 2 by rfl']
    simp [a₁,a₂,bar,Tree.cols,iterDown,replaceAt,mapLast,skipLayers,nextLayer,lastEntry?,List.getLast?,rootAt,tailNum,leftCount,isSpecial,rootLayer,rootLayerAux]
    repeat' first | refine And.intro ?_ ?_ | rfl
  have e2 : (expand a₂ 1).getD Tree.empty = a₃ := by
    rw [expand,show tailLayer a₂ = 1 by rfl']
    simp [a₂,a₃,bar,Tree.cols,iterDown,replaceAt,mapLast,skipLayers,nextLayer,lastEntry?,List.getLast?,rootAt,tailNum,leftCount,ascendReplace,isSpecial,rootLayer,rootLayerAux]
    repeat' first | refine And.intro ?_ ?_ | rfl
  have e3 : (expand a₃ 0).getD Tree.empty = a₄ := by
    rw [expand,show tailLayer a₃ = 2 by rfl']
    simp [a₃,a₄,bar,Tree.cols,iterDown,replaceAt,mapLast,skipLayers,nextLayer,lastEntry?,List.getLast?,rootAt,tailNum,leftCount,isSpecial,rootLayer,rootLayerAux]
    repeat' first | refine And.intro ?_ ?_ | rfl
  have e4 : (expand a₄ 0).getD Tree.empty = a₅ := by
    rw [expand,show tailLayer a₄ = 1 by rfl']
    simp [a₄,a₅,bar,Tree.cols,iterDown,replaceAt,mapLast,skipLayers,nextLayer,lastEntry?,List.getLast?,rootAt,leftCount,isSpecial,rootLayer,rootLayerAux]
    repeat' first | refine And.intro ?_ ?_ | rfl
  have e5 : (expand a₅ 1).getD Tree.empty = a₆ := by
    rw [expand,show tailLayer a₅ = 1 by rfl']
    rfl
  have e6 : (expand a₆ 0).getD Tree.empty = input := by
    rw [expand,show tailLayer a₆ = 1 by rfl']
    simp [a₆,lead,bar,Tree.cols,iterDown,replaceAt,mapLast,skipLayers,nextLayer,lastEntry?,List.getLast?,rootAt,tailNum,leftCount,isSpecial,rootLayer,rootLayerAux]
    repeat' first | refine And.intro ?_ ?_ | rfl
  rw [e0,e1,e2,e3,e4,e5,e6]

theorem stable_name : stable name = true := by decide +kernel

theorem real_name : R5ZZoneBTRun.RealHead name := by
  obtain ⟨x,g⟩ := native
  have l : lift input = name := lift_same (R5ZStableBT.stable_iff.mp stable_name)
  have s : Strong input := R5ZPaste.plain_iff.mp (by decide +kernel)
  have n : doubleRoot ∉ input.cols := by decide +kernel
  rw [g] at l s n
  exact ⟨⟨l ▸ lift_block ((strong_raw x).mp s).1,.inr ⟨x,s,n,l.symm⟩⟩,by decide +kernel⟩

theorem finite_name : R5ZRenameBT.FiniteLeaves name := by
  intro a m
  obtain ⟨v,m,_⟩ := R5ZBTZone.mem_atoms.mp m
  have n : R5ZBTZone.names name = [] := by decide +kernel
  rw [n] at m;contradiction

theorem trial : Drops 0 key 2 (shift 0 1 (forest [high 0])) (forest [high 1]) := by
  rw [show shift 0 1 (forest [high 0]) = forest [high 1] by rfl]
  refine .inr ⟨?_,rfl⟩
  rintro ⟨V,v⟩
  generalize e : forest [high 1] = A at v
  cases v with
  | bare b =>
    unfold lastBit at e
    obtain ⟨rfl,y⟩ := List.append_singleton_inj.mp (show [] ++ [high 1] = _ from Tree.node.inj e)
    change [(1,forest [bar 2 2])] ++ [(1,Tree.empty)] = _ at y
    obtain ⟨rfl,_⟩ := List.append_singleton_inj.mp y
    exact (show key < amount (priceRow 2 (high 1)) by decide +kernel).not_ge b
  | inner t =>
    unfold lastBit at e
    obtain ⟨rfl,y⟩ := List.append_singleton_inj.mp (show [] ++ [high 1] = _ from Tree.node.inj e)
    change [(1,forest [bar 2 2])] ++ [(1,Tree.empty)] = _ at y
    obtain ⟨rfl,w⟩ := List.append_singleton_inj.mp y
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj w
    obtain ⟨_,_,_,g,_⟩ := t.layout 0
    simp [gwordAt,gwordCols,Tree.empty] at g

/-- 逆向最高档首笔删去整棵。反查时重新读门、两次 high、投影和再试放，尾段为空。 -/
def UndoTree (E F : Forest) : Prop := ∃ s c R P,
  E = forest ([]::c::R) ∧ pureTop 0 [] (forest (c::R)) = some s ∧
  top 0 s (c::R) = [] ∧ c = headColumn 0 1 [] s ∧ top 1 s R = R ∧
  project 0 (forest R) = forest P ∧ P ≠ [] ∧
  Drops 0 s 2 (shift 0 1 (forest P)) (forest R) ∧ F = forest ([]::P)

theorem undo_once {E F G : Forest} (a : UndoTree E F) (b : UndoTree E G) : F = G := by
  obtain ⟨_,_,_,_,rfl,_,_,_,_,p,_,_,rfl⟩ := a
  obtain ⟨_,_,_,_,e,_,_,_,_,q,_,_,rfl⟩ := b
  obtain ⟨_,rfl⟩ := List.cons.inj (List.cons.inj (Tree.node.inj e)).2
  rw [Tree.node.inj (p.symm.trans q)]

/-- 整段被选时，不必假设投影、可逆、试放等于原冠或反向成功。
  后两次 high 和重读的门都只检验插入后的实表。 -/
theorem undo_full {s : List Key} {P R : Stack} {c : Column}
    (gate : pureTop 0 [] (forest P) = some s) (all : top 0 s P = P) (ne : P ≠ [])
    (lead_eq : c = headColumn 0 1 [] s) (drop : Drops 0 s 2 (shift 0 1 (forest P)) (forest R))
    (again : pureTop 0 [] (forest (c::R)) = some s) (stop : top 0 s (c::R) = [])
    (inside : top 1 s R = R) :
    RootTop (forest ([]::P)) (forest ([]::c::R)) ∧
    ∀ E, UndoTree (forest ([]::c::R)) E ↔ E = forest ([]::P) := by
  have inv : UndoTree (forest ([]::c::R)) (forest ([]::P)) :=
    ⟨s,c,R,P,rfl,again,stop,lead_eq,inside,drop.landing.cancel,ne,drop,rfl⟩
  refine ⟨⟨rfl,rfl,?_⟩,fun _ => ⟨fun t => undo_once t inv,by rintro rfl;exact inv⟩⟩
  simp only [Tree.cols,List.tail_cons,gate]
  refine ⟨forest (c::R),?_,rfl⟩
  simp only [RootShift,Tree.cols,all,if_neg ne]
  refine ⟨Tree.empty,forest R,?_,drop,.inr ⟨?_,?_⟩⟩
  · have e := divide 0 s P
    rw [all] at e
    have nil : bottom 0 s P = [] := List.append_cancel_left (e.trans (List.append_nil P).symm)
    rw [nil];rfl
  · rintro ⟨_,_,e,_⟩;contradiction
  rw [lead_eq];simp [Tree.cols,Tree.empty,shift]
  rfl

theorem both : RootTop (decodeHead name) output ∧ ∀ E, UndoTree output E ↔ E = decodeHead name := by
  rw [show decodeHead name = input from decode_encode rfl]
  exact undo_full (P:=[high 0]) (R:=[high 1]) (c:=lead) (s:=key) (by decide +kernel)
    (by decide +kernel) (by simp) (by decide +kernel) trial (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem changed : (∀ J, RootTop (decodeHead name) J ↔ J = output) ∧
    output ≠ decodeHead name ∧ (∀ E, UndoTree output E ↔ E = decodeHead name) := by
  refine ⟨fun J => ⟨fun t => (first_apply real_name stable_name finite_name).unique t both.1,
    by rintro rfl;exact both.1⟩,?_,both.2⟩
  rw [show decodeHead name = input from decode_encode rfl]
  decide +kernel

end R5ZStableInflate.Pure
