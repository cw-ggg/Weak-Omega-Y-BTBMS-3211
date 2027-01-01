import R5ZStableCrownBTUndo
set_option maxHeartbeats 1800000
namespace R5ZStableCrownBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5ZStableInflate
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {d D W V J H K : Forest} {s : List Key} {R P T B : Stack} {a c l : Column} {z p q x : ℕ}
open R5ZStableBT (decodeHead stable decode_std)

/-- 末降只多用旧号 0，在任何同层首父 p 的禁用区间以外。 -/
theorem clear_nudge (old : Clear p z D.cols) (a : Nudge 0 s x D V) : Clear p z V.cols := by
  by_cases l : p+1 ≤ z
  case neg => intro B c G v q F m;omega
  let n := z-(p+1)
  let g := fun q : ℕ => if q ≤ p then q else q-n
  let j := shiftVal (p+1) n ∘ g
  have fixed : Tree.map j D = D := by
    apply map_fixed (z:=z)
    intro B c G v q F m
    have old' := old
    unfold Clear at old';rw [unpack] at old'
    have y := old' _ _ _ v _ _ m
    simp only [j,Function.comp_apply,g,n,shiftVal];split_ifs <;> omega
  have same : Tree.map j V = V := by
    obtain ⟨U,b,t,h,r⟩ := a.layout 0
    change gword D = _ at h
    change gword V = _ at r
    have e := congrArg gword fixed
    rw [gword_map,h,List.map_append,List.map_singleton] at e
    apply gword_injective
    rw [gword_map,r,List.map_append,List.map_singleton,(List.append_singleton_inj.mp e).1]
    obtain ⟨i,k,y⟩ := b
    change y = ↑(0:ℕ) at t;subst y
    have zero : j 0 = 0 := by simp [j,g,shiftVal]
    change U ++ [toLex (i,toLex (k,(↑(j 0) : WithBot ℕ)))] = _
    rw [zero];rfl
  apply intervalClear (D:=Tree.map g V) _ l
  rw [shift,treeMap_map,unpack];exact same

theorem trial_diff (n : Nudge 0 s 2 D V) (sc : Scanned 1 s V.cols) :
    ∃ P a c, D = forest (P ++ [a]) ∧ V = forest (P ++ [c]) ∧
      (∀ p, paysFirst c p → paysFirst a p) ∧
      ∀ (U : Stack) z, z+U.length=2+P.length →
        Nudge 0 s z (forest (U ++ [a])) (forest (U ++ [c])) := by
  cases n with
  | @bare _ P l b =>
    refine ⟨P,_,_,rfl,rfl,?_,?_⟩
    · intro p pay
      cases l with
      | nil =>
        have high := test_below (sc P _ [] rfl)
        contradiction
      | cons => exact pay
    intro U z e;exact .bare (by rw [e];exact b)
  | @inner _ p P l H K b =>
    refine ⟨P,_,_,rfl,rfl,?_,?_⟩
    · intro q pay;cases l <;> exact pay
    intro U z e;exact .inner (by rw [e];exact b)

theorem trial_order (ord : Orderly 2 D) (sc : Scanned 1 s V.cols) (a : Drops 0 s 2 D V) : Orderly 2 V := by
  rcases a with n|⟨_,rfl⟩
  · obtain ⟨P,c,v,rfl,rfl,pay,small⟩ := trial_diff n sc
    intro B b T eq p f
    rcases locate eq with ⟨U,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨U,_,y⟩
    · have old := ord B b (U ++ [c]) (by simp [Tree.cols]) p f
      exact clear_nudge (D:=forest (b::U ++ [c])) old (small (b::U) (2+B.length) (by simp;omega))
    · exact clear_nudge (D:=forest [c]) (ord B c [] rfl p (pay p f)) (small [] (2+B.length) rfl)
    simp at y
  exact ord

theorem lower_rank (rank : Ranked z (P ++ [a])) (pay : ∀ p, paysFirst c p → paysFirst a p)
    (le : PhysBT.single c ≤ PhysBT.single a) : Ranked z (P ++ [c]) := by
  induction P generalizing z with
  | nil => rw [List.nil_append,ranked_cons];simp [Ranked,Later]
  | cons b P ih =>
    obtain ⟨l,r⟩ := ranked_cons.mp rank
    refine ranked_cons.mpr ⟨?_,ih r⟩
    intro x f U v T e m
    rcases locate e with ⟨W,rfl,_⟩|⟨rfl,rfl,rfl⟩|⟨W,_,y⟩
    · exact l x f U v (W ++ [a]) (by simp) m
    · exact ((price_le _ _ _).mp le).trans (l x f U a [] rfl (pay x m))
    simp at y

theorem trial_rank (fit : Fit 2 D) (rank : Ranked 2 D.cols) (sc : Scanned 1 s V.cols)
    (a : Drops 0 s 2 D V) : Ranked 2 V.cols := by
  rcases a with n|⟨_,rfl⟩
  · have lt := (nudge_fit n fit).2
    obtain ⟨P,c,v,rfl,rfl,pay,_⟩ := trial_diff n sc
    exact lower_rank (P:=P) rank pay (le_of_not_gt fun e => lt.not_ge (same_prefix P e).le)
  exact rank

theorem shift_order (l : x ≤ z) (ord : Orderly z D) (n : ℕ) : Orderly (z+n) (shift x n D) := by
  intro P a T e p pay
  rw [PhysBT.shift_cols] at e
  obtain ⟨U,c,R,h,rfl,rfl,rfl⟩ := split_map e
  obtain ⟨q,f,rfl⟩ := first_mapped pay
  rw [List.length_map,show z+n+U.length=z+U.length+n by omega]
  exact pushClear (by omega) (ord _ _ _ h q f) n

theorem root_order (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d) :
    Orderly 1 (forest (decodeHead d).cols.tail) ∧ Ranked 1 (decodeHead d).cols.tail := by
  rw [← root_body u h]
  have r := native_ranked (decode_std u h f) (root_stack d) (root_get d)
  rw [root_body u h] at r
  exact ⟨native_orderly (decode_std u h f) (root_stack d) (root_get d),r⟩

theorem suffix_rank (k : KeyOK 0 s) (fit : Fit 1 (forest D.cols))
    (rank : Ranked 1 D.cols) (e : P = top 0 s D.cols)
    (lay : D.cols = P ++ (shift 1 P.length W).cols) : Ranked 1 W.cols ∧
    ∀ B a T, W.cols = B ++ a::T → paysFirst a 0 →
      tokens (priceRow (1+B.length) a) ≤ tokens (priceRow 1 (headColumn 0 1 [] s)) := by
  have r : Ranked 1 W.cols := by
    rw [lay,PhysBT.shift_cols] at rank
    exact ranked_unmove le_rfl (ranked_drop rank)
  refine ⟨r,?_⟩
  intro B a T eq paid
  cases B with
  | nil => exact (price_le _ _ _).mp (first_low k fit e lay eq)
  | cons c B =>
    have t := (suffix_fit fit lay).2
    rw [← unpack W,eq] at t
    have m := (fit_cons.mp t).1
    obtain ⟨v,l,rfl⟩ := List.exists_cons_of_ne_nil m.live
    have g : paysFirst (v::l) 0 := congrArg some (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (m.ear v List.mem_cons_self)))
    have q := (ranked_cons.mp (show Ranked 1 ((v::l)::B ++ a::T) by rw [eq] at r;exact r)).1 0 g B a T rfl paid
    rw [show 1+((v::l)::B).length=1+1+B.length by simp;omega]
    exact q.trans ((price_le _ _ _).mp (first_low k fit e lay eq))

theorem joined_rank (k : KeyOK 0 s) (fit : Fit 2 V) (sc : Scanned 1 s V.cols)
    (rank : Ranked 2 V.cols) (wr : Ranked 1 W.cols)
    (cap : ∀ B a T, W.cols = B ++ a::T → paysFirst a 0 →
      tokens (priceRow (1+B.length) a) ≤ tokens (priceRow 1 (headColumn 0 1 [] s))) :
    Ranked 1 (headColumn 0 1 [] s :: (V.cols ++ (shift 1 (V.cols.length+1) W).cols)) := by
  let a := headColumn 0 1 [] s
  let L := a::V.cols
  have v : Ranked 1 L := by
    refine ranked_cons.mpr ⟨?_,rank⟩
    intro p f B c T e pay
    have le := first_ge (test_below (sc _ _ _ e)) pay
    have u := first_lt (reply_earlier (by simp [Earlier] : Earlier 0 []) k.2.2) f
    omega
  change Ranked 1 (L ++ (shift 1 L.length W).cols)
  rw [PhysBT.shift_cols]
  apply ranks_concat v (ranked_move le_rfl wr _)
  intro U b R e y m B c T g pay
  obtain ⟨P,t,S,w,rfl,rfl,rfl⟩ := split_map g
  obtain ⟨p,l,rfl⟩ := first_mapped pay
  cases U with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    have lt := first_lt (reply_earlier (by simp [Earlier] : Earlier 0 []) k.2.2) m
    have hp : p = 0 := by rw [shiftVal] at lt;split at lt <;> omega
    subst p
    rw [List.length_map,show 1+L.length+P.length=1+P.length+L.length by omega]
    change _ ≤ tokens (priceRow (0+1) (headColumn 0 (0+1) [] s))
    rw [← place_price L.length (reply_earlier (by simp [Earlier] : Earlier 0 []) k.2.2)]
    exact (price_shift_le (Nat.le_add_right 1 _) (show 1 ≤ 0+1 by decide) _ _ _).mpr (cap _ _ _ w l)
  | cons d U =>
    have u : V.cols = U ++ b::R := (List.cons.inj e).2
    have lo := first_ge (test_below (sc _ _ _ u)) m
    have hi := first_lt (row_at fit.2 u).1 m
    have len : L.length = 1+U.length+1+R.length := by simp [L,u];omega
    rw [shiftVal] at lo hi;split at lo <;> split at hi <;> omega

theorem joined_order (v : Orderly 2 V) (w : Orderly 1 W) (c : Column) :
    Orderly 1 (forest ((c :: V.cols) ++ (shift 1 (V.cols.length+1) W).cols)) := by
  apply orderAppend (D:=forest (c::V.cols)) (H:=W) _ w (by intros;omega)
  intro P b T e p f
  cases P with
  | nil => intro B a H y q G m;simp;omega
  | cons a P =>
    rw [show 1+(a::P).length=2+P.length by simp;omega]
    exact v _ _ _ (List.cons.inj e).2 _ f

theorem shift_legal (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (gate : pureTop 0 [] (forest (decodeHead d).cols.tail) = some s)
    (step : RootShift s (forest (decodeHead d).cols.tail) J) : Orderly 1 J ∧ Ranked 1 J.cols := by
  obtain ⟨ord,rank⟩ := root_order u h f
  have k := root_key u h f gate
  have fit := original_fit u h f
  simp only [RootShift,show (forest (decodeHead d).cols.tail).cols = (decodeHead d).cols.tail from rfl] at step
  split at step
  · subst J;exact ⟨ord,rank⟩
  obtain ⟨W,V,w,drop,v⟩ := step
  let P := top 0 s (decodeHead d).cols.tail
  have lay : (decodeHead d).cols.tail = P ++ (shift 1 P.length W).cols := by
    rw [w];exact (divide _ _ _).symm
  obtain ⟨r,cap⟩ := suffix_rank (D:=forest (decodeHead d).cols.tail) k fit rank rfl lay
  have tail := Orderly.back le_rfl (ord.part (P:=P) (F:=shift 1 P.length W)
    (by rw [lay];exact List.prefix_refl _))
  rcases v with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact ⟨tail,r⟩
  have sub : P <+: (decodeHead d).cols.tail := ⟨_,lay.symm⟩
  have op := ord.part (P:=[]) (F:=forest P) sub
  have rp := ranked_prefix rank sub
  have ft := (suffix_fit (D:=forest (decodeHead d).cols.tail) fit lay).1
  obtain ⟨n,sc⟩ := trial k ft (scanned _ _ _) drop
  have vr := trial_rank ((fit_shift (by decide : 0 ≤ 1)).mpr ft)
    (by rw [PhysBT.shift_cols];exact ranked_move (by decide : 0 ≤ 1) rp 1) sc drop
  exact ⟨joined_order (trial_order (shift_order (by decide : 0 ≤ 1) op 1) sc drop) tail _,
    joined_rank k n sc vr r cap⟩

theorem legal (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (step : RootTop (decodeHead d) J) : Fit 1 (forest J.cols.tail) ∧
      Orderly 1 (forest J.cols.tail) ∧ Ranked 1 J.cols.tail := by
  refine ⟨(root_back u h f step).2,?_⟩
  have act := step.2.2
  cases gate : pureTop 0 [] (forest (decodeHead d).cols.tail) with
  | none => rw [gate] at act;change J = _ at act;subst J;exact root_order u h f
  | some s =>
    rw [gate] at act
    obtain ⟨G,g,rfl⟩ := act
    change Orderly 1 (forest G.cols) ∧ Ranked 1 G.cols
    rw [unpack];exact shift_legal u h f gate g
end R5ZStableCrownBT
