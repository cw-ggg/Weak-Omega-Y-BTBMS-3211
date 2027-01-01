import R5ZCheckOrder
import R5ZCheckSeeds

/-!
高种子及裸尾分量在双向压紧中的标准性和换算。
非空高种子 `[1,d+3]` 的记录次数、普通费用次数均为 `d+1`。
-/
set_option maxHeartbeats 1200000
namespace R5ZCheck.Retier
open R5ZCheck.Seeds R5ZCheck.Chunks
open R5Translator (EqualRank)

def tier (d : ℕ) := if d = 0 then 0 else d+1

def grades (qs : List Key) := qs.map (fun p => tier p.1)

def changeKey (f : ℕ → ℕ) (q : Key) : Key := (f (tier q.1)-1,q.2)

def mapped (f : ℕ → ℕ) (qs : List Key) := qs.map (changeKey f)

def tight (qs : List Key) := mapped (Gaps.image (grades qs)) qs

theorem tier_lt (d e : ℕ) : tier d < tier e ↔ d < e := by
  unfold tier;split_ifs <;> omega

theorem used {qs : List Key} {q : Key} (h : q ∈ qs) : tier q.1 ∈ Gaps.grid (grades qs) :=
  (Gaps.supported _).mpr (.inr (.inr (List.mem_map.mpr ⟨q,h,rfl⟩)))

theorem fixed_zero (ls : List ℕ) : Gaps.image ls 0 = 0 := by
  have e := Gaps.roundtrip true ((Gaps.supported ls).mpr (.inl rfl))
  unfold Gaps.expand at e;omega

theorem kept {qs : List Key} {q : Key} (h : q ∈ qs) :
    tier (changeKey (Gaps.image (grades qs)) q).1 = Gaps.image (grades qs) (tier q.1) := by
  by_cases z : q.1 = 0
  · simp [changeKey,tier,z,fixed_zero]
  have u := (Gaps.order ((Gaps.supported (grades qs)).mpr (.inr (.inl rfl))) (used h)).mpr
    (show 1 < tier q.1 from by simp [tier,z];omega)
  have v := (Gaps.order ((Gaps.supported (grades qs)).mpr (.inl rfl))
    ((Gaps.supported (grades qs)).mpr (.inr (.inl rfl)))).mpr (by decide)
  change tier (Gaps.image _ (tier q.1)-1) = _
  have b : 1 < Gaps.image (grades qs) (tier q.1) := by omega
  rw [tier,if_neg (by omega),Nat.sub_add_cancel (by omega)]

theorem restore (bt : Bool) (qs : List Key) :
    mapped (Gaps.expand bt (grades qs)) (tight qs) = qs := by
  unfold tight mapped
  rw [List.map_map]
  refine ((List.map_inj_left (g := id) (l := qs)).mpr ?_).trans (List.map_id _)
  intro q h
  change (Gaps.expand bt (grades qs) (tier (changeKey _ q).1)-1,q.2) = q
  rw [kept h,Gaps.roundtrip bt (used h)]
  refine Prod.ext ?_ rfl
  change tier q.1 - 1 = q.1
  unfold tier;split <;> omega

theorem tail_lt {m n : ℕ} (h : m < n) : List.replicate m 2 < List.replicate n 2 := by
  induction m generalizing n with
  | zero => obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0);exact .nil
  | succ m ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact .cons (ih (by omega))

theorem strict {q p : Key} (h : Order.Before q.1 q.2 p.1 p.2) : word q < word p := by
  have small : ∀ x : Key, x.1 = 0 → word x < [1,3] := by
    rintro ⟨k,n⟩ rfl'
    change k = 0 at rfl'
    rw [rfl']
    cases n with
    | zero => exact .cons .nil
    | succ n => exact .cons (.rel (by decide))
  rcases h with u | ⟨e,u⟩
  · have v : p.1 ≠ 0 := by omega
    by_cases a : q.1 = 0
    · apply (small _ a).trans
      rw [word,if_neg v];exact .cons (.rel (by omega))
    rw [word,word,if_neg v,if_neg a];exact .cons (.rel (by omega))
  rw [word,word,e]
  exact List.Lex.append_left _ (tail_lt u) _

theorem lt_iff (q p : Key) : word q < word p ↔ Order.Before q.1 q.2 p.1 p.2 := by
  refine ⟨fun h => ?_,strict⟩
  by_contra u
  have v : q ≠ p := fun e => h.ne (congrArg _ e)
  have w : Order.Before p.1 p.2 q.1 q.2 := by
    have : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun t => v (Prod.ext t.1 t.2)
    unfold Order.Before at *;omega
  exact h.not_ge (strict w).le

theorem lt_tight {qs : List Key} {q p : Key} (h : q ∈ qs) (k : p ∈ qs) :
    word (changeKey (Gaps.image (grades qs)) q) < word (changeKey (Gaps.image (grades qs)) p) ↔
    word q < word p := by
  have a : (changeKey (Gaps.image (grades qs)) q).1 <
      (changeKey (Gaps.image (grades qs)) p).1 ↔ q.1 < p.1 := by
    rw [← tier_lt,kept h,kept k,Gaps.order (used h) (used k),tier_lt]
  have b : (changeKey (Gaps.image (grades qs)) p).1 <
      (changeKey (Gaps.image (grades qs)) q).1 ↔ p.1 < q.1 := by
    rw [← tier_lt,kept h,kept k,Gaps.order (used k) (used h),tier_lt]
  rw [lt_iff,lt_iff]
  unfold Order.Before
  simp only [changeKey] at *
  omega

theorem sorted (qs : List Key) : Sorted (tight qs) ↔ Sorted qs := by
  rw [Sorted,Sorted,tight,mapped,List.pairwise_map]
  constructor
  · exact fun e => e.imp_of_mem fun h k j => le_of_not_gt (mt (lt_tight h k).mpr j.not_gt)
  exact fun e => e.imp_of_mem fun h k j => le_of_not_gt (mt (lt_tight h k).mp j.not_gt)

theorem ordinary (qs : List Key) :
    ValidB (table (tight qs)).2 ↔ ValidB (table qs).2 := by
  rw [(native _).2.1,(native _).2.1,sorted]

theorem weak (qs : List Key) :
    ValidY (table (tight qs)).1 ↔ ValidY (table qs).1 := by
  rw [(native _).1,(native _).1,sorted]

theorem ranks (qs : List Key) :
    EqualRank (table (tight qs)).1 (table (tight qs)).2 ↔
      EqualRank (table qs).1 (table qs).2 := by
  rw [(native _).2.2,(native _).2.2,sorted]

def weakKeys (w : List ℕ) := (Outer.chunks 1 w).map readY

def ordinaryKeys (x : BTBMS.Forest) := (Outer.components x).map readB

theorem weakKeys_table (qs : List Key) : weakKeys (table qs).1 = qs := by
  rw [weakKeys,table,Outer.chunksY (Outer.principal support (available qs)),List.map_map,List.map_map]
  exact ((List.map_inj_left (g := id) (l := qs)).mpr fun q _ => readY_word q).trans (List.map_id qs)

theorem ordinaryKeys_table (qs : List Key) : ordinaryKeys (table qs).2 = qs := by
  rw [ordinaryKeys,table,Outer.chunksB (Outer.principal support (available qs)),List.map_map,List.map_map]
  exact ((List.map_inj_left (g := id) (l := qs)).mpr fun q _ => readB_forest q).trans (List.map_id qs)

/-- 对各自输入先验证给定的形状，按实际等级压紧，调用原始表达式上的转换器，
再对另一侧输出单独分块，将读取的各档按对应切口还原。 -/
def toB (w : List ℕ) : Option BTBMS.Forest :=
  let l := weakKeys w
  if (table l).1 = w then
    (convert.toOrdinary (table (tight l)).1).map fun x =>
      (table (mapped (Gaps.expand false (grades l)) (ordinaryKeys x))).2
  else none

def toY (x : BTBMS.Forest) : Option (List ℕ) :=
  let l := ordinaryKeys x
  if (table l).2 = x then
    (convert.toWeak (table (tight l)).2).map fun w =>
      (table (mapped (Gaps.expand true (grades l)) (weakKeys w))).1
  else none

def Pair (w : List ℕ) (x : BTBMS.Forest) :=
  ∃ qs : List Key, w = (table qs).1 ∧ x = (table qs).2 ∧ Sorted qs

theorem forward (w : List ℕ) (x : BTBMS.Forest) : toB w = some x ↔ Pair w x := by
  simp only [toB]
  constructor
  · split
    · next h =>
        intro e
        obtain ⟨z,r,v⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨a,_,b,_,_⟩ := convert.sound r
        have d := (native (tight (weakKeys w))).1.mp ⟨a,b⟩
        have f := Option.some.inj (r.symm.trans (accepted d).1)
        rw [f,ordinaryKeys_table,restore] at v
        exact ⟨_,h.symm,v.symm,(sorted _).mp d⟩
    simp
  rintro ⟨qs,rfl,rfl,u⟩
  rw [weakKeys_table,if_pos rfl,(accepted ((sorted _).mpr u)).1,Option.map_some,
    ordinaryKeys_table,restore]

theorem backward (w : List ℕ) (x : BTBMS.Forest) : toY x = some w ↔ Pair w x := by
  simp only [toY]
  constructor
  · split
    · next h =>
        intro e
        obtain ⟨z,r,v⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨_,a,_,b,_⟩ := convert.sound ((convert.inverse _ _).mpr r)
        have d := (native (tight (ordinaryKeys x))).2.1.mp ⟨a,b⟩
        have f := Option.some.inj (r.symm.trans (accepted d).2.1)
        rw [f,weakKeys_table,restore] at v
        exact ⟨_,v.symm,h.symm,(sorted _).mp d⟩
    simp
  rintro ⟨qs,rfl,rfl,u⟩
  rw [ordinaryKeys_table,if_pos rfl,(accepted ((sorted _).mpr u)).2.1,Option.map_some,
    weakKeys_table,restore]

def translation : R5Translator.Translation where
  toOrdinary := toB
  toWeak := toY
  inverse w x := (forward w x).trans (backward w x).symm
  sound := by
    intro w x h
    obtain ⟨qs,rfl,rfl,v⟩ := (forward _ _).mp h
    exact (native qs).2.2.mpr v

end R5ZCheck.Retier
