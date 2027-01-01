import R5ZRaiseDescBT

/-! 普通 BT 实头的稳定判定及可执行下降预算。 -/
set_option maxHeartbeats 1600000
namespace R5ZStableBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaiseDescBT R5ZRaisedBT
variable {d e : Forest} {cs : List Column} {c : Column}

theorem last_lt {a : ℕ × Forest} (h : cs.getLast? = some c) (g : c.getLast? = some a) :
    mass a.2.cols < mass cs := by
  obtain ⟨bs,rfl⟩ := List.getLast?_eq_some_iff.mp h
  rw [mass,mu_cols]
  exact mu_sub (bs:=bs) (cs:=[]) rfl (List.mem_of_getLast? g)

def tip (c : Column) : Bool := decide (c = [((c.head?.map Prod.fst).getD 0,.empty),(1,.empty)])

theorem tip_iff : tip c = true ↔ ∃ p, c = [(p,.empty),(1,.empty)] := by
  rw [tip,decide_eq_true_eq]
  exact ⟨fun h => ⟨_,h⟩,by rintro ⟨p,rfl⟩;rfl⟩

def fixStep (xs : List Column) (go : ∀ ys, mass ys < mass xs → Bool) : Bool :=
  match h : xs.getLast? with
  | none => false
  | some a => tip a || match g : a.getLast? with
    | none => false
    | some e => go e.2.cols (last_lt h g)

def fix := bounded mass fixStep

theorem fix_iff : fix cs = true ↔ Fix cs := by
  induction cs using (measure mass).wf.induction with
  | h cs ih =>
    rw [fix,bounded_eq,fixStep]
    split
    · next h =>
      refine ⟨by simp, fun t => ?_⟩
      cases t with
      | atTip k | inner k => rw [h] at k;contradiction
    · next c h =>
      rw [Bool.or_eq_true,tip_iff]
      constructor
      · rintro (⟨p,rfl⟩|z)
        · exact .atTip h
        split at z
        · contradiction
        next e g => exact .inner h g ((ih _ (last_lt h g)).mp z)
      intro t
      cases t with
      | atTip k => exact .inl ⟨_,Option.some.inj (h.symm.trans k)⟩
      | inner k g t =>
        obtain rfl := Option.some.inj (h.symm.trans k)
        right;split
        · next m => rw [m] at g;contradiction
        next e m =>
          obtain rfl := Option.some.inj (m.symm.trans g)
          exact (ih _ (last_lt h m)).mpr t

def clear (xs : List Column) : Bool :=
  (read true [none,some 0] 1 xs).2.all (fun w => w.kids.isEmpty)

theorem clear_iff : clear cs = true ↔ ClearPairs cs := by
  rw [clear,List.all_eq_true,R5ZRaiseDescBT.clear_iff (s:=[none,some 0]) (n:=1)]
  constructor
  · rintro h e ⟨w,m,k⟩
    rw [List.isEmpty_iff.mp (h w m)] at k;contradiction
  intro h w m
  exact List.isEmpty_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr (fun e k => h e ⟨w,m,k⟩))

def stable (d : Forest) : Bool :=
  let xs := d.cols.tail
  decide (xs ≠ []) && decide (twice 1 ∉ xs) && !fix xs && clear xs

theorem stable_iff : stable d = true ↔ Stable d := by
  simp only [stable,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',← Bool.not_eq_true,
    fix_iff,clear_iff,Stable,and_assoc]

def budget (d : Forest) : ℕ := 2 * size d + if fix d.cols.tail then 1 else 0

theorem budget_eq (d : Forest) : budget d = rank d := by
  unfold budget rank; split_ifs with a b b
  · rfl
  · exact (b (fix_iff.mp a)).elim
  · exact (a (fix_iff.mpr b)).elim
  rfl

theorem drop {xs : List Forest} (g : encode d = some xs) (f : stable d = false) (m : Calls d xs e) :
    RealHead e ∧ budget e < budget d := by
  rw [budget_eq,budget_eq]
  exact encoded g (fun h => Bool.false_ne_true (f.symm.trans (stable_iff.mpr h))) m

end R5ZStableBT
