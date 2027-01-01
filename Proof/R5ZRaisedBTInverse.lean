import R5ZRaisedBTBound
/-! 候选词只在整表上反读一次。比对书册、深度、切口骨架和逐片价格。 -/
set_option maxHeartbeats 2100000
namespace R5ZRaisedBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZTreeBT (depth book lowerHead raiseHead promote)
open R5ZPaste (check check_iff)
variable {d e y z : Forest} {b : Book} {n : ℕ} {w : List Forest}

def vals (y : Forest) := (extractZones false y).2.map Layer.val

def Recut (d y : Forest) :=
  (extractZones false y).1.cols = (lifted d).1.cols ∧
  promote d = some (vals y) ∧
  install false ((extractZones false y).1,(vals y).map plain) = some y

instance (d y : Forest) : Decidable (Recut d y) := by unfold Recut;infer_instance

theorem recut_iff (u : Supplied d) : Recut d y ↔ raiseHead d = some y := by
  constructor
  · rintro ⟨m,a,k⟩
    have e : (extractZones false y).1 = (lifted d).1 := congrArg Body.mk m
    rw [raiseHead,a,Option.bind_some,pack,← e];exact k
  intro g
  obtain ⟨xs,t,_,_,p,l,_⟩ := R5ZTreeBT.promote_run u
  obtain ⟨z,e,k,_⟩ := lift_again u p l
  rw [raiseHead,t,Option.bind_some,e] at g;obtain rfl := Option.some.inj g
  have f : vals z = xs := by rw [vals,k];simp only [List.map_map];exact List.map_id _
  rw [Recut,k,f];exact ⟨rfl,t,e⟩

def Exact (n : ℕ) (b : Book) (d y : Forest) := n = depth d ∧ b.old = (book d).old ∧
  b.high = (book d).high ∧ Recut d y

instance (n : ℕ) (b : Book) (d y : Forest) : Decidable (Exact n b d y) := by unfold Exact;infer_instance

def decode (n : ℕ) (b : Book) (w : List Forest) : Option Forest :=
  if admitWord w then
    (demoteWord n b w).bind fun d =>
      if isHead d && decide (Exact n b d (joinLetters w)) then some d else none
  else none

def encode (d : Forest) : Option (List Forest) :=
  if isHead d then (raiseHead d).bind fun y => if check y then some (scanLetters y) else none
  else none

theorem encode_iff : encode d = some w ↔ RealHead d ∧ ∃ y, raiseHead d = some y ∧
    Interior y ∧ scanLetters y = w := by
  by_cases h : RealHead d
  · obtain ⟨z,e,r⟩ := raise h.1
    simp [encode,head_iff.mpr h,e,h,← local_iff,r.local_iff]
  have k : isHead d ≠ true := mt head_iff.mp h
  simp [encode,k,h]

theorem decoded (h : encode d = some w) :
    Valid w ∧ demoteWord (depth d) (book d) w = some d ∧ decode (depth d) (book d) w = some d := by
  obtain ⟨u,y,t,j,rfl⟩ := encode_iff.mp h
  obtain ⟨z,g,a⟩ := raise u.1
  obtain rfl := Option.some.inj (t.symm.trans g)
  obtain ⟨v,k,f,_⟩ := a.read u (a.local_iff.mpr j)
  refine ⟨v,f,?_⟩
  have eq : Exact (depth d) (book d) d y := ⟨rfl,rfl,rfl,(recut_iff u.1).mpr t⟩
  simp [decode,admitWord_iff.mpr v,f,head_iff.mpr u,k,eq]

theorem decode_iff : decode n b w = some d ↔ n = depth d ∧ b = book d ∧ encode d = some w := by
  constructor
  · rw [decode];split
    case isFalse => intro h;contradiction
    next f =>
      intro h
      obtain ⟨a,_,k⟩ := Option.bind_eq_some_iff.mp h
      split at k
      case isFalse => contradiction
      next q =>
        obtain rfl := Option.some.inj k
        rw [Bool.and_eq_true,head_iff,decide_eq_true_eq] at q
        obtain ⟨u,l,lo,hi,r⟩ := q
        have p := (recut_iff u.1).mp r
        obtain ⟨y,g,a'⟩ := raise u.1
        rw [p] at g;obtain rfl := Option.some.inj g
        obtain ⟨v,_,j⟩ := (admitWord_iff.mp f).decode
        exact ⟨l,congrArg₂ R5Z.Cantor.Named.Books.mk hi lo,
          encode_iff.mpr ⟨u,_,p,a'.local_iff.mp (local_iff.mpr v),j⟩⟩
  rintro ⟨rfl,rfl,t⟩;exact (decoded t).2.2

theorem inverse : (∃ d, decode n b w = some d) ↔
    ∃! d, n = depth d ∧ b = book d ∧ encode d = some w := by
  constructor
  · rintro ⟨d,v⟩
    exact ⟨d,decode_iff.mp v,fun e t => Option.some.inj ((decode_iff.mpr t).symm.trans v)⟩
  rintro ⟨d,h,_⟩;exact ⟨d,decode_iff.mpr h⟩
end R5ZRaisedBT
