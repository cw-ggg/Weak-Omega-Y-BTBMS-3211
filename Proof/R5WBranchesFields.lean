import R5WBranchesMentions

/-! Decode a numerical record without forgetting its source, and recover
its actual exit. The ledger is queried only at physically admissible cells. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5WBranches
open R5WCode R5WInternal R5WBlocks R5WPool OneY.PairPTO.ACA Classical
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WSeed R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U K L S : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {m : Nat} {D : Decoder m} {d : Num V → Num V} {z j : Num V}

abbrev numeral (H : HeadData V) := OldInduction.old H

def read (H : HeadData V) (x : Old V) : Num V :=
  if h : ∃ t, numeral H t = x then h.choose else R.zero

theorem read_num (x : Num V) : read R H (numeral H x) = x := by
  have h : ∃ t, numeral H t = numeral H x := ⟨_,rfl⟩
  rw [read,dif_pos h];exact OldInduction.old_inj H h.choose_spec

abbrev head (z : Num V) := get R (word R z) (col R z)

def flag (H : HeadData V) (x : Old V) := decide (R.right (get R (head R (read R H x)) R.zero) ≠ R.zero)

def exit (H : HeadData V) (x : Old V) :=
  let u := read R H x
  if h : ∃ i, Reply R (head R u) (add R (base R u) i) then
    some (numeral H (replace R u h.choose)) else none

def uses (H : HeadData V) (x y : Old V) :=
  let u := read R H x
  ∃ i, Mentions R (R.left u) (word R u) (base R u) (col R u) (add R (base R u) i) ∧
    y = numeral H (replace R u i)

structure Source (D : Decoder m) (d : Num V → Num V) : Prop where
  marked : ∀ i, Marked R D (d i)
  inspect : ∀ i, R5WHistory.Inspect R (d i)
  simple : ∀ i, R5WHistory.Readable R (d i)
  check : ∀ i, Check R D (d i)

theorem Source.atRoot (s : Source R D d) (w : InPool R d z) : Root R (R.left z) z := by
  obtain ⟨i,e,o⟩ := w
  rw [e];exact root R (s.marked i).2.1 (s.inspect i) e o

theorem replies (s : Source R D d) (w : InPool R d z) (v : Direct R z j) :
    (Closed R (word R z) j ∧ ∀ q, ¬Reply R (get R (word R z) j) q) ∨
    (¬Closed R (word R z) j ∧ Reply R (get R (word R z) j) (number R (loc R z))) := by
  obtain ⟨i,e,o⟩ := w
  exact direct_reply R (s.marked i).2.1.1 (s.inspect i) (s.simple i)
    (root R (s.marked i).2.1 (s.inspect i) e o) v

theorem protects (s : Source R D d) (w : InPool R d z) (v : Direct R z j) {y : Old V}
    (h : uses R H (numeral H (replace R z j)) y) : y = numeral H z := by
  obtain ⟨i,e,o⟩ := w
  have r := root R (s.marked i).2.1 (s.inspect i) e o
  obtain ⟨f,g,_,u⟩ := r.move _ v.2.1
  simp only [uses,read_num,f,word,col,base,layer,bottom,g,site,R.left_pair,R.right_pair,u] at h
  obtain ⟨t,b,rfl⟩ := h
  have eq := mentions_support R (s.marked i).2.1.1 (s.inspect i) (s.simple i) r v b
  obtain rfl : t = col R z := (shift_strict R (base R z)).injective eq
  rw [r.self]

theorem result (H : HeadData V) (s : Source R D d) (w : InPool R d z) (v : Direct R z j) :
    let x := numeral H (replace R z j)
    (exit R H x = none ∧ Closed R (word R z) j) ∨
    (exit R H x = some (numeral H z) ∧ uses R H x (numeral H z) ∧
      Reply R (get R (word R z) j) (number R (loc R z))) := by
  have r := Source.atRoot R s w
  obtain ⟨f,g,_,u⟩ := r.move _ v.2.1
  dsimp only
  simp only [exit,uses,read_num,f,head,word,col,base,layer,bottom,g,site,R.left_pair,R.right_pair,u]
  rcases replies R s w v with ⟨c,no⟩|⟨_,yes⟩
  · left;refine ⟨?_,c⟩;rw [dif_neg];rintro ⟨_,a⟩; exact no _ a
  right
  refine ⟨?_,⟨col R z,mentions_live R r v yes,by rw [r.self]⟩,yes⟩
  have h : ∃ i, Reply R (get R (word R z) j) (add R (base R z) i) := ⟨_,yes⟩
  rw [dif_pos h]
  have eq : h.choose = col R z := by
    apply (shift_strict R (base R z)).injective
    rcases h.choose_spec with ⟨a,b⟩|⟨a,b⟩ <;> rcases yes with ⟨e,q⟩|⟨e,q⟩
    · exact first_eq R b q
    · contradiction
    · contradiction
    exact first_eq R b q
  rw [eq,r.self]

variable [LinearOrder L] {key : Old V → L} {p : Ranking H}

theorem closed (names : BareRun.Named H) (s : Source R D d) (a : Compares H R D d key)
    (b : Priced H R p) (w : InPool R d z) (v : Direct R z j) :
    let x := numeral H (replace R z j)
    let C := pool R d H key p
    exit R H x = none → C.member x ∧ C.key x < C.key (numeral H z) ∧ C.size x < C.size (numeral H z) := by
  intro x C e
  have c := ((result R H s w v).resolve_right (fun h => by rw [e] at h;cases h.1)).2
  obtain ⟨i,f,o⟩ := w
  have r := root R (s.marked i).2.1 (s.inspect i) f o
  obtain ⟨occ,lt,sz⟩ := price R r (s.check i) v c
  have g : InPool R d (replace R z j) := ⟨i,(r.move j v.2.1).1,occ⟩
  refine ⟨(inPool_iff H R d _).mp g,(a _ _ g ⟨i,f,o⟩).mpr lt,?_⟩
  change p.size (OldInduction.old H _) < p.size (OldInduction.old H _)
  rw [(b _).1,(b _).1]
  exact cast_strict H ((num_lt names _ _).symm.mpr ((congrFun (congrFun R.less _) _).mpr sz))
end
end R5WBranches
