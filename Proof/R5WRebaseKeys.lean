import R5WRebaseColumns
import R5WKeysRead

/-! Connect the actual terminal key and one-empty prices to column-by-column readings. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WRebase
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest R5WDescent
open OneY.PairPTO.ACA Second Function R5WCode R5WInternal R5WPool R5WBlocks R5WBranches
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WFreeze (address consult Keys)
open R5WKeys (TextOrder Complete Parts has sheet bodyRow lengthAt)
noncomputable section
variable {U A T K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder K] [LinearOrder A] [LinearOrder T] {m : Nat} {D : Decoder m}
  {p : Parts H A T} {ord : TextOrder R H A} {keys : Keys V K}
  {x y : Old V} {z v i j f g B : Num V}

abbrev paintAt (H : HeadData V) (x : Old V) (f B i : Num V) := value R (loc R (address R H x)) f B i
abbrev token (ord : TextOrder R H A) (x : Old V) (i : Num V) := ord.weight x (sheet R (address R H x) i)

structure Columns (D : Decoder m) (ord : TextOrder R H A) (x : Old V) (f : Num V) (y : Old V)
    (g B : Num V) : Prop where
  same : ∀ i, has R (address R H x) i → has R (address R H y) i →
    (paintAt R H x f B i = paintAt R H y g B i ↔ token R ord x i = token R ord y i)
  before : ∀ i, has R (address R H x) i → has R (address R H y) i →
    (EarlierCol R D (paintAt R H x f B i) (paintAt R H y g B i) ↔ token R ord x i < token R ord y i)

theorem Columns.read (e : Complete R ord p) (c : Columns R D ord x f y g B) :
    BodyLT R D (address R H x) f (address R H y) g B ↔ p.body x < p.body y := by
  rw [e.below]
  constructor
  · rintro ⟨k,_,pos,t,pre,d⟩
    refine ⟨k,fun i l => ?_,?_⟩
    · by_cases b : R.zero < i
      · have u := live_down R t l
        obtain ⟨r,v⟩ := pre i l b u
        have same := (c.same i ⟨b,r⟩ ⟨b,u⟩).mp v
        simp only [bodyRow,if_pos (show has R (address R H x) i from ⟨b,r⟩),
          if_pos (show has R (address R H y) i from ⟨b,u⟩),WithBot.coe_eq_coe]
        exact same
      simp [bodyRow,has,b]
    rw [bodyRow,bodyRow,if_pos (show has R (address R H y) k from ⟨pos,t⟩)]
    split
    · rename_i a
      exact WithBot.coe_lt_coe.mpr ((c.before k a ⟨pos,t⟩).mp (d.resolve_left (not_not.mpr a.2)))
    exact WithBot.bot_lt_coe _
  rintro ⟨k,pre,d⟩
  rw [bodyRow,bodyRow] at d
  have a : has R (address R H y) k := by
    by_contra n;rw [if_neg n] at d;exact d.not_ge bot_le
  rw [if_pos a] at d
  refine ⟨k,(shift_ge R _ _).trans_lt a.2.1,a.1,a.2,?_,?_⟩
  · intro i l b t
    have h := pre i l
    rw [bodyRow,bodyRow,if_pos (show has R (address R H y) i from ⟨b,t⟩)] at h
    split at h
    · rename_i r
      exact ⟨r.2,(c.same i r ⟨b,t⟩).mpr (WithBot.coe_eq_coe.mp h)⟩
    exact (WithBot.bot_ne_coe h).elim
  split at d
  · rename_i b;exact .inr ((c.before k b a).mpr (WithBot.coe_lt_coe.mp d))
  rename_i b;exact .inl (fun t => b ⟨a.1,t⟩)

theorem Columns.terminal (e : Complete R ord p) (r : R5WKeys.Reads R p keys)
    (c : Columns R D ord x f y g B) (l : lengthAt R H x ≤ i) (u : lengthAt R H y ≤ j) :
    keys.value x i < keys.value y j ↔ BodyLT R D (address R H x) f (address R H y) g B :=
  (R5WKeys.finished r l u).trans (c.read R e).symm

abbrev rootCode (H : HeadData V) (x : Old V) (f B : Num V) := paidRoot R (address R H x) f B

structure Roots (D : Decoder m) (p : Parts H A T) (x : Old V) (i f : Num V) (y : Old V)
    (j g B : Num V) : Prop where
  same : rootCode R H x f B = rootCode R H y g B ↔
    R5WKeys.suffix R H p.height x i = R5WKeys.suffix R H p.height y j
  before : EarlierCol R D (rootCode R H x f B) (rootCode R H y g B) ↔
    R5WChanges.Diff (R5WKeys.suffix R H p.height x i) (R5WKeys.suffix R H p.height y j)

theorem Columns.open_key (e : Complete R ord p) (r : R5WKeys.Reads R p keys)
    (c : Columns R D ord x f y g B) (w : Roots R D p x i f y j g B)
    (l : col R (address R H x) < len R (word R (address R H x)))
    (u : col R (address R H y) < len R (word R (address R H y))) :
    PaidLT R D (loc R (address R H x)) f (loc R (address R H y)) g B ↔ keys.value x i < keys.value y j := by
  rw [paid_cases R D f g B l u,r.compare,R5WChanges.Before]
  exact or_congr w.before (and_congr w.same (c.read R e))

theorem named_key (r : R5WKeys.Reads R p keys) {a b : O H}
    (l : consult R H x i a) (u : consult R H y j b) :
    (a < b → keys.value x i < keys.value y j) ∧ (keys.value x i < keys.value y j → a ≤ b) :=
  ⟨R5WKeys.renamed r l u,fun h => le_of_not_gt fun t => h.not_gt (R5WKeys.renamed r u l t)⟩
end
end R5WRebase
