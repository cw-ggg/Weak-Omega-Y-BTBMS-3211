import R5WKeysZero
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WKeys
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool R5WFreeze R5WChanges Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder B]
variable {m : ℕ} {D : R5WCode.Decoder m} {x y : Old V} {z v i j w : Num V}

structure Origin (H : HeadData V) (x : Old V) (z : Num V) : Prop where
  eq : address R H x = z
  ink : Mono R H x
  real : col R z < len R (word R z)
  cap : ∀ i < len R (head R z), stored R z i ≤ phys R z

abbrev mixedRoot (z : Num V) := R5WMixed.value R (loc R z) R.zero
abbrev trimmed (z : Num V) := if R5WMixed.Bare R (loc R z) then R5WMixed.tail R (head R z) else head R z

variable {R} (s : Sound R D) (a : Origin R H x z) (b : Origin R H y v)

theorem root_eq (z : Num V) : mixedRoot R z = R5WMixed.norm R (R.pair (phys R z) (trimmed R z)) := by
  simp only [mixedRoot,R5WMixed.value,R5WBlocks.colAt,R5WPool.raw,R.left_pair,R.right_pair,
    R5WInternal.add,PA.Arithmetic.add_zero,true_and,trimmed]

include s in
theorem trimmed_eq (z i : Num V) :
    (i < len R (trimmed R z) ↔ R5WInternal.add R (start R z) i < len R (head R z)) ∧
    (i < len R (trimmed R z) → get R (trimmed R z) i = get R (head R z) (R5WInternal.add R (start R z) i)) := by
  have zero (u) : R5WInternal.add R R.zero u = u := by
    apply R5WBlocks.induction_num R ((add_fn R (R.M.K R.zero) R.M.idFn).eq R.M.idFn) _ _ u
    · rw [R5WInternal.add,PA.Arithmetic.add_zero]
    intro t l
    rw [R5WInternal.add,PA.Arithmetic.add_step];exact congrArg R.S l
  unfold trimmed R5WFreeze.start
  have e : R5WMixed.Bare R (loc R z) ↔ R.right (get R (head R z) R.zero) = R.zero := Iff.rfl
  by_cases q : R5WMixed.Bare R (loc R z)
  · rw [if_pos q,if_pos (e.mp q),show R.one = R.S R.zero from rfl,add_left,zero]
    exact (s (head R z) i).2.2.1
  simp only [if_neg q,if_neg (mt e.mpr q),zero,iff_self,implies_true,and_self]

include s in
theorem root_len (z i : Num V) :
    i < len R (mixedRoot R z) ↔ R5WInternal.add R (start R z) i < len R (head R z) := by
  have h := (s (phys R z) (trimmed R z)).2.1.2.1
  rw [root_eq,← h]; exact (trimmed_eq s _ _).1

include s a in
theorem root_at (h : i < len R (mixedRoot R z)) :
    R.left (get R (mixedRoot R z) i) = R.one ∧
    Paint R (phys R (address R H x)) (rise R (address R H x) (R5WInternal.add R (start R z) i))
      (expr R (R.right (get R (mixedRoot R z) i))) := by
  have l := (root_len s z i).mp h
  have e := (trimmed_eq s z i).2 ((trimmed_eq s z i).1.mpr l)
  rw [root_eq] at h ⊢
  have q := (s (phys R z) (trimmed R z)).2.1.2.2 _ h
  rw [e] at q
  rw [a.eq]
  exact ⟨q.1 (a.cap _ l),q.2⟩

variable {d : TextOrder R H A} {p : Parts H A B} (c : Complete R d p)

abbrev rootRow (R : RawModel (Tests V)) (p : Parts H A B) (x : Old V) (z : Num V) :=
  suffix R H p.height x (start R z)

include s a in
theorem root_empty (p : Parts H A B) (h : ¬ i < len R (mixedRoot R z)) : rootRow R p x z i = ⊥ := by
  rw [rootRow,suffix,cell,lengthAt,a.eq,if_neg (mt (root_len s _ _).mpr h)]

include s a c in
theorem root_live (h : i < len R (mixedRoot R z)) :
    rootRow R p x z i = ↑(toLex (zero H, height R d x (R5WInternal.add R (start R z) i))) := by
  rw [rootRow,suffix,cell,lengthAt,a.eq,if_pos ((root_len s _ _).mp h),c.top,a.ink.parent]

include s a b c in
theorem root_same (h : i < len R (mixedRoot R z)) (l : i < len R (mixedRoot R v))
    (e : get R (mixedRoot R z) i = get R (mixedRoot R v) i) : rootRow R p x z i = rootRow R p y v i := by
  rw [root_live s a c h,root_live s b c l,height,height,
    weight_equal (d := d) a.ink b.ink (root_at s a h).2 (root_at s b l).2 (by rw [e])]

include s a b c in
theorem root_equal (e : mixedRoot R z = mixedRoot R v) : rootRow R p x z = rootRow R p y v := by
  funext i
  by_cases h : i < len R (mixedRoot R z)
  · exact root_same s a b c h (by rw [← e];exact h) (by rw [e])
  rw [root_empty s a _ h,root_empty s b _ (by rw [← e];exact h)]

include s a b c in
theorem root_less (l : R5WBlocks.EarlierCol R D (mixedRoot R z) (mixedRoot R v)) :
    Diff (rootRow R p x z) (rootRow R p y v) := by
  obtain ⟨_,i,h,q,r⟩ := l
  refine ⟨i,fun j lt => root_same s a b c (lt.trans_le (r.elim Eq.le fun w => w.1.le)) (lt.trans h) (q j lt),?_⟩
  rw [root_live s b c h]
  rcases r with e|⟨e,w⟩
  · rw [root_empty s a _ e.not_lt];exact WithBot.bot_lt_coe _
  obtain ⟨f,u⟩ := root_at s a e
  obtain ⟨g,t⟩ := root_at s b h
  rw [EntryLT,f,g] at w
  have smaller := (s _ _).1.1 ((w.resolve_left (lt_irrefl _)).2)
  rw [root_live s a c e]
  exact WithBot.coe_lt_coe.mpr (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,weight_less a.ink b.ink u t smaller⟩))
end
end R5WKeys
