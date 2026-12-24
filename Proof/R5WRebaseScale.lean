import R5WRebaseTable
import R5WRebaseLive

/-! Compare two actual logs in the same internal numerical alphabet.
The score counts smaller names with multiplicity in the two bounded tables. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WRebase
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest R5WDescent
open OneY.PairPTO.ACA Second Function R5WCode R5WInternal R5WPool R5WBlocks R5WBranches
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local Classical
open R5WKeys (lt_test get_test apply_test ink ink_test mark_lt sum_test)
open R5WFreeze (address Slot)
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  (names : BareRun.Named H) (app : Append R)
  {x y : Old V} {m n : Num V} {a b : O H}

theorem left_add (i : Num V) : StrictMono (fun j => add R j i) := by
  intro j k h
  have w : ∀ i, add R j i < add R k i := by
    apply induction_num R ((add_fn R (R.M.K j) R.M.idFn).lt (add_fn R (R.M.K k) R.M.idFn))
    · simpa only [R5WInternal.add,PA.Arithmetic.add_zero] using h
    intro l g
    unfold R5WInternal.add
    rw [PA.Arithmetic.add_step,PA.Arithmetic.add_step]
    exact (lt_next R).mpr ((next R).mpr g)
  exact w i

abbrev Occ (x : Old V) (m : Num V) (a : O H) := ∃ i < m, ink R H x (R.S i) = a

def both (x y : Old V) (m n : Num V) (a : O H) :=
  add R (score R names app x m a) (score R names app y n a)

include names app

theorem both_lt (h : a < b) (t : Occ R x m a ∨ Occ R y n a) :
    both R names app x y m n a < both R names app x y m n b := by
  rcases t with ⟨i,l,u⟩|⟨i,l,u⟩
  · exact ((left_add R _ (score_lt R names app l u h))).trans_le
      ((shift_strict R _).monotone (score_mono R names app y n h.le))
  exact ((left_add R _).monotone (score_mono R names app x m h.le)).trans_lt
    (shift_strict R _ (score_lt R names app l u h))

theorem stamp (x y z : Old V) (m n k : Num V) (B : Num V) :
    ∃ f, get R f k = B ∧ ∀ i < k, get R f i = both R names app x y m n (ink R H z (R.S i)) := by
  have t : Calc H {nat} (id : Num V → Num V) := Eval.number H (.inl rfl)
  have p := ink_test R names (x := fun _ => z) (Term.const H (.old z.property))
    (apply_test R names Raw.PR.id.succ t)
  obtain ⟨f,u,w⟩ := write R names app (sum_test R names (score_test R names app x m p)
    (score_test R names app y n p)) k
  have h := app.2 f B
  dsimp only at h
  rw [u] at h
  exact ⟨_,h.2.1,fun i l => (h.2.2 i l).trans (w i l)⟩

omit names app

abbrev limit (H : HeadData V) (x : Old V) := phys R (address R H x)

def Under (x : Old V) (a : O H) := ∀ i < limit R H x, ink R H x (R.S i) < a

structure Common (x y : Old V) (a : O H) (f g B : Num V) : Prop where
  left : Cap R (address R H x) f B
  right : Cap R (address R H y) g B
  shared : ∃ r : O H → Num V, r a = B ∧
    (∀ i < limit R H x, get R f i = r (ink R H x (R.S i)) ∧ get R f i < B) ∧
    (∀ i < limit R H y, get R g i = r (ink R H y (R.S i)) ∧ get R g i < B) ∧
    ∀ b, (Occ R x (limit R H x) b ∨ Occ R y (limit R H y) b) → ∀ c, b < c → r b < r c

include names app in
theorem common (l : Under R x a) (u : Under R y a) : ∃ f g B, Common R x y a f g B := by
  let m := limit R H x
  let n := limit R H y
  let r := both R names app x y m n
  obtain ⟨f,ef,v⟩ := stamp R names app x y x m n m (r a)
  obtain ⟨g,eg,w⟩ := stamp R names app x y y m n n (r a)
  have left (i) (h : i < m) : get R f i < r a :=
    (v i h).trans_lt (both_lt R names app (l _ h) (.inl ⟨i,h,rfl⟩))
  have right (i) (h : i < n) : get R g i < r a :=
    (w i h).trans_lt (both_lt R names app (u _ h) (.inr ⟨i,h,rfl⟩))
  exact ⟨f,g,r a,⟨ef,fun i h => (left i h).asymm⟩,⟨eg,fun i h => (right i h).asymm⟩,
    r,rfl,fun i h => ⟨v i h,left i h⟩,fun i h => ⟨w i h,right i h⟩,
    fun _ h _ e => both_lt R names app e h⟩

theorem under (pos : zero H < a) (h : ∀ i b, Slot R H x i b → b < a) : Under R x a := by
  intro i _
  unfold ink
  split
  · rename_i w
    obtain ⟨j,_,t⟩ := w.choose_spec
    exact h j _ t
  exact pos

theorem Common.slots {f g B i j : Num V} {c : O H}
    (w : Common R x y a f g B) (l : i < limit R H x) (u : j < limit R H y)
    (p : Slot R H x i b) (q : Slot R H y j c) :
    (get R f i < get R g j ↔ b < c) ∧ (get R f i = get R g j ↔ b = c) := by
  obtain ⟨r,_,v,t,h⟩ := w.shared
  have e : ink R H x (R.S i) = b := R5WKeys.ink_eq R ⟨i,rfl,p⟩
  have d : ink R H y (R.S j) = c := R5WKeys.ink_eq R ⟨j,rfl,q⟩
  rw [(v i l).1,(t j u).1,e,d]
  rcases lt_trichotomy b c with k|rfl|k
  · have lt := h _ (.inl ⟨i,l,e⟩) _ k
    exact ⟨iff_of_true lt k,iff_of_false lt.ne k.ne⟩
  · simp
  have lt := h _ (.inr ⟨j,u,d⟩) _ k
  exact ⟨iff_of_false lt.asymm k.asymm,iff_of_false lt.ne' k.ne'⟩

open R5WRegister R5WLogic R5WModelReview
variable {X K : Type} [LinearOrder K] {t : Nat} {P : R5WChart.Source H t X} {E : Five H (t+2)}
  {B : R5WChart.Scan P E} {C : Events V (R5WChart.Event P)} {F : Setup C H t K (O H)}
  {u : Num V → Old V} {ad : Admissible H u} {keys : R5WFreeze.Keys V K}
  {g : U} {q : Old V} {e : R5WChart.Event P}

include names
theorem retained_common (matchF : R5WFreeze.Matches R names ad B keys F) (run : F.run g)
    (keep : F.kept (view V g) a e) (issue : Issued H a q) (l : Mother H q x) (r : Mother H q y)
    (ok : Append R) : ∃ f h b, Common R x y a f h b := by
  have w (z) (h : Mother H q z) : Under R z a := by
    apply under R ((F.request run _ _).mp keep).1
    have u := (R5WChanges.enrolled run keep ⟨q,issue,h⟩).2.2
    rw [matchF.slots] at u
    exact u
  exact common R names ok (w x l) (w y r)
end
end R5WRebase
