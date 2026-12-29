import R5HighFuseClub
import R5HighFuseTrace

/-! 旧部带有限张关系表的语言。共同参数固定后，各行只剩 k 个阶段位和一个数据位。 -/
set_option autoImplicit false
namespace R5HighFuse
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second Function
open BoundedDef HullClosure HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {n k r : ℕ}

abbrev Tables (V : ℕ → U → U → Prop) (k r : ℕ) := Fin r → Vec V k → Old V → Prop
abbrev External (T : Tables V k r) := ∀ i, Base.Test V (T i)
abbrev Dom (a : Old V) := fun x => Mem (part V) x a
abbrev All (V : ℕ → U → U → Prop) := fun _ : Old V => True

inductive Form (k r : ℕ) : ℕ → Type
  | eq {n : ℕ} : Fin n → Fin n → Form k r n
  | mem {n : ℕ} : Fin n → Fin n → Form k r n
  | row {n : ℕ} : Fin r → (Fin k → Fin n) → Fin n → Form k r n
  | neg {n : ℕ} : Form k r n → Form k r n
  | and {n : ℕ} : Form k r n → Form k r n → Form k r n
  | ex {n : ℕ} : Form k r (n+1) → Form k r n

namespace Form
variable {T S : Tables V k r} {a : Old V}

noncomputable def holds (D : Old V → Prop) (T : Tables V k r) {n : ℕ} (f : Form k r n) :
    Vec V n → Prop :=
  Form.rec (motive := fun n _ => Vec V n → Prop)
    (fun i j s => s i = s j) (fun i j s => Mem (part V) (s i) (s j))
    (fun i t x s => T i (s ∘ t) (s x)) (fun _ p s => ¬ p s)
    (fun _ _ p q s => p s ∧ q s) (fun _ p s => ∃ x, D x ∧ p (Fin.cons x s)) f

theorem cons_in {x : Old V} {s : Vec V n} (m : Dom a x) (t : Within a s) :
    Within a (Fin.cons x s) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using m
  | succ i => simpa only [Fin.cons_succ] using t i

include H in
theorem outer (t : External T) (f : Form k r n) {s : X → Vec V n} (p : Terms Γ s) :
    Def V Γ (fun z => holds (All V) T f (s z)) := by
  induction f generalizing X with
  | eq i j => exact eq_old_def (p i) (p j)
  | mem i j => exact mem_old_def (p i) (p j)
  | row i u x => exact t i (s := fun z => s z ∘ u) (x := fun z => s z x) (fun j => p (u j)) (p x)
  | neg _ ih => exact (ih p).neg
  | and _ _ ih jh => exact (ih p).and (jh p)
  | ex f ih =>
    change Def V Γ (fun z => ∃ x, True ∧ holds (All V) T f (Fin.cons x (s z)))
    simp only [true_and]
    refine exOld H ?_
    intro Y Δ π w x u
    exact ih (terms_cons (x := x) (s := s ∘ π) u (fun i => w.term (p i)))

theorem reflect (B : Base H) (t : External T) (f : Form k r n) :
    Club (fun δ => ∀ s, Within (B.level δ) s →
      (holds (All V) T f s ↔ holds (Dom (B.level δ)) T f s)) := by
  induction f with
  | eq | mem | row => exact (Club.trivial H).mono (fun _ _ _ _ => Iff.rfl)
  | neg _ ih => exact ih.mono fun _ h _ m => not_congr (h _ m)
  | and _ _ ih jh => exact (ih.both jh).mono fun _ h _ m => and_congr (h.1 _ m) (h.2 _ m)
  | @ex n f ih =>
    let P := fun (s : Vec V n) x => holds (All V) T f (Fin.cons x s)
    have d : Base.Test V P := by
      intro Y Δ s x a b
      exact outer (H := H) t f (terms_cons (x := x) b a)
    refine (ih.both (B.witness d)).mono ?_
    intro δ h s m
    constructor
    · rintro ⟨x,_,e⟩
      obtain ⟨y,l,b⟩ := h.2 _ m ⟨x,e⟩
      exact ⟨y,l,(h.1 _ (cons_in l m)).mp b⟩
    rintro ⟨x,l,e⟩
    exact ⟨x,trivial,(h.1 _ (cons_in l m)).mpr e⟩

theorem congr (f : Form k r n)
    (h : ∀ i t x, Within a t → Dom a x → (T i t x ↔ S i t x))
    {s : Vec V n} (m : Within a s) : holds (Dom a) T f s ↔ holds (Dom a) S f s := by
  induction f with
  | eq | mem => rfl
  | row i u x => exact h i _ _ (fun j => m (u j)) (m x)
  | neg _ ih => exact not_congr (ih m)
  | and _ _ ih jh => exact and_congr (ih m) (jh m)
  | ex _ ih =>
    exact exists_congr fun x => and_congr_right fun l => ih (cons_in l m)

end Form
end R5HighFuse
