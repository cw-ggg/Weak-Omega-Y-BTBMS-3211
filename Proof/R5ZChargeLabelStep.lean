import R5ZCantorJoint
import R5ZChargeOrder

/-! 整数标签的首项判定与 `step`。所有等式忽略递归预算，只比较实际的项。 -/
set_option autoImplicit false
namespace R5Z.ChargeLabel
open Cantor Cantor.Form
open Cantor.Small (Label score increase epsilon)
open Ordinal hiding zero
open scoped Ordinal
abbrev Term := Form ℕ
abbrev Layer := Charge.Layer Term
abbrev Code := Charge.Code Term

variable {m i j n : ℕ} {a e t : Term} {x y : Label}

noncomputable def height : Term → ℕ
  | zero | atom _ => 1
  | more p q => max (height p) (height q) + 1

theorem height_eq (a : Term) : depth a = height a := by
  induction a with
  | zero | atom => rfl
  | more e t ie it => exact congrArg (· + 1) (congrArg₂ max ie it)

noncomputable def sized (a : Term) : Label := ⟨a,height a,(height_eq a).le⟩

def lt (i j : ℕ) := decide (i < j)

theorem accurate : Accurate score lt := by
  intro x y _ _
  rw [lt,decide_eq_true_eq,increase.lt_iff_lt]

def skip (i : ℕ) : List Label → Bool
  | [] => false
  | e :: _ => before lt (Sized.single i) e

def step (i : ℕ) (kids : List Label) (tail : Label) : Label :=
  let seq := kids ++ pieces tail
  Sized.collect (if skip i seq then seq else Sized.single i :: seq)

def prefixName (i : ℕ) (x : Label) := step i [] x

theorem skip_nil {xs : List Label} (h : xs.map Sized.term = []) : skip i xs = false := by
  obtain rfl := List.map_eq_nil_iff.mp h
  rfl

theorem skip_cons {xs : List Label} {ts : List Term} (h : xs.map Sized.term = e :: ts)
    (p : Normal score e) : skip i xs = true ↔ score i < val score e := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain rfl := (List.cons.inj h).1.symm
    exact before_iff accurate (x:=Sized.single i) (y:=x) (.leaf (epsilon i)) p

theorem step_eq (i : ℕ) (kids : List Label) (x : Label) :
    (step i kids x).term =
      let seq := kids ++ pieces x
      let a := number (kids.map Sized.term ++ parts x.term)
      if skip i seq then a else put (atom i) a := by
  simp only [step,Sized.form]
  split <;> simp only [List.map_cons,List.map_append,term_parts]
  rfl

theorem prefix_eq (i : ℕ) (p : Normal score x.term) :
    (prefixName i x).term = if skip i (pieces x) then x.term else put (atom i) x.term := by
  rw [prefixName,step_eq]
  simp only [List.map_nil,List.nil_append,p.rebuild]

theorem skip_prefix (i : ℕ) (kids : List Label) (x y : Label)
    (h : parts y.term = kids.map Sized.term ++ parts x.term) (p : Normal score y.term) :
    skip i (kids ++ pieces x) = skip i (pieces y) := by
  have w : (kids ++ pieces x).map Sized.term = parts y.term := by
    rw [List.map_append,term_parts,h]
  cases z : parts y.term with
  | nil => rw [skip_nil (w.trans z),skip_nil ((term_parts y).trans z)]
  | cons e es =>
    have he := (p.member (a:=e) (by rw [z]; exact List.mem_cons_self)).1
    apply Bool.eq_iff_iff.mpr
    rw [skip_cons (w.trans z) he,skip_cons ((term_parts y).trans z) he]

theorem step_prefix (i : ℕ) (kids : List Label) (x y : Label)
    (h : parts y.term = kids.map Sized.term ++ parts x.term) (p : Normal score y.term) :
    (step i kids x).term = (prefixName i y).term := by
  rw [step_eq,prefix_eq _ p]
  simp only [skip_prefix i kids x y h p,← h,p.rebuild]

theorem skip_iff (p : Normal score x.term) : skip i (pieces x) = true ↔
    ∃ e ∈ parts x.term, score i < val score e := by
  have w := term_parts x
  generalize x.term = a at p w ⊢
  cases p with
  | empty => rw [skip_nil w];simp [parts]
  | @leaf j q => rw [skip_cons (e:=atom j) (ts:=[]) w (.leaf q)];simp [parts]
  | @add e t he _ b _ =>
    rw [skip_cons (e:=e) (ts:=parts t) w he]
    refine ⟨fun s => ⟨_,List.mem_cons_self,s⟩,?_⟩
    rintro ⟨u,m,s⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact s
    exact s.trans_le (b _ m)

theorem prefix_spec (i : ℕ) (p : Normal score x.term) :
    Normal score (prefixName i x).term ∧
    val score (prefixName i x).term = score i + val score x.term := by
  rw [prefix_eq i p]
  split
  · next s =>
    obtain ⟨u,h,k⟩ := (skip_iff p).mp s
    have z := p.member h
    refine ⟨p,?_⟩
    have q : score i < ω ^ val score u := (epsilon i).symm.trans_lt
      ((isNormal_opow one_lt_omega0).strictMono k)
    have g := Ordinal.add_sub_cancel_of_le z.2
    exact (show score i + val score x.term = val score x.term by
      conv => lhs; rw [← g,← add_assoc,add_omega0_opow q,g]).symm
  · next s =>
    have h : Normal score (atom i) := .leaf (epsilon i)
    refine ⟨h.fold p (fun u m => le_of_not_gt fun l => s ((skip_iff p).mpr ⟨u,m,l⟩)),?_⟩
    rw [h.put_val,val_atom,epsilon]

theorem low_iff (p : Normal score a) : (∀ j ∈ leaves a, j < m) ↔ val score a < score m := by
  constructor
  · intro h
    by_contra! le
    obtain ⟨j,g,k⟩ := p.find (epsilon m) le
    exact (increase (h j (first_mem g))).not_ge k
  intro h j z
  exact increase.lt_iff_lt.mp ((supported p j z).2.trans_lt h)

theorem common_low {α : Type} [LinearOrder α] {r : α → Ordinal.{0}} {w : List α} {b : Sized α}
    (v : Cantor.Table.Valid r w) (p : Normal r b.term) (k : Cantor.Table.compress w b = some x) :
    Normal score (number (parts x.term)) ∧ (∀ i ∈ leaves (number (parts x.term)), i < w.length) := by
  obtain ⟨h,q,_⟩ := Cantor.Table.compressed v p k
  rw [h.rebuild]
  exact ⟨h,q⟩

end R5Z.ChargeLabel
