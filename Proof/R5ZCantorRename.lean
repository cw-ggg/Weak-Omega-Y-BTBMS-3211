import R5ZCantorMove
/-! Order-preserving relabelling on an arbitrary common set of epsilon leaves. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Cantor
open Form
open Ordinal hiding zero
open scoped Ordinal
variable {α β γ : Type}

inductive Across (G : α → β → Prop) : Form α → Form β → Prop where
  | empty : Across G zero zero
  | entry {x y} (h : G x y) : Across G (atom x) (atom y)
  | join {a b c d} (p : Across G a c) (q : Across G b d) : Across G (more a b) (more c d)

structure Increasing (r : α → Ordinal.{0}) (s : β → Ordinal.{0}) (G : α → β → Prop) : Prop where
  fixed : ∀ {x y}, G x y → ω ^ r x = r x → ω ^ s y = s y
  lt : ∀ {x y u v}, G x u → G y v → (r x < r y ↔ s u < s v)

namespace Across
variable {G : α → β → Prop} {H : β → γ → Prop} {a b : Form α} {c d : Form β}
variable {r : α → Ordinal.{0}} {s : β → Ordinal.{0}}

theorem of_run {f : α → Option β} {i : ℕ} (p : run f i a = some c) :
    Across (fun x y => f x = some y) a c := by
  induction i generalizing a c with
  | zero => contradiction
  | succ i ih =>
    cases a with
    | zero => obtain rfl := (Option.some.inj p).symm;exact .empty
    | atom => obtain ⟨_,g,rfl⟩ := leaf.mp p;exact .entry g
    | more => obtain ⟨_,_,u,v,rfl⟩ := run_more.mp p;exact .join (ih u) (ih v)

theorem reverse (p : Across G a c) : Across (fun u x => G x u) c a := by
  induction p with
  | empty => exact .empty
  | entry h => exact .entry h
  | join _ _ x y => exact .join x y

theorem sub (p : Across G a c) {F : α → β → Prop} (h : ∀ x y, G x y → F x y) : Across F a c := by
  induction p with
  | empty => exact .empty
  | entry k => exact .entry (h _ _ k)
  | join _ _ x y => exact .join x y

theorem compose {e : Form γ} (p : Across G a c) (q : Across H c e) :
    Across (fun x z => ∃ y, G x y ∧ H y z) a e := by
  induction p generalizing e with
  | empty => cases q;exact .empty
  | entry h => cases q with | entry t => exact .entry ⟨_,h,t⟩
  | join _ _ x y => cases q with | join f g => exact .join (x f) (y g)

theorem each (p : Across G a c) {x : α} (m : x ∈ leaves a) :
    ∃ y ∈ leaves c, G x y := by
  induction p with
  | empty => contradiction
  | entry h => obtain rfl := List.mem_singleton.mp m;exact ⟨_,List.mem_singleton_self _,h⟩
  | join _ _ u v =>
    rcases List.mem_append.mp m with k|k
    · obtain ⟨y,l,h⟩ := u k;exact ⟨_,List.mem_append_left _ l,h⟩
    obtain ⟨y,l,h⟩ := v k;exact ⟨_,List.mem_append_right _ l,h⟩

theorem part (p : Across G a c) (m : d ∈ parts c) : ∃ b ∈ parts a, Across G b d := by
  induction p with
  | empty => contradiction
  | entry h => obtain rfl := List.mem_singleton.mp m;exact ⟨_,List.mem_singleton_self _,.entry h⟩
  | join f _ _ k =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,f⟩
    obtain ⟨u,v,g⟩ := k m;exact ⟨_,List.mem_cons_of_mem _ v,g⟩

theorem compare (h : Increasing r s G) (p : Across G a c) (q : Across G b d) (n : ℕ) :
    compareAt (fun x y => decide (r x < r y)) n a b =
      compareAt (fun x y => decide (s x < s y)) n c d := by
  induction n generalizing a b c d with
  | zero => rfl
  | succ n ih =>
    change compareStep _ (compareAt _ n) a b = compareStep _ (compareAt _ n) c d
    cases p <;> cases q <;> simp only [compareStep]
    · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact h.lt (by assumption) (by assumption)
    · rw [ih (by assumption) (.entry (by assumption))]
    · rw [ih (by assumption) (.entry (by assumption))]
    · rw [ih (by assumption) (by assumption),ih (by assumption) (by assumption),ih (by assumption) (by assumption)]

theorem order (h : Increasing r s G) (p : Across G a c) (q : Across G b d)
    (l : Normal r a) (m : Normal r b) (u : Normal s c) (v : Normal s d) :
    val r a < val r b ↔ val s c < val s d := by
  have z {δ : Type} (r : δ → Ordinal.{0}) : Accurate r (fun i j => decide (r i < r j)) :=
    fun _ _ _ _ => by simp
  let n := max (max (depth a) (depth b)) (max (depth c) (depth d))
  rw [← compare_exact (z r) n l m (by unfold n;omega) (by unfold n;omega),
      compare h p q,compare_exact (z s) n u v (by unfold n;omega) (by unfold n;omega)]

theorem lawful (h : Increasing r s G) (p : Across G a c) (l : Normal r a) : Normal s c := by
  induction p with
  | empty => exact .empty
  | entry g => cases l with | leaf f => exact .leaf (h.fixed g f)
  | @join a b c d p q i j =>
    cases l with
    | add v w bnd k =>
      have e := i v
      have t := j w
      refine .add e t ?_ ?_
      · intro y m
        obtain ⟨x,u,r'⟩ := q.part m
        rw [← not_lt,← order h p r' v (w.member u).1 e (t.member m).1]
        exact (bnd x u).not_gt
      rintro _ rfl rfl
      cases p;cases q;exact k _ rfl rfl

theorem strict (h : Increasing r s G) (p : Across G a c) (q : Across G b d)
    (l : Normal r a) (m : Normal r b) : val r a < val r b ↔ val s c < val s d :=
  order h p q l m (p.lawful h l) (q.lawful h m)

theorem equal (h : Increasing r s G) (p : Across G a c) (q : Across G b d)
    (l : Normal r a) (m : Normal r b) : val r a = val r b ↔ val s c = val s d := by
  rw [le_antisymm_iff,le_antisymm_iff,←not_lt,←not_lt,←not_lt,←not_lt,
    strict h p q l m,strict h q p m l]

theorem execute (p : Across G a c) {f : α → Option β} (k : ∀ x y, G x y → f x = some y)
    {n : ℕ} (h : depth a ≤ n) : run f n a = some c := by
  induction p generalizing n with
  | empty => cases n with
    | zero => exact ((depth_pos _).not_ge h).elim
    | succ => rfl
  | entry e => cases n with
    | zero => exact ((depth_pos _).not_ge h).elim
    | succ => exact leaf.mpr ⟨_,k _ _ e,rfl⟩
  | @join a b c d p q i j =>
    change max (depth a) (depth b) + 1 ≤ n at h
    cases n with
    | zero => omega
    | succ => exact run_more.mpr ⟨_,_,i (by omega),j (by omega),rfl⟩

theorem refineGraph (p : Across G a c) {F : α → β → Prop}
    (h : ∀ x ∈ leaves a, ∀ y, G x y → F x y) : Across F a c := by
  induction p with
  | empty => exact .empty
  | entry k => exact .entry (h _ (List.mem_singleton_self _) _ k)
  | join _ _ x y =>
    exact .join (x fun _ l => h _ (List.mem_append_left _ l))
      (y fun _ l => h _ (List.mem_append_right _ l))

theorem change {F : α → Option β} {A : Sized α} {C : Sized β}
    (h : changeNames F A = some C) : Across (fun x y => F x = some y) A.term C.term :=
  of_run (change_iff.mp ⟨C,h,rfl⟩)

end Across
end R5Z.Cantor
