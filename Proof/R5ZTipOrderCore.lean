import R5ZTipOrderEven

namespace R5ZTipOrder
open R5ZTipStruct
variable {X A : Type} [LinearOrder X] [SizeOf X]

def cut [SizeOf A] (n : ℕ) (r : ∀ a b : A, max (sizeOf a) (sizeOf b) < n → Prop) (a b : A) :=
  ∃ h, r a b h

def fee (r : Packet X → Packet X → Prop) (a b : ℕ × Packet X) := First (· < ·) r a.1 b.1 a.2 b.2

def tie (S : Side X) (r : Packet X → Packet X → Prop) (s : Tree X → Tree X → Prop) :
    Tip X → Tip X → Prop
  | .odd _ c h,.odd _ d j => First (List.Lex (fee r)) (List.Lex s) c d h j
  | .even _ b w,.even _ c v => Even S r b c w v
  | _,_ => False

variable (S : Side X)
mutual
noncomputable def tips (a b : Tip X) : Prop :=
  a.k < b.k ∨ a.k = b.k ∧ tie S
    (cut (max (sizeOf a) (sizeOf b)) (fun x y _ => packets x y))
    (cut (max (sizeOf a) (sizeOf b)) (fun x y _ => trees x y)) a b
termination_by max (sizeOf a) (sizeOf b)
decreasing_by all_goals assumption
noncomputable def packets (a b : Packet X) : Prop :=
  match a,b with
  | .mk l x,.mk m y => First (List.Lex (cut (max (sizeOf (Packet.mk l x)) (sizeOf (Packet.mk m y)))
      (fun u v _ => trees u v))) (· < ·) l m x y
termination_by max (sizeOf a) (sizeOf b)
decreasing_by all_goals assumption
noncomputable def trees (a b : Tree X) : Prop :=
  match a,b with
  | .mk t p,.mk u q => tips t u ∨ t = u ∧ packets p q
termination_by max (sizeOf a) (sizeOf b)
decreasing_by all_goals (simp only [Tree.mk.sizeOf_spec];omega)
end

open Classical in
noncomputable def less (a b : Tip X) : Bool := decide (tips S a b)

@[simp] theorem lt_iff {a b : Tip X} : less S a b = true ↔ tips S a b := by simp [less]

def charges := List.Lex (fee (packets S))
def forestLT := List.Lex (trees S)

theorem lex_eq {l m : List A} {r s : A → A → Prop}
    (h : ∀ x ∈ l, ∀ y ∈ m, (r x y ↔ s x y)) : List.Lex r l m ↔ List.Lex s l m := by
  induction l generalizing m with
  | nil => cases m <;> simp
  | cons a l ih =>
    cases m with
    | nil => simp
    | cons b m =>
      rw [lex_cons,lex_cons,First,First,h a (.head _) b (.head _),
        ih (m:=m) (fun x i y j => h x (.tail _ i) y (.tail _ j))]

theorem uncut {A : Type} [SizeOf A] {n : ℕ} {x y : A} {r : A → A → Prop}
    (h : sizeOf x < n) (k : sizeOf y < n) :
    cut n (fun u v _ => r u v) x y ↔ r x y :=
  ⟨fun ⟨_,e⟩ => e,fun e => ⟨max_lt h k,e⟩⟩

theorem packet_eq {l m : List (Tree X)} {x y : X} :
    packets S (.mk l x) (.mk m y) ↔ First (forestLT S) (· < ·) l m x y := by
  rw [packets,First,First,forestLT]
  apply or_congr_left
  apply lex_eq
  intro a i b j
  have := List.sizeOf_lt_of_mem i
  have := List.sizeOf_lt_of_mem j
  apply uncut <;> rw [Packet.mk.sizeOf_spec,Packet.mk.sizeOf_spec] <;> omega

theorem tree_eq {t u : Tip X} {p q : Packet X} :
    trees S (.mk t p) (.mk u q) ↔ First (tips S) (packets S) t u p q := by rw [trees];rfl

theorem even_cut {b c : X} {w v : List (Packet X)} {n : ℕ}
    (h : sizeOf w < n) (k : sizeOf v < n) :
    Even S (cut n (fun x y _ => packets S x y)) b c w v ↔ Even S (packets S) b c w v := by
  classical
  let l := w ++ v
  have small (x) (i : x ∈ l) : sizeOf x < n := by
    rcases List.mem_append.mp i with a|a
    · exact (List.sizeOf_lt_of_mem a).trans h
    exact (List.sizeOf_lt_of_mem a).trans k
  let f := S.num ∘ index (cut n (fun x y _ => packets S x y)) l
  let g := S.num ∘ index (packets S) l
  have eq (z : List (Packet X)) (s : z ⊆ l) : z.map f = z.map g := by
    apply List.map_congr_left
    intro x i
    simp only [f,g,Function.comp_apply,index]
    congr 2
    apply List.filter_congr
    intro y j
    simp only [uncut (small _ (List.mem_dedup.mp j)) (small _ (s i))]
  change (∃ x y, S.F.install b (w.map f) = some x ∧ S.F.install c (v.map f) = some y ∧ x < y) ↔ _
  rw [eq w (List.subset_append_left _ _),eq v (List.subset_append_right _ _)];rfl

theorem tip_eq (a b : Tip X) : tips S a b ↔
    a.k < b.k ∨ a.k = b.k ∧ tie S (packets S) (trees S) a b := by
  rw [tips]; apply or_congr_right; apply and_congr_right;intro _
  cases a <;> cases b <;> simp only [tie,iff_self]
  · unfold First; apply or_congr
    · apply lex_eq
      intro x i y j
      have l := List.sizeOf_lt_of_mem i
      have m := List.sizeOf_lt_of_mem j
      unfold fee First
      apply or_congr_right;apply and_congr_right;intro _
      cases x;cases y
      simp only [Prod.mk.sizeOf_spec] at l m
      apply uncut <;> simp only [Tip.odd.sizeOf_spec] <;> omega
    apply and_congr_right;intro _;apply lex_eq
    intro x i y j
    have := List.sizeOf_lt_of_mem i
    have := List.sizeOf_lt_of_mem j
    apply uncut <;> simp only [Tip.odd.sizeOf_spec] <;> omega
  apply even_cut <;> simp only [Tip.even.sizeOf_spec] <;> omega

end R5ZTipOrder
