import R5ZCharge
/-! 反读的另一方向只要求三个局部条件。高幂指数中确有叶，单叶已折叠，首项没有被后项吸收。 -/
set_option autoImplicit false
namespace R5Z.Charge
variable {α : Type}

def Kept (e v : Code α) : Prop := ∀ h, e = .atom h → v ≠ .low [] ∧ absorbs h v = false

inductive Reduced : Code α → Prop where
  | low (v : List α) : Reduced (.low v)
  | atom (h : Nat) : Reduced (.atom h)
  | plus {e v : Code α} : Reduced e → Reduced v → (∃ i, top e = some i) →
      Kept e v → Reduced (.plus e v)

theorem put_kept {e v : Code α} (k : Kept e v) : put e v = .plus e v := by
  cases e with
  | atom h =>
    cases v with
    | low t => cases t with
      | nil => exact ((k h rfl).1 rfl).elim
      | cons => rfl
    | atom | plus => rfl
  | low | plus => rfl

theorem read_plus (e v : Code α) :
    read (.plus e v) = .tree ((top e).getD 0) (inside e) (read v) := rfl

theorem pack_read_both {c : Code α} (ok : Reduced c) :
    pack (read c) = c ∧ ∀ h, top c = some h → charge h (pack (inside c)) = c := by
  induction ok with
  | low v => exact ⟨rfl, fun _ z => by contradiction⟩
  | atom i =>
    refine ⟨rfl,fun h z => ?_⟩
    obtain rfl := (Option.some.inj z : i = h)
    rfl
  | @plus e v _ _ hh k ie iv =>
    obtain ⟨i,z⟩ := hh
    have p : pack (read (.plus e v)) = .plus e v := by
      rw [read_plus,z,Option.getD_some,pack_tree,ie.2 i z,iv.1,put_kept k]
    refine ⟨p,fun h a => ?_⟩
    obtain rfl := (Option.some.inj (z.symm.trans a) : i = h)
    cases e with
    | low => contradiction
    | atom j =>
      obtain rfl := (Option.some.inj z : j = i)
      change charge j (pack (read v)) = _
      rw [iv.1,charge,(k j rfl).2,if_neg (by decide : ¬ false = true),put_kept k]
    | plus u t =>
      change charge i (pack (read (.plus (.plus u t) v))) = _
      have b : absorbs i (.plus (.plus u t) v) = true := by
        change (top u == some i) = true
        exact beq_iff_eq.mpr z
      rw [p,charge,b,if_pos rfl]

theorem pack_read {c : Code α} (ok : Reduced c) : pack (read c) = c := (pack_read_both ok).1

noncomputable def codeTrace : Code α → List Nat :=
  Code.rec (motive := fun _ => List Nat) (fun _ => []) (fun h => [h]) (fun _ _ u v => u ++ v)

noncomputable def trace : Layer α → List Nat :=
  Layer.rec (motive := fun _ => List Nat) (fun _ => []) (fun h _ _ u v => h :: (u ++ v))

theorem trace_put (e v : Code α) : codeTrace (put e v) = codeTrace e ++ codeTrace v := by
  cases e <;> cases v <;> try rfl
  rename_i t
  cases t <;> rfl

theorem trace_top {c : Code α} {h : Nat} (p : top c = some h) :
    ∃ t, codeTrace c = h :: t := by
  induction c with
  | low => contradiction
  | atom i => obtain rfl := (Option.some.inj p : i = h);exact ⟨[],rfl⟩
  | plus e v ie _ =>
    obtain ⟨t,a⟩ := ie p
    change ∃ t, codeTrace e ++ codeTrace v = h :: t
    rw [a]; exact ⟨_,rfl⟩

theorem trace_charge (h : Nat) (c : Code α) :
    codeTrace (charge h c) = h :: codeTrace c ∨
      (codeTrace (charge h c) = codeTrace c ∧ ∃ t, codeTrace c = h :: t) := by
  unfold charge
  split
  · next p =>
    right
    refine ⟨rfl,trace_top ?_⟩
    unfold absorbs at p
    split at p
    · exact eq_of_beq p
    contradiction
  left;rw [trace_put];rfl

/-- 任意一组指定名字的首次出现。 -/
theorem first (p : Nat → Bool) (u : Layer α) :
    (codeTrace (pack u)).find? p = (trace u).find? p := by
  induction u with
  | low => rfl
  | tree h t v it iv =>
    change _ = (h :: (trace t ++ trace v)).find? p
    rw [pack_tree,trace_put]
    have q : (codeTrace (charge h (pack t))).find? p = (h :: trace t).find? p := by
      rw [List.find?_cons,← it]
      rcases trace_charge h (pack t) with e|⟨e,w,l⟩
      · rw [e,List.find?_cons]
      rw [e,l,List.find?_cons];cases p h <;> rfl
    change _ = ((h :: trace t) ++ trace v).find? p
    rw [List.find?_append,List.find?_append,q,iv]

theorem support (u : Layer α) (h : Nat) : h ∈ codeTrace (pack u) ↔ h ∈ trace u := by
  have w := first (fun i => i == h) u
  have q : ∀ l : List Nat, l.find? (fun i => i == h) = some h ↔ h ∈ l := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => by_cases eq : a = h <;> simp [eq,ih,Ne.symm]
  rw [← q,← q,w]

end R5Z.Charge
