import R5WReadRows

/-! From complete siblings to a candidate of the very same bottom issuance. -/
set_option autoImplicit false
namespace R5WRead
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U B K S L J : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {A : Raw (Tests V)}
  [LinearOrder B] [LinearOrder K] [LinearOrder S] [LinearOrder L] [LinearOrder J]

def Rows.used (R : Rows H B) (x : Old V) : Prop :=
  letI := numOrder H
  ∃ n j, j < R.len n ∧ R.child n j = x

/-- Closed, inherited, and newly issued children are ordered by the label.
The bit distinguishes two forms of newly issued child, a repeated bare
parent and an unconsumed first head with a nonempty height. -/
structure Split (R : Rows H B) where
  tag : Old V → Label H
  flag : Old V → Bool
  low : Def V (up {old} (mark (H := H))) (fun z => tag z.1 = ↑z.2)
  order : ∀ x y, R.used x → R.used y → R.key x < R.key y →
    tag x < tag y ∨ tag x = tag y ∧ flag x ≤ flag y

variable {R : Rows H B}

theorem Split.constant (W : Split R) (names : BareRun.Named H)
    (h : letI := numOrder H; KeyDecode.Numbers A) (weak : R.Weak) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ D : Tails (Num V) (Old V), D.admissible = Admissible H →
    (∀ n m, n < m → R.Earlier m n) →
    ∃ v, D.admissible v ∧ StrictAnti (R.key ∘ v) ∧ (∀ i, R.used (v i)) ∧
      (∀ i, W.tag (v i) = W.tag (v ⊥)) ∧ ∀ i, W.flag (v i) = W.flag (v ⊥) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm desc
  obtain ⟨v,av,lt,used⟩ := R.extract names h weak desc
  obtain ⟨i,mn⟩ := nameMin av W.tag W.low
  have pair (j k) (le : j ≤ k) : W.tag (v k) < W.tag (v j) ∨
      W.tag (v k) = W.tag (v j) ∧ W.flag (v k) ≤ W.flag (v j) := by
    rcases le.eq_or_lt with rfl|l
    · exact .inr ⟨rfl,le_rfl⟩
    exact W.order _ _ (used _) (used _) (lt l)
  have eq (j) (l : i ≤ j) := ((pair i j l).resolve_left (mn j).not_gt).1
  have bit : ∃ j, i ≤ j ∧ ∀ k, j ≤ k → W.flag (v k) = W.flag (v j) := by
    by_cases e : ∃ j, i ≤ j ∧ W.flag (v j) = false
    · obtain ⟨j,l,f⟩ := e
      refine ⟨j,l,fun k w => le_antisymm ?_ ?_⟩
      · exact ((pair _ _ w).resolve_left (by rw [eq j l]; exact (mn k).not_gt)).2
      rw [f]; exact Bool.false_le _
    have yes (k) (w : i ≤ k) : W.flag (v k) = true := by
      cases t : W.flag (v k) with
      | false => exact (e ⟨_,w,t⟩).elim
      | true => rfl
    exact ⟨i,le_rfl,fun k l => (yes k l).trans (yes i le_rfl).symm⟩
  obtain ⟨j,l,flag⟩ := bit
  have le (k) : j ≤ D.shift j k := (D.first j).symm.le.trans ((D.mono j).monotone bot_le)
  refine ⟨v ∘ D.shift j,D.closed (by rw [adm]; exact av) j,lt.comp_strictMono (D.mono j),
    fun k => used _,fun k => ?_,fun k => ?_⟩
  · exact (eq _ (l.trans (le k))).trans (eq _ (l.trans (le ⊥))).symm
  exact (flag _ (le k)).trans (flag _ (le ⊥)).symm

/-- Each comparison is local to a pair of real entries. `paid` specifies
a physical witness for replacement, with both size and key inequalities. -/
structure Charges [LinearOrder (Num V)] [OrderBot (Num V)]
    (D : Tails (Num V) (Old V)) (F : Fibre H K S) (C : Table (Old V) Unit L J)
    (slots : Slots H) (d : Num V → Old V) (a : O H) (W : Split R) : Prop where
  within : ∀ x y, R.used x → R.used y → R.key x < R.key y → W.tag x = W.tag y →
    W.flag x = W.flag y →
      (W.tag x = ⊥ → C.key x < C.key y) ∧ (W.tag x ≠ ⊥ → F.key x < F.key y)
  paid : ∀ n j, j < R.len n → let x := R.child n j
    (W.tag x = ⊥ ∧ C.member x ∧ ∃ z, C.selected D z ∧ C.key x < C.key z ∧ C.size x < C.size z) ∨
    (F.member x ∧ F.name x = W.tag x ∧
      (W.tag x = ↑a ∨ ∃ i b z, slots.atSlot (d n) i b ∧ W.tag x = ↑b ∧
        F.selected D z ∧ F.name z = ↑b ∧ F.key x < F.key z ∧ F.size x < F.size z))

/-- A constant-label descending tail is impossible for a paid child. The
remaining case is a bottom candidate, still in the original full fibre. -/
theorem candidate (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (weak : R.Weak) (W : Split R) {F : Fibre H K S} {C : Table (Old V) Unit L J}
    {slots : Slots H} {d : Num V → Old V} {a : O H} :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ D : Tails (Num V) (Old V), D.admissible = Admissible H →
    Charges D F C slots d a W → (∀ n m, n < m → R.Earlier m n) →
    ∃ v, F.candidate D ↑a v ∧ ∀ k, R.used (v k) ∧ W.tag (v k) = ↑a := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm law desc
  obtain ⟨v,av,lt,used,tag,flag⟩ := W.constant names h weak D adm desc
  have compare {i j : Num V} (l : i < j) := law.within _ _ (used j) (used i) (lt l)
    ((tag j).trans (tag i).symm) ((flag j).trans (flag i).symm)
  have openTag (i) (n : W.tag (v i) ≠ ⊥) : F.member (v i) ∧ F.name (v i) = W.tag (v i) := by
    obtain ⟨k,j,l,e⟩ := used i
    rw [← e] at n ⊢
    obtain ⟨m,q,_⟩ := (law.paid k j l).resolve_left fun t => n t.1
    exact ⟨m,q⟩
  have live : W.tag (v ⊥) ≠ ⊥ := by
    intro b
    have bottom (i) := (tag i).trans b
    have pay (i) : C.member (v i) ∧ ∃ z, C.selected D z ∧ C.key (v i) < C.key z ∧
        C.size (v i) < C.size z := by
      obtain ⟨k,j,l,e⟩ := used i
      have eq := bottom i
      rw [← e] at eq ⊢
      apply And.right (a := W.tag (R.child k j) = ⊥)
      apply (law.paid k j l).resolve_right
      rintro ⟨_,_,p|⟨_,_,_,_,p,_⟩⟩ <;> exact WithBot.coe_ne_bot (p.symm.trans eq)
    obtain ⟨_,z,sel,key,size⟩ := pay ⊥
    exact C.replacement D sel key size ⟨v,⟨av,fun i => ⟨(pay i).1,Subsingleton.elim _ _⟩,
      fun {_ j} l => (compare l).1 (bottom j)⟩,rfl⟩
  have ne (i) : W.tag (v i) ≠ ⊥ := (tag i).symm ▸ live
  have run : F.candidate D (W.tag (v ⊥)) v :=
    ⟨av,fun i => ⟨(openTag i (ne i)).1,((openTag i (ne i)).2.trans (tag i))⟩,
      fun {_ j} l => (compare l).2 (ne j)⟩
  obtain ⟨n,j,l,eq⟩ := used ⊥
  have good := law.paid n j l
  dsimp only at good
  rw [eq] at good
  obtain ⟨_,_,fresh|⟨_,_,z,_,e,sel,sz,key,size⟩⟩ := good.resolve_left fun q => live q.1
  · exact ⟨v,fresh ▸ run,fun k => ⟨used k,(tag k).trans fresh⟩⟩
  exact (F.replacement D sel key size ⟨v,by rw [sz,← e]; exact run,rfl⟩).elim

#print axioms Split.constant
#print axioms candidate
end R5WRead
