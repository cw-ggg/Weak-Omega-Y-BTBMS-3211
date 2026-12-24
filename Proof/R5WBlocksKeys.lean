import R5WBlocksGuard

/-! The linear keys are the distinct lower cuts of the actual records. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WBlocks
open R5WInternal R5WCode OneY.PairPTO.ACA Second Classical R5KProgram R5WHistory R4Forest
open OmegaY.PTO.Gap Thin Reduct R5WDescent R5WSeed Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {m : Nat} (D : Decoder m) (d : Num V → Num V)

def rootCode (z : Num V) := ∃ i j, j < total R (d i) ∧ z = recAt R (d i) j

theorem triples (ok : ∀ i, Guard R D (d i)) (x y z : {t // rootCode R d t}) :
    Triple (OuterLT R D) x.val y.val z.val := by
  obtain ⟨x,i,j,hx,rfl⟩ := x
  obtain ⟨y,k,l,hy,rfl⟩ := y
  obtain ⟨z,n,t,hz,rfl⟩ := z
  have top : ∃ u, d i ≤ d u ∧ d k ≤ d u ∧ d n ≤ d u := by
    rcases le_total (d i) (d k) with a|a
    · rcases le_total (d k) (d n) with b|b
      · exact ⟨n,a.trans b,b,le_rfl⟩
      exact ⟨k,a,le_rfl,b⟩
    rcases le_total (d i) (d n) with b|b
    · exact ⟨n,b,a.trans b,le_rfl⟩
    exact ⟨i,le_rfl,a,b⟩
  obtain ⟨u,a,b,c⟩ := top
  obtain ⟨s,mx,_⟩ := roots.pos_spec R len (x := d i) hx
  obtain ⟨r,my,_⟩ := roots.pos_spec R len (x := d k) hy
  obtain ⟨v,mz,_⟩ := roots.pos_spec R len (x := d n) hz
  exact ok u _ a _ s mx _ b _ r my _ c _ v mz

theorem cuts {α : Type} (r : α → α → Prop) (h : ∀ a b c, Triple r a b c) :
    ∃ (K : Type) (_ : LinearOrder K) (f : α → K), ∀ a b, f a < f b ↔ r a b := by
  let lower := fun a => {b | r b a}
  have le (a b) : lower a ≤ lower b ↔ ¬ r b a := by
    constructor
    · exact fun g e => (h b b b).1 (g (show b ∈ lower a from e))
    intro p z q
    exact by_contra fun no => (h z b a).2.2 no p q
  have asymm (a b) (l : r a b) : ¬r b a := fun e => (h a b a).1 ((h a b a).2.1 l e)
  let K := Set.range lower
  let R' := fun x y : K => x.val < y.val
  letI : IsStrictTotalOrder K R' := {
    irrefl := fun x => lt_irrefl x.val
    trans := fun _ _ _ => lt_trans
    trichotomous := by
      rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ x y
      change ¬lower a < lower b at x
      change ¬lower b < lower a at y
      apply Subtype.ext
      exact le_antisymm ((le a b).mpr fun e => y (lt_of_le_not_ge ((le b a).mpr (asymm b a e))
        (mt (le a b).mp (not_not.mpr e)))) ((le b a).mpr fun e => x
        (lt_of_le_not_ge ((le a b).mpr (asymm a b e)) (mt (le b a).mp (not_not.mpr e)))) }
  refine ⟨K,linearOrderOfSTO R',fun a => ⟨lower a,a,rfl⟩,fun a b => ?_⟩
  change lower a < lower b ↔ r a b
  rw [lt_iff_le_not_ge,le,le,not_not]
  exact and_iff_right_of_imp (asymm a b)

theorem keys (H : HeadData V) (ok : ∀ i, Guard R D (d i)) :
    ∃ (K : Type) (_ : LinearOrder K) (key : Old V → K), Realizes R d H D key := by
  let S := {z // rootCode R d z}
  obtain ⟨K,o,f,cmp⟩ := cuts (fun x y : S => OuterLT R D x.val y.val) (triples R D d ok)
  let g : S → Old V := fun a => OldInduction.old H a.val
  let p := fun y => if h : ∃ x, g x = y then (↑(f h.choose) : WithBot K) else ⊥
  have e (x : S) : p (g x) = ↑(f x) := by
    have h : ∃ z, g z = g x := ⟨_,rfl⟩
    have eq : h.choose = x := Subtype.ext (OldInduction.old_inj H h.choose_spec)
    simp only [p,dif_pos h,eq]
  refine ⟨WithBot K,inferInstance,p,?_⟩
  intro i j n k a b
  let x : S := ⟨_,i,j,a,rfl⟩
  let y : S := ⟨_,n,k,b,rfl⟩
  change p (g x) < p (g y) ↔ _
  rw [e,e,WithBot.coe_lt_coe]
  exact cmp x y
end
end R5WBlocks
