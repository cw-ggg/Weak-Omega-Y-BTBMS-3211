import R5ZLetterFour

/-! letters.cpp 的 capY。在非空全高段上精确得到一枚双裸块。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {A B : Table} {s t : Expr} {x j i : ℕ} {g : Addr} {d : List ℕ}

def Double (d : List ℕ) := ∃ w, d = 4 :: w ∧ ∀ a ∈ w, 4 < a

def Cap (s : Expr) (d : List ℕ) := ∃ (t : Expr) (x : ℕ),
  Split (code s) (code t) 1 second x ∧ d = t.val.drop 2

structure AnchorFour (A : Table) : Prop where
  head : A.Same (base 0) 2
  mark : A second 1 2
  cap : ∀ {k}, A k 1 2 → k ≤ second
  body : ∀ ⦃i⦄, 2 < i → i < A.n → A.Touch 2 i

theorem AnchorFour.cross (u : AnchorFour A) (o : A.Ordered) : Cross A 1 1 := by
  intro g i j a b v
  obtain rfl : i = 0 := by omega
  refine ⟨?_,Nat.one_pos⟩
  have w : A g 0 1 := by
    rcases b.eq_or_lt with rfl|l
    · exact v
    by_contra k
    obtain ⟨_,_,y,z,_⟩ := o l Nat.one_pos v k
    omega
  exact ((base_peak 0).high ((u.head (by decide : 1 < 2)).mp w)).1.antisymm (minG v)

theorem AnchorFour.upper (u : AnchorFour A) : Upper A := by
  intro j l t
  rcases (show 2 ≤ j from l).eq_or_lt with rfl|b
  · exact ⟨_,_,u.mark,le_rfl,.inr gap⟩
  obtain ⟨_,v⟩ := u.body b t
  exact ⟨_,_,v,by decide,.inl (by decide)⟩

theorem AnchorFour.first (u : AnchorFour (code t)) : t.val.take 3 = [1,2,4] := by
  have w := bound u.mark
  have k : len (Dynamics.take t 3) = 2+1 := List.length_take.trans (min_eq_left (w.trans_eq (code_n _)))
  have f := four_last k (by
    rw [code_take]; exact take_bit.mpr ⟨by decide,(u.head (by decide : 1 < 2)).mpr (base_peak 0).bit⟩)
    (by rw [code_take];exact (u.cross (code_order _)).take _) (by
      rw [code_take]
      refine ⟨take_bit.mpr ⟨by decide,u.mark⟩,?_⟩
      intro h i r
      have l := lt r
      have v := (take_bit.mp r).2
      rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|b
      · exact ⟨u.cap v,fun _ => le_rfl⟩
      exact ⟨(u.cross (code_order _) b (by decide) v).1.le.trans gap.le,fun _ => b.le⟩)
    (by intro h i l r;have := lt r;omega)
  have a : Dynamics.take t 2 = (OmegaY.PTO.root 0).val := code_injective (by
    rw [code_take];exact take_eq u.head (by omega) (base_size 0))
  change t.val.take 3 = (t.val.take 3).take 2 ++ [4] at f
  rw [List.take_take,min_eq_left (by decide : 2 ≤ 3),show t.val.take 2 = [1,2] from congrArg Subtype.val a] at f
  exact f

theorem AnchorFour.strict (u : AnchorFour (code t)) (l : 2 < i) (w : i < len t) :
    4 < t.val[i] := by
  obtain ⟨g,y⟩ := u.body l (w.trans_eq (code_n _).symm)
  let s := Dynamics.take t (i+1)
  have f : len s = i+1 := List.length_take.trans (min_eq_left w)
  have a : AnchorFour (code s) := by
    unfold s;rw [code_take]
    refine ⟨((take_same _ _).restrict (by omega)).trans u.head,
      take_bit.mpr ⟨by omega,u.mark⟩,fun r => u.cap (take_bit.mp r).2,?_⟩
    intro j b z
    rw [take_n] at z
    obtain ⟨h,v⟩ := u.body b (lt_min_iff.mp z).2
    exact ⟨_,take_bit.mpr ⟨(lt_min_iff.mp z).1,v⟩⟩
  obtain ⟨n,d⟩ := above_four_last f (a.cross (code_order _)) a.upper
    ((a.head (by decide : 1 < 2)).mpr (base_peak 0).bit) a.mark
    (g:=g) (by unfold s;rw [code_take];exact take_bit.mpr ⟨Nat.lt_succ_self _,y⟩)
  change t.val.take (i+1) = (t.val.take (i+1)).take i ++ [n+5] at d
  rw [List.take_take,min_eq_left (Nat.le_succ i),List.take_succ_eq_append_getElem w] at d
  rw [(List.cons.inj (List.append_cancel_left d)).1];omega

theorem AnchorFour.double (u : AnchorFour (code t)) : Double (t.val.drop 2) := by
  refine ⟨t.val.drop 3,?_,?_⟩
  · have y := congrArg (List.drop 2) (List.take_append_drop 3 t.val)
    rw [u.first] at y
    exact y.symm
  intro a b
  obtain ⟨i,l,rfl⟩ := List.getElem_of_mem b
  rw [List.getElem_drop]
  exact u.strict (by omega) _

theorem cap_total (u : AllHigh s) : ∃! d, Cap s d := by
  obtain ⟨x,w⟩ := Nat.exists_eq_succ_of_ne_zero (by have := u.wide;omega : len s ≠ 0)
  have h := u.tall (j:=x) (by have := u.wide;omega) (by omega)
  obtain ⟨B,b,_⟩ := split_exists (code_order _) ((code_n _).trans w) h (Loc.head _ _ _)
  obtain ⟨t,rfl⟩ := b.ordered.represent
  refine ⟨t.val.drop 2,⟨t,x,b,rfl⟩,?_⟩
  rintro _ ⟨r,i,a,rfl⟩
  obtain rfl := Nat.succ.inj (a.left.symm.trans b.left)
  rw [code_injective (a.unique b)]

theorem Split.anchor (u : AllHigh s) (v : Split (code s) B 1 second x) : AnchorFour B := by
  have h := u.tall v.cut (by rw [← code_n,v.left];omega)
  refine ⟨v.same.trans u.pre,v.link,v.cap,?_⟩
  intro i l w
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact (v.division (code_order _) h).path (by omega) (by rw [v.width] at w;omega)

theorem cap_spec (u : AllHigh s) (q : Relative s) (v : Cap s d) :
    Double d ∧ d.length+1 = len s ∧ ∃ t : Expr, t.val = 1 :: 2 :: d ∧
      Failure.Local (code t) 2 ∧ rank t = rank s := by
  obtain ⟨t,x,p,rfl⟩ := v
  have h := u.tall p.cut (by rw [←code_n,p.left];omega)
  have a := p.anchor u
  have g := p.left
  have b := p.width
  rw [code_n] at g b
  have e : t.val.take 2 = [1,2] := by
    have z := congrArg (List.take 2) a.first
    rw [List.take_take,min_eq_left (by decide : 2 ≤ 3)] at z
    exact z
  refine ⟨a.double,by rw [List.length_drop];unfold len at *;omega,
    t,?_,p.local_copy (code_order _) h q,p.rank h⟩
  exact (List.take_append_drop 2 t.val).symm.trans (by rw [e];rfl)
end R5Z.Letter
