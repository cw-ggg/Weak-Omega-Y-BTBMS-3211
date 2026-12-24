import R5WPricesRun
import R5WPricesGraph
import R5WArrivalsBare
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WGoodPart
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WChanges R5WChart Classical
open HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : Nat} {D : R5WCode.Decoder n} [LinearOrder A] [LinearOrder C] [LinearOrder B]
  {P : R5WKeys.Parts H A B} {F : Alphabet A C} {Y : Rows H}
  {x y : X → Old V} {i j k : X → Num V}
  (a : Audit R D P F Y) (b : Letters P F) (e : Fin (n+1))

def place (r : Old V) (k j : Num V) :=
  add R (offset R D a.names a.test (n-e.val) r (R.S k)) j

def rawAt (r : Old V) (k j : Num V) :=
  normal R D H P.height r (R.S k) (place a e r k j)

def bareAt (r : Old V) (k j : Num V) : WithBot A :=
  if F.lo (n-e.val) ≤ rawAt a e r k j then rawAt a e r k j else ⊥

theorem raw_test (t : Term H Γ (old ∘ x)) (l : Calc H Γ i) (u : Calc H Γ k)
    (v : Term H Γ (old ∘ y)) (h : Calc H Γ j) :
    R5WKeys.PairTest H Γ (fun z => rawAt a e (x z) (i z) (k z))
      (fun z => rawAt a e (y z) (j z) (k z)) := by
  have d := R5WKeys.apply_test R a.names Raw.PR.id.succ l
  have f := R5WKeys.apply_test R a.names Raw.PR.id.succ h
  have w := R5WKeys.sum_test R a.names (offset_def R D a.names a.test (n-e.val) t d) u
  have s := R5WKeys.sum_test R a.names (offset_def R D a.names a.test (n-e.val) v f) u
  have p := index_def R D a.names t d w
  have q := index_def R D a.names v f s
  have g : R5WKeys.PairTest H Γ (fun z => P.height (x z) (index R D H (x z) (R.S (i z)) (place a e (x z) (i z) (k z))))
      (fun z => P.height (y z) (index R D H (y z) (R.S (j z)) (place a e (y z) (j z) (k z)))) :=
    ⟨P.height_lt t v p q,P.height_lt v t q p⟩
  have r := g.pad (R5WKeys.lt_test R a.names w (R5WPrices.size_def R D a.names t d))
    (R5WKeys.lt_test R a.names s (R5WPrices.size_def R D a.names v f))
  simp only [rawAt,form]
  convert r using 1 <;> funext z <;> split <;> simp_all [place]

theorem present (t : Term H Γ (old ∘ x)) (l : Calc H Γ i) (u : Calc H Γ k) :
    Def H Γ (fun z => F.lo (n-e.val) ≤ rawAt a e (x z) (i z) (k z)) := by
  have d := R5WKeys.apply_test R a.names Raw.PR.id.succ l
  exact level R D a.names a.test _ t d
    (R5WKeys.sum_test R a.names (offset_def R D a.names a.test (n-e.val) t d) u)

theorem test_lt (t : Term H Γ (old ∘ x)) (l : Calc H Γ i) (u : Calc H Γ k)
    (v : Term H Γ (old ∘ y)) (h : Calc H Γ j) :
    Def H Γ (fun z => bareAt a e (x z) (i z) (k z) < bareAt a e (y z) (j z) (k z)) := by
  refine ((present a e v h u).and ((present a e t l u).imp (raw_test a e t l u v h).lt)).congr ?_
  intro z
  unfold bareAt
  split_ifs with m p p
  · simp [m,p]
  · simp [p]
  · exact iff_of_true ⟨p,fun t => (m t).elim⟩ ((WithBot.bot_lt_coe _).trans_le p)
  simp [p]

theorem earlier_def (t : Term H Γ (old ∘ x)) (l : Calc H Γ i)
    (v : Term H Γ (old ∘ y)) (h : Calc H Γ j) :
    Def H Γ (fun z => Diff (bareAt a e (x z) (i z)) (bareAt a e (y z) (j z))) := by
  have u : Calc H (up Γ nat) (Prod.snd : X × Num V → _) := Eval.number H (Term.snd H _ _)
  exact R5WKeys.PairTest.first R a.names
    ⟨test_lt a e (x := x ∘ Prod.fst) (y := y ∘ Prod.fst) (t.fst _) (l.fst _) u (v.fst _) (h.fst _),
     test_lt a e (x := y ∘ Prod.fst) (y := x ∘ Prod.fst) (v.fst _) (h.fst _) u (t.fst _) (l.fst _)⟩

theorem upper (z : Y.Occ) (k : Num V) : rawAt a e z.val.1 z.val.2 k < F.lo (n-e.val+1) := by
  let t := (a.split z).start e
  have l : t ≤ add R t k := ((PA.numbers R.toRaw).add_zero _).symm.le.trans
    ((R5WBlocks.shift_strict R t).monotone (R5WBlocks.zero_le R k))
  exact lt_of_not_ge fun h => l.not_gt (((a.split z).spec e _).mpr h)

theorem compare_at (z w : Y.Occ) (k : Num V) :
    bareAt a e z.val.1 z.val.2 k < bareAt a e w.val.1 w.val.2 k ↔ a.tails z e k < a.tails w e k := by
  let s := rawAt a e z.val.1 z.val.2 k
  let t := rawAt a e w.val.1 w.val.2 k
  let d := n-e.val
  change (if F.lo d ≤ s then s else ⊥) < (if F.lo d ≤ t then t else ⊥) ↔ F.extract d s < F.extract d t
  by_cases r : F.lo d ≤ t
  · rw [if_pos r]
    by_cases l : F.lo d ≤ s
    · rw [if_pos l]
      refine ⟨fun q => F.extract_lt d q r (upper a e w k),fun q => lt_of_not_ge fun u => ?_⟩
      rcases u.eq_or_lt with h|h
      · exact q.ne (congrArg _ h.symm)
      exact q.not_ge (F.extract_lt d h l (upper a e z k)).le
    rw [if_neg l]
    exact iff_of_true ((WithBot.bot_lt_coe _).trans_le r)
      (F.extract_lt d ((lt_of_not_ge l).trans_le r) r (upper a e w k))
  simp [r,Alphabet.extract]

theorem compare_word (z w : Y.Occ) :
    Diff (bareAt a e z.val.1 z.val.2) (bareAt a e w.val.1 w.val.2) ↔ Diff (a.tails z e) (a.tails w e) := by
  unfold Diff
  refine exists_congr fun k => and_congr (forall_congr' fun j => forall_congr' fun _ => ?_) (compare_at a e z w k)
  rw [← not_ne_iff,ne_iff_lt_or_gt,compare_at a e z w,compare_at a e w z,← ne_iff_lt_or_gt,not_ne_iff]

structure Order (G : Type) [LinearOrder G] where
  rep : G → Y.Occ
  onto : ∀ w : Y.Occ, ∃ z, a.tails (rep z) e = a.tails w e
  lt : ∀ z w, z < w ↔ Diff (a.tails (rep z) e) (a.tails (rep w) e)

theorem order : ∃ G : Type, ∃ _ : LinearOrder G, Nonempty (Order a e G) := by
  let f := fun z : Y.Occ => bareAt a e z.val.1 z.val.2
  obtain ⟨K,o,key,lt,eq⟩ := R5WKeys.realize R a.names f (fun z w =>
    test_lt a e (x := fun _ => z.val.1) (y := fun _ => w.val.1) (Term.const H (.old z.val.1.property))
      (Eval.constant H z.val.2) (Eval.number H (a := id) (.inl rfl))
      (Term.const H (.old w.val.1.property)) (Eval.constant H w.val.2))
  let S := Set.range key
  let rep := fun z : S => z.property.choose
  have hit (z : S) : key (rep z) = z.val := z.property.choose_spec
  refine ⟨S,inferInstance,⟨rep,fun w => ⟨⟨key w,w,rfl⟩,?_⟩,fun x y => ?_⟩⟩
  · let z : S := ⟨key w,w,rfl⟩
    have g := (eq (rep z) w).mp (hit z)
    funext j
    exact le_antisymm (le_of_not_gt (fun h => ((compare_at a e w (rep z) j).mpr h).ne (congrFun g.symm _)))
      (le_of_not_gt (fun h => ((compare_at a e (rep z) w j).mpr h).ne (congrFun g _)))
  exact (show x.val < y.val ↔ key (rep x) < key (rep y) by rw [hit,hit]).trans
    ((lt _ _).trans (compare_word a e _ _))
end
end R5WGoodPart
