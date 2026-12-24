import R5WGoodPartExtract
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

variable {G : Type} [LinearOrder G] (o : Order a e G)

theorem row_inj : Injective (fun z => a.tails (o.rep z) e) := by
  intro x y f
  change a.tails (o.rep x) e = a.tails (o.rep y) e at f
  apply le_antisymm <;> apply le_of_not_gt <;> rw [o.lt,f] <;> exact R5WKeys.diff_irrefl _

theorem inj : Injective (code a b e ∘ o.rep) :=
  fun _ _ h => row_inj a e o ((code_eq a b e _ _).mp h)

theorem relation (u v : Old V) : LE a b e u v ↔ Relation (code a b e ∘ o.rep) u v := by
  constructor
  · rintro ⟨x,y,rfl,rfl,t⟩
    obtain ⟨z,f⟩ := o.onto x
    obtain ⟨w,g⟩ := o.onto y
    refine ⟨z,w,(code_eq a b e _ _).mpr f,(code_eq a b e _ _).mpr g,le_of_not_gt ?_⟩
    rw [o.lt,f,g];exact t
  rintro ⟨x,y,rfl,rfl,l⟩
  exact ⟨_,_,rfl,rfl,mt (o.lt y x).mpr l.not_gt⟩

def NoLetters := ∀ v : Num V → C, Admissible H (b.code ∘ v) →
  (∀ i j, smallLt H i j → v j < v i) → (∀ i, Used a e (v i)) → False

variable {M : Thin.Model true (n+1) V} {Y' : Rows M.toHeadData} {P' : R5WKeys.Parts M.toHeadData A B}
  (a' : Audit R D P' F Y') (b' : Letters P' F) {Q : Raw (Tests V)}

structure Shelf (G : Type) [LinearOrder G] where
  localOrder : R5WClock.LocalOrder H G
  book : Book b localOrder
  cover : ∀ x : Y.Occ, ∃ g, book.row g = a.tails x e
  price : R5WLogic.Prices localOrder

theorem shelf (h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q)
    (active : ActiveTest Y') (sm : SmallLetters a' b' e) (stop : NoLetters a' b' e) :
    ∃ G : Type, ∃ _ : LinearOrder G, Nonempty (Shelf a' b' e G) := by
  obtain ⟨G,ord,o⟩ := order a' e
  obtain ⟨o⟩ := o
  let c := code a' b' e ∘ o.rep
  have t := (le_test e a' b' active).congr fun z => relation a' b' e o z.1 z.2
  have bd (y : G) : ∃ s : Old V, ∀ x, x ≤ y → Mem (part V) (c x) s := by
    obtain ⟨s,q⟩ := bounds e a' b' sm (o.rep y)
    exact ⟨s,fun x l => q _ (mt (o.lt y x).mpr l.not_gt)⟩
  obtain ⟨p,pr⟩ := Safe.priority R M a'.names
  have no (w : Num V → G) (r : Admissible M.toHeadData (c ∘ w))
      (d : letI := numOrder M.toHeadData; StrictAnti w) : False := by
    obtain ⟨v,u,l,y⟩ := extract e a' b' h (o.rep ∘ w) r (fun _ _ g => (o.lt ..).mp (d g))
    exact stop v u l y
  let L : R5WClock.LocalOrder M.toHeadData G := ⟨c,inj a' b' e o,t.read,bd,
    minimum_of_no_path a'.names h _ pr (inj a' b' e o) t no⟩
  have sq := squares (M := M) (P := L.LECode) t
  obtain ⟨price⟩ := R5WLogic.local_prices M L (by
    intro y
    obtain ⟨s,k⟩ := bd y
    obtain ⟨N,D,j,x,m,q,r,v⟩ := sq s
    exact ⟨s,N,D,j,x,m,q,r,k,v⟩)
  exact ⟨G,ord,⟨L,⟨_,row_inj a' e o,o.lt,fun x => (exact_code a' b' e (o.rep x)).2⟩,o.onto,price⟩⟩

def Priced := ∃ (G : Fin (n+1) → Type) (_ : ∀ i, LinearOrder (G i))
    (L : ∀ i, R5WClock.LocalOrder H (G i)) (W : Archive a L),
    W.letters = b ∧ Nonempty (∀ i, R5WLogic.Prices (L i))

theorem archive (h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q)
    (active : ActiveTest Y') (sm : ∀ i, SmallLetters a' b' i) (stop : ∀ i, NoLetters a' b' i) :
    Priced a' b' := by
  choose G ord s using fun i => shelf i a' b' h active (sm i) (stop i)
  let S := fun i => (s i).some
  exact ⟨G,ord,fun i => (S i).localOrder,⟨b',fun i => (S i).book,fun i => (S i).cover⟩,rfl,⟨fun i => (S i).price⟩⟩
end
end R5WGoodPart
