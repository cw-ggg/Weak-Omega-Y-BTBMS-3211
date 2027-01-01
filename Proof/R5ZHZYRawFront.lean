import R5ZHZYRawPrice
import R5ZHZYFront
/-! 参照 R5ZHZYL.coordinate 和 collapse，保留同一 Shelf 的排名等式。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZHZYRaw
open R5ZHZYL
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadClock R5WDescent R5WRegister R5WChoose R5WArrivals R5WGoodPart
open BoundedDef HullTriangle R4Forest R5WFreeze R5WChanges R5WChart R5WPrices
open R5ZHZYCover.Price
noncomputable section
variable {U A B C K L : Type} {V : ℕ → U → U → Prop} {M : Bare.Ground V} {k m b : ℕ}
  {Q : Raw (Tests V)} [LinearOrder K] [LinearOrder L] [LinearOrder C] [LinearOrder A] [LinearOrder B]
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} {D : R5WCode.Decoder 1}
  {Y : Rows M.toHeadData} {P : R5WKeys.Parts M.toHeadData A B} {F : Alphabet A C}
  (a : Audit R D P F Y) (c : Letters P F)
  {Z : Fibre M.toHeadData K (O M.toHeadData)} {T : Table (Old V) Unit L (O M.toHeadData)}
  {closed picked : Old V → Prop}

local notation "H₀" => M.toHeadData

def Certified (pi : (Num V → WithBot C) → O H₀) :=
  ∃ (G : Type) (_ : LinearOrder G) (L : R5WClock.LocalOrder H₀ G),
    (∀ u v, R5WGoodPart.LE a c 1 u v ↔ L.LECode u v) ∧
    ∀ x : Y.Occ, ∀ q, L.Score (code a c 1 x) q ↔ pi (a.tails x 1) = q

theorem coordinate {G : Type} [LinearOrder G] (w : Shelf a c 1 G)
    (rel : ∀ u v, R5WGoodPart.LE a c 1 u v ↔ w.localOrder.LECode u v) :
    ∃ pi, Certified (M:=M) a c pi ∧ Coordinates (M := M) a pi := by
  classical
  let pi := fun u => if h : ∃ i, w.book.row i = u then w.price.rank h.choose else zero H₀
  choose g hg using w.cover
  have eq (x : Y.Occ) : pi (a.tails x 1) = w.price.rank (g x) := by
    have t := w.cover x
    rw [show pi _ = _ from dif_pos t,w.book.inj (t.choose_spec.trans (hg x).symm)]
  have onto (i : G) : ∃ x, g x = i := by
    obtain ⟨x,_,e,_,_⟩ := (rel _ _).mpr (w.localOrder.le_code.mpr (le_refl i))
    refine ⟨x,w.book.inj ?_⟩
    rw [hg]
    funext j
    apply letter_ext c
    intro y
    rw [← (exact_code a c 1 x).2,← w.book.atCode,e]
  refine ⟨pi,⟨G,_,w.localOrder,rel,?_⟩,?_,?_,?_,?_,?_⟩
  · intro x q
    have h : code a c 1 x = w.localOrder.code (g x) := by
      have z := (rel _ _).mpr (w.localOrder.le_code.mpr (le_refl (g x)))
      obtain ⟨y,_,e,_,_⟩ := z
      rw [← e,code_eq]
      funext i
      apply letter_ext c
      intro b
      rw [← (exact_code a c 1 y).2,e,w.book.atCode,hg]
    rw [h,eq]
    exact w.price.eq _ _
  · simp only [eq];exact w.price.rank_eval (b := g) (w.book.read a c 1 g hg)
  · intro x y;rw [eq,eq,w.price.strict.lt_iff_lt,w.book.lt,hg,hg]
  · intro x y;rw [eq,eq,w.price.strict.injective.eq_iff,← w.book.inj.eq_iff,hg,hg]

  · refine ⟨_,w.book.read a c 1 g hg,?_⟩
    intro x
    obtain ⟨s,r,t,_⟩ := (w.price.eq (g x) _).mpr rfl
    obtain ⟨f,h⟩ := SetRank.graph M.model t.min
    refine ⟨f,fun u v => ?_⟩
    rw [h]
    constructor
    · intro z
      obtain ⟨i,rfl,l⟩ := t.mem z.mem
      obtain ⟨y,rfl⟩ := onto i
      obtain ⟨_,_,q,p⟩ := (w.price.eq (g y) _).mpr rfl
      exact ⟨y,rfl,by rw [eq,eq];exact w.price.strict.monotone l,
        by rw [eq];exact SetRank.unique M.model t.min (q.extend t l p) z⟩
    rintro ⟨y,rfl,l,rfl⟩
    rw [eq,eq,w.price.strict.le_iff_le] at l
    obtain ⟨_,_,q,p⟩ := (w.price.eq (g y) _).mpr rfl
    rw [eq];exact q.extend t l p
  intro x z l
  rw [eq] at l
  obtain ⟨_,_,t,p⟩ := (w.price.eq (g x) _).mpr rfl
  obtain ⟨_,_,v⟩ := (t.pred p _).mp ((lt_iff H₀ _ _).mp l)
  obtain ⟨i,rfl,b⟩ := t.mem v.mem
  obtain ⟨y,rfl⟩ := onto i
  obtain ⟨_,_,q,w'⟩ := (w.price.eq (g y) _).mpr rfl
  exact ⟨y,by rw [eq];exact obj_inj H₀ (SetRank.unique M.model t.min (q.extend t b w') v)⟩

theorem collapse (gl : Bare.Global H₀ (k+2)) (h : letI := numOrder H₀; KeyDecode.Numbers Q)
    (active : ActiveTest Y) (W : Blocks H₀ Z T (Used a 1) c.code)
    (pay : Payments W closed picked)
    (small : ∀ t : Label H₀, ∃ u : Old V, ∀ x,
      T.member x ∨ Z.member x ∧ Z.name x ≤ t → Mem (part V) x u) :
    let output := ∃ pi, Certified (M:=M) a c pi ∧ Coordinates (M := M) a pi
    letI := numOrder H₀
    letI := numBot (H := H₀) h
    ∀ J : Tails (Num V) (Old V), J.admissible = Admissible H₀ →
    (∀ x, closed x → T.selected J x) → (∀ x, picked x → Protected h Z J x) →
    output := by
  intro output J adm cl pick
  have no : NoLetters a c 1 := by
    intro v ad lt use
    exact stop W pay gl a.names h c.inj ad use J adm cl pick (fun {_ _} l => lt _ _ l)
  obtain ⟨_,_,w,rel⟩ := R5ZHZYL.shelf 1 a c gl h active (bound W pay gl a.names small) no
  exact coordinate a c w rel

open R5ZHZYFront (Front Chosen assemble quota)
open R5ZHZYScan.Times
variable {ℓ : ℕ} (X : Front M R ℓ)

theorem prices (chosen : Chosen X.toBasis)
    (ok : ∀ j, (R5ZHZYScr.screen (k+1) b).pass (Tests V) (X.d j)) :
    ∃ pi, ∃ p : R5ZHZYL.Prices (M := M) X.audit (quota X ok) pi,
      ∀ L : Layout (index X.audit (quota X ok) pi), Nonempty (Priced (assemble X ok pi p L)) := by
  obtain ⟨W,pay⟩ := R5ZHZYFront.Order.actual 1 X
  obtain ⟨pi,⟨G,o,T,l,e⟩,q⟩ := collapse X.audit X.letters X.gl X.pre.h X.active W pay X.raw_bound
    X.pre.D X.pre.adm (by rintro _ ⟨i,rfl⟩;exact chosen i) X.pre.protect
  exact ⟨pi,prices_of_coordinate X.audit (quota X ok) q,fun _ => ⟨⟨X.letters,G,T,l,e⟩⟩⟩
end
end R5ZHZYRaw
