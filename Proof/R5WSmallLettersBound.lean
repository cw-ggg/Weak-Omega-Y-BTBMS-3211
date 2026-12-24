import R5WSmallLettersGraph

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WSmallLetters
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WChanges Classical
open HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals R5WKeys
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HullTriangle (mark)
noncomputable section
variable {U X A B C : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {n : ℕ} [LinearOrder A] [LinearOrder B] [LinearOrder C]
  {M : Thin.Model true (n+1) V} {d : TextOrder R M.toHeadData A}
  {P : Parts M.toHeadData A B} {F : Alphabet A C}
  (names : BareRun.Named M.toHeadData) (top : Complete R d P) (b : Letters P F)

include names top in
theorem collect (j : Nat) (a : O M.toHeadData) :
    ∃ s : Old V, ∀ x i, Below R M.toHeadData x (rise R (address R M.toHeadData x) i) a →
      Mem (part V) (b.code (F.strip j (P.height x i))) s := by
  let H := M.toHeadData
  obtain ⟨u,small⟩ := R5WGoodPart.finite_bound M names (obj H (next H a))
  obtain ⟨z,e⟩ := Image.double H.model u (NatPlus.wObj H)
  obtain ⟨l,f⟩ := PairLex.unionSet H.model z
  have c := ((ctx names (objects H)).extend (nums H)).extend (nums H)
  let T := (Old V × Num V) × Num V
  let Q := fun z : T × Old V => Output (R := R) b j z.1.1.1 z.1.1.2 z.1.2 z.2
  have t : Term H {old} (old (V := V)) := .inl rfl
  have q : Def H (up (up (up {old} nat) nat) old) Q := output_def names b j
    (g := fun z : T × Old V => z.1.1.1) (w := fun z => z.1.1.2) (i := fun z => z.1.2)
    (y := Prod.snd) (((t.fst _).fst _).fst _) (Eval.number H (((Term.snd H _ _).fst _).fst _))
    (Eval.number H ((Term.snd H _ _).fst _)) (Term.snd H _ _)
  obtain ⟨s,h⟩ := c.collect l Q q.forget
  refine ⟨s,fun x i bd => ?_⟩
  let v := rise R (address R H x) i
  obtain ⟨g,dom,line⟩ := line_exists R names x v
  have mg : Mem (part V) g u := by
    refine small _ _ dom ?_
    intro y w entry
    obtain ⟨k,rfl,hk⟩ := NameCode.pos_mem H _ (dom.domain entry)
    have lt := (num_order names _ _ R.less).mp hk
    rw [← (line k lt w).mp entry]
    exact (HeadClock.lt_iff H _ _).mp ((lt_next_iff H _ _).mpr (bd _ lt))
  have natL (k) : Mem (part V) (OldInduction.old H k) l := (f _).mpr
    ⟨_,(e _).mpr (.inr rfl),NatPlus.mem H k⟩
  have box : Box (up (up {old} nat) nat) l ((g,v),baseAt R H x) := by
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨f',e'⟩,rfl⟩⟩,rfl⟩)
    · exact natL _
    · exact natL _
    obtain rfl : f' = old := e'
    exact (f _).mpr ⟨_,(e _).mpr (.inl rfl),mg⟩
  have o : Output (R := R) b j g v (baseAt R H x) (b.code (F.strip j (P.height x i))) :=
    ⟨x,i,rfl,rfl,line,rfl⟩
  obtain ⟨y,hy,oy⟩ := h _ box ⟨_,o⟩
  exact unique b top oy o ▸ hy
end
end R5WSmallLetters
