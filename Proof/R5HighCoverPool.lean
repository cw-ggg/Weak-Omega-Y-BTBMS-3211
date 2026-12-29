import R5HighCoverBlocks

/-! 首池跨层记录的名界。正名索引仅需签发、母列位置与地址三个参数。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5HighCover
open R5WFreeze R5WGoodPart R5WArrivals
open R5WCrossStep (origin Child)
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R5WDescent R5WChoose R5WRegister
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (B : R5HighFuse.Base H) (R : RawModel (Tests V))

include B in
theorem pool_bound (names : BareRun.Named H) {u : Num V → Old V}
    (ad : Admissible H u) (a : O H) :
    ∃ b : Old V, (∀ i, Mem (part V) (OldInduction.old H i) b) ∧
      ∀ t, t ≤ a → ∀ x r, (R5WCrossStep.origin R names ad).source t r → R5WCrossStep.Child R H t r x → Mem (part V) x b := by
  have ctx' := extend B (extend B (gather B (ords H)) (nums H)) (nums H)
  let T := (O H × Num V) × Num V
  let Q := fun z : T × Old V => Packed R z.1.1.1 z.1.1.2 z.1.2 z.2
  have t : Term {mark} (mark (H := H)) := .inl rfl
  have q : Def V (up (up (up {mark} nat) nat) old) Q :=
    packed_def R names (a := fun z : T × Old V => z.1.1.1) (i := fun z => z.1.1.2)
      (y := fun z => z.1.2) (x := Prod.snd) (((t.fst _).fst _).fst _) (((Term.snd _ _).fst _).fst _)
        ((Term.snd _ _).fst _) (Term.snd _ _)
  obtain ⟨d,f⟩ := Image.double H.model (obj H (next H a)) (NatPlus.wObj H)
  obtain ⟨s,h⟩ := PairLex.unionSet H.model d
  obtain ⟨c,g⟩ := ctx' s Q q
  obtain ⟨v,w⟩ := Image.double H.model (NatPlus.wObj H) c
  obtain ⟨b,k⟩ := PairLex.unionSet H.model v
  have natB (i) : Mem (part V) (OldInduction.old H i) b := (k _).mpr ⟨_,(w _).mpr (.inl rfl),NatPlus.mem H i⟩
  have natS (i) : Mem (part V) (OldInduction.old H i) s := (h _).mpr ⟨_,(f _).mpr (.inr rfl),NatPlus.mem H i⟩
  refine ⟨b,natB,?_⟩
  rintro t' l x r src ⟨z,y,_,⟨_,_,rfl⟩|⟨pos,j,m,rfl⟩⟩
  · exact natB _
  obtain ⟨_,p,issue,dom,i,atR⟩ := src.resolve_left fun e => pos.ne' e.1
  have box : Box (up (up {mark (H := H)} nat) nat) s ((t',i),y) := by
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨f',e⟩,rfl⟩⟩,rfl⟩)
    · exact natS y
    · exact natS i
    obtain rfl : f' = mark := e
    exact (h (obj H t')).mpr ⟨_,(f _).mpr (.inl rfl),(lt_iff H _ _).mp ((lt_next_iff H _ _).mpr l)⟩
  have hit : Q (((t',i),y),pack H t' r y (put H j (phys R z) t')) := ⟨_,issue,dom,_,atR,_,_,m,rfl⟩
  obtain ⟨x,mx,px⟩ := g _ box ⟨_,hit⟩
  have eq : x = pack H t' r y (put H j (phys R z) t') := packed_unique R px hit
  exact (k _).mpr ⟨_,(w _).mpr (.inr rfl),eq ▸ mx⟩

variable {m : ℕ} {D : R5WCode.Decoder m} {d : Num V → Num V} {A : Raw (Tests V)}
  {K : Type} [LinearOrder K] (X : R5HighRoot.Request R H D d A) (k : Keys V K)

include B in
theorem raw_bound (a : Label H) :
    ∃ b : Old V, ∀ x, (R5WBlocks.pool R d H X.key X.r).member x ∨
      (X.raw k).member x ∧ (X.raw k).name x ≤ a → Mem (part V) x b := by
  obtain ⟨b,nums,bd⟩ := pool_bound B R X.names X.ad (R5WChoose.tag a)
  refine ⟨b,fun x v => ?_⟩
  rcases v with ⟨_,z,_,_,rfl⟩|⟨⟨t,r,s,c⟩,l⟩
  · exact nums z
  rw [X.signed k c] at l
  exact bd t ((lt_next H t).le.trans ((strict_tag H).monotone l)) x r s c
end
end R5HighCover
