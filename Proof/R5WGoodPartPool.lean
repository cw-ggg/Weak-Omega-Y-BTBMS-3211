import R5WGoodPartOrder
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WGoodPart
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open BoundedDef HullTriangle R5WInternal R5WFreeze R5WChanges R5WChart Classical
open HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {n : Nat} {M : Thin.Model true (n+1) V}

/-- At a positive name the request index and final numerical address
already determine the entire record, including its inherited log. -/
def Packed (a : O H) (i y : Num V) (x : Old V) :=
  ∃ q, Issued H a q ∧ Graph.OnDomain (part V) q (NatPlus.wObj H) ∧
    ∃ r, At H q i r ∧ ∃ z g, Load R H r z g ∧ pack H a r y (put H g (phys R z) a) = x

theorem packed_unique {a : O H} {i y : Num V} {x v : Old V}
    (p : Packed R a i y x) (w : Packed R a i y v) : x = v := by
  obtain ⟨q,e,m,r,u,z,g,l,rfl⟩ := p
  obtain ⟨q',e',_,r',u',z',g',l',rfl⟩ := w
  obtain rfl := issued_unique e e'
  obtain rfl := m.single u u'
  obtain ⟨rfl,rfl⟩ := Load.unique R l l'
  rfl

theorem packed_def (names : BareRun.Named H) {a : X → O H} {i y : X → Num V} {x : X → Old V}
    (l : Term Γ (mark ∘ a)) (u : Term Γ (nat ∘ i)) (v : Term Γ (nat ∘ y))
    (p : Term Γ (old ∘ x)) : Def V Γ (fun t => Packed R (a t) (i t) (y t) (x t)) := by
  refine exOld H ?_
  intro Y Δ π m q b
  refine (issued_def (a := a ∘ π) (g := q) (m.term l) b).and
    ((HullCatalog.on_def H (x := q) (y := fun _ => NatPlus.wObj H) b (Term.const _)).and (exOld H ?_))
  intro Z Θ ρ w r c
  refine (at_def H (g := q ∘ ρ) (j := i ∘ π ∘ ρ) (r := r) (w.term b) ((m.trans w).term u) c).and (exN H ?_)
  intro W Λ σ k z f
  refine exOld H ?_
  intro J Ξ τ d g e
  have t := k.trans d
  have h := (m.trans w).trans t
  exact (load_def R names (x := r ∘ σ ∘ τ) (z := z ∘ τ) (g := g) (t.term c) (d.term f) e).and
    (push_def R names (a := a ∘ π ∘ ρ ∘ σ ∘ τ) (r := r ∘ σ ∘ τ) (y := y ∘ π ∘ ρ ∘ σ ∘ τ)
      (g := g) (z := z ∘ τ) (x := x ∘ π ∘ ρ ∘ σ ∘ τ) (h.term l) (t.term c) (h.term v) e (d.term f) (h.term p))

theorem pool_bound (names : BareRun.Named M.toHeadData) {u : Num V → Old V}
    (ad : Admissible M.toHeadData u) (a : O M.toHeadData) :
    ∃ b : Old V, (∀ i, Mem (part V) (OldInduction.old M.toHeadData i) b) ∧
      ∀ t, t ≤ a → ∀ x r, (origin R names ad).source t r → Child R M.toHeadData t r x → Mem (part V) x b := by
  let H := M.toHeadData
  have ctx' := ((ctx names (ords H)).extend (nums H)).extend (nums H)
  let T := (O H × Num V) × Num V
  let Q := fun z : T × Old V => Packed R z.1.1.1 z.1.1.2 z.1.2 z.2
  have t : Term {mark} (mark (H := H)) := .inl rfl
  have q : Def V (up (up (up {mark} nat) nat) old) Q :=
    packed_def R names (a := fun z : T × Old V => z.1.1.1) (i := fun z => z.1.1.2)
      (y := fun z => z.1.2) (x := Prod.snd) (((t.fst _).fst _).fst _) (((Term.snd _ _).fst _).fst _)
        ((Term.snd _ _).fst _) (Term.snd _ _)
  obtain ⟨d,f⟩ := Image.double H.model (obj H (next H a)) (NatPlus.wObj H)
  obtain ⟨s,h⟩ := PairLex.unionSet H.model d
  obtain ⟨c,g⟩ := ctx'.collect s Q q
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
end
end R5WGoodPart
