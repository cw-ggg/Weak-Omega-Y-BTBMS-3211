import R5WFreezeSelect
import R5WMixedRows
import R5WChangesBoundary
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5WFreeze
open R5WInternal R5WCode R5WBlocks R5WBranches R5WPool R5WMixed OneY.PairPTO.ACA Second
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent R5WHistory Function R5KProgram R5WSeed R4Forest R5WRead
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {m n : Nat} {D : Decoder m} {T : BitTest (good m)} {Q : Extra m}
  {U : Type} {V : Nat → U → U → Prop} {ex : Bool} {M : Thin.Model ex n V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {d : Num V → Num V} {A : Raw (Tests V)}

abbrev checks (D : Decoder m) (Q : Extra m := R5WSiblings.unitCheck m) :=
  R5WMixedRows.checks D (R5WChanges.extra D Q)

theorem joint (c : Certified D T) (l : D.Linear) (Q : Extra m := R5WSiblings.unitCheck m) :
    ∃ E : Decoder m, Certified E T ∧ E.Linear ∧ Verified E (checks E Q) ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := R5WMixedRows.joint c l (R5WChanges.extra D Q)
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro M _ _ Y B i ne e
  obtain ⟨z,h⟩ := w B i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,n,α,β,γ,δ⟩ := h j g
  refine ⟨r,s,q,p,d,f,n,α,β,?_,δ⟩
  have eq : EntryLT B E = EntryLT B D := by funext x y;rw [EntryLT,EntryLT,b]
  simpa only [R5WChanges.comparison,R5WChanges.Check,R5WChanges.Paid,R5WInternal.Core,WordLT,eq,b] using γ

theorem layer_iff (m k : Nat) (Q : Extra m := R5WSiblings.unitCheck m) : (∃ D : Decoder m, D.SafeWords k) ↔
    ∃ (D : Decoder m) (T : BitTest (good m)), Certified D T ∧ D.Linear ∧ Verified D (checks D Q) ∧ NoOld D k := by
  rw [R5WInternal.layer_iff]
  constructor
  · rintro ⟨D,T,c,l,n⟩
    obtain ⟨E,u,v,w,_,_,_,t⟩ := joint c l Q
    exact ⟨E,T,u,v,w,(safe_iff u v).mp (t k ((safe_iff c l).mpr n))⟩
  rintro ⟨D,T,c,l,_,n⟩
  exact ⟨D,T,c,l,n⟩

abbrev full (D : Decoder m) (Q : Extra m := R5WSiblings.unitCheck m) :=
  checks D ((R5WChanges.edge m).and Q)

def Seed (H : HeadData V) (D : Decoder m) (u : Num V → Old V) :=
  ∃ v, Admissible H v ∧ (∀ i, Ticket R H u (v i)) ∧
    ∀ i j, smallLt H i j → ∃ x y, v j = numeral H x ∧ v i = numeral H y ∧ Before R D (loc R x) (loc R y)

theorem input (names : BareRun.Named M.toHeadData) (c : Certified D T)
    (w : Verified D (checks D Q)) (ad : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d))
    (ok : ∀ i, Marked R D (d i)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A) (mix : NatPlus.Mixed M.toHeadData A) :
    let H := M.toHeadData
    ∃ t, Book R H D (checks D Q) d t ∧ Source R D d ∧ RowLaws R D d ∧
      (∀ i, (R5WChanges.extra D Q).check R (d i)) ∧
      ∃ (L : Type) (_ : LinearOrder L) (key : Old V → L) (p : Ranking H),
        Compares H R D d key ∧ Priced H R p ∧ Nonempty (Input H D d (pool R d H key p) p) ∧
        ∃ (K : Type) (_ : LinearOrder K) (k : Old V → K), Front R H D d k ∧
          ∃ u, Seed R H D u ∧ Admissible H u ∧ (∀ i, member H R d (u i)) ∧
            Nonempty (R5WRead.Rule V (fun x y => Ticket R H u y ∧ k y < k x)) ∧
            (let C := pool R d H key p
             letI := numOrder H
             letI := numBot (H := H) h
             ∃ tails : Tails (Num V) (Old V), tails.admissible = Admissible H ∧
               tails.shift = (PA.numbers A).plus ∧ Best C tails p.rank () u) := by
  obtain ⟨t,b,s,law,q,L,o,key,p,f,g,I,K,r,k,a,u,_,_,_,F,adm,sh,v,y,byv⟩ :=
    R5WMixedRows.first R names c w ad ok fall h mix
  have au : Admissible M.toHeadData u := by
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    rw [← adm];exact v.valid.1
  have mem : ∀ i, member M.toHeadData R d (u i) := by
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    exact fun i => (v.valid.2.1 i).1
  have seed : Seed R M.toHeadData D u := by
    have ticketY : ∀ i, Ticket R M.toHeadData u (y i) := by
      letI := numOrder M.toHeadData
      letI := numBot (H := M.toHeadData) h
      exact fun i => ((byv.valid.2.1 i).1).resolve_right id
    have read : Admissible M.toHeadData y := by
      letI := numOrder M.toHeadData
      letI := numBot (H := M.toHeadData) h
      rw [← adm];exact byv.valid.1
    refine ⟨y,read,ticketY,?_⟩
    intro i j l
    obtain ⟨x,eqx,lx⟩ := R5WMixed.ticket R s mem (ticketY j)
    obtain ⟨z,eqz,lz⟩ := R5WMixed.ticket R s mem (ticketY i)
    refine ⟨x,z,eqx,eqz,(a x z lx lz).mp ?_⟩
    rw [← eqx,← eqz]
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    exact byv.valid.2.2 l
  have e := front_spec R a
  exact ⟨t,b,s,law,q,L,o,key,p,f,g,I,_,_,_,e,u,seed,au,mem,front_rule R names ad au s mem e,F,adm,sh,v⟩
end
end R5WFreeze
