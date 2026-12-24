import R5WBranchesChildren
import R5WBranchesNames
import R5WPoolBest

/-! Same decoder and same book for selection, payment and zero issue. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WBranches
open R5WInternal R5WCode R5WBlocks OneY.PairPTO.ACA Second R5WDescent R5WSeed Function
open OmegaY.PTO.Gap Thin Reduct Classical R5KProgram R4Forest HeadClock R5WHistory R5WRead
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {m k : Nat} {D : Decoder m} {T : BitTest (good m)}

abbrev checks (D : Decoder m) := R5WPool.checks D ((branchAudit D).and (fullAudit m))

theorem joint (c : Certified D T) (l : D.Linear) :
    ∃ E : Decoder m, Certified E T ∧ E.Linear ∧ Verified E (checks E) ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := R5WPool.tight c l ((branchAudit D).and (fullAudit m))
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro M _ _ Y B i ne e
  obtain ⟨z,h⟩ := w B i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d⟩ := h j g
  have eq : EntryLT B E = EntryLT B D := by funext x y; rw [EntryLT,EntryLT,b]
  refine ⟨r,s,q,?_,d⟩
  simpa only [branchAudit,Check,R5WPool.CleanLT,EarlierCol,eq] using p

theorem layer_iff (m k : Nat) : (∃ D : Decoder m, D.SafeWords k) ↔
    ∃ (D : Decoder m) (T : BitTest (good m)), Certified D T ∧ D.Linear ∧ Verified D (checks D) ∧ NoOld D k := by
  rw [R5WInternal.layer_iff]
  constructor
  · rintro ⟨D,T,c,l,n⟩
    obtain ⟨E,u,v,w,_,_,_,t⟩ := joint c l
    exact ⟨E,T,u,v,w,(safe_iff u v).mp (t k ((safe_iff c l).mpr n))⟩
  rintro ⟨D,T,c,l,_,n⟩
  exact ⟨D,T,c,l,n⟩

variable {U : Type} {V : Nat → U → U → Prop} {ex : Bool} {M : Thin.Model ex k V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {d : Num V → Num V} {A : Raw (Tests V)}

theorem first (names : BareRun.Named M.toHeadData) (c : Certified D T)
    (v : Verified D (checks D))
    (old : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d))
    (ok : ∀ i, Marked R D (d i)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A) (mix : NatPlus.Mixed M.toHeadData A) :
    let H := M.toHeadData
    ∃ t, Book R H D (checks D) d t ∧ Source R D d ∧ ∃ (L : Type) (_ : LinearOrder L)
        (key : Old V → L) (p : Ranking H), R5WPool.Compares H R D d key ∧ R5WPool.Priced H R p ∧
      Nonempty (Input H D d (pool R d H key p) p) ∧
      ∃ u, (∀ n, member H R d (u n)) ∧
        (let C := pool R d H key p
         letI := numOrder H
         letI := numBot (H := H) h
         ∃ tails : Tails (Num V) (Old V), tails.admissible = Admissible H ∧
           tails.shift = (PA.numbers A).plus ∧ Best C tails p.rank () u) ∧
        ∀ {K S : Type} [LinearOrder K] (F : Fibre H K S), Posts R u F →
          Comparison R D H d (pool R d H key p) F →
          ∃ v, Admissible H v ∧ (∀ i, F.member (v i) ∧ F.name (v i) = ↑(zero H)) ∧
            (letI := numOrder H; StrictAnti (F.key ∘ v)) := by
  obtain ⟨t,b,L,o,key,p,f,g,I,T',u,adm,shift,best,bad⟩ := R5WPool.first R names c v old ok fall h mix
  have src : Source R D d := ⟨ok,fun i => (b.finalCheck i).1.2,
    fun i => (b.finalCheck i).2.2.2.2.2,fun i => (b.finalCheck i).2.2.2.1⟩
  have w : ∀ n, member M.toHeadData R d (u n) := by
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    exact fun n => (best.valid.2.1 n).1
  refine ⟨t,b,src,L,o,key,p,f,g,I,u,w,⟨T',adm,shift,best⟩,?_⟩
  intro K S _ F post cmp
  obtain ⟨B,_⟩ := children R names src f g w post cmp
  exact bad F B
end
end R5WBranches
