import R5WMixedOld
import R5WMixedResidual

/-! The first actual zero request. Row laws are an explicit argument only
at the point where an infinite descending sequence is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5WMixed
open R5WCode R5WInternal R5WBlocks R5WPool R5WBranches OneY.PairPTO.ACA Classical
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WSeed R5WDescent R4Forest R5WRead Second Function
open R5WHistory (Extra Verified Book fullAudit)
open R5KProgram
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {m n : Nat} {D : Decoder m} {T : BitTest (good m)}

abbrev checks (D : Decoder m) (Q : Extra m) := R5WPool.checks D
  ((branchAudit D).and ((fullAudit m).and ((audit D).and Q)))

theorem joint (c : Certified D T) (l : D.Linear) (Q : Extra m) :
    ∃ E : Decoder m, Certified E T ∧ E.Linear ∧ Verified E (checks E Q) ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := R5WPool.tight c l
    ((branchAudit D).and ((fullAudit m).and ((audit D).and Q)))
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro M _ _ Y B i ne e
  obtain ⟨z,h⟩ := w B i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,k⟩ := h j g
  have eq : EntryLT B E = EntryLT B D := by funext x y; rw [EntryLT,EntryLT,b]
  refine ⟨r,s,q,?_,d,(audit_congr B D b _).mpr f,k⟩
  simpa only [branchAudit,Check,R5WPool.CleanLT,EarlierCol,eq] using p

variable {U K L : Type} {V : Nat → U → U → Prop} {ex : Bool} {M : Thin.Model ex n V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {d : Num V → Num V} {u : Num V → Old V} {A : Raw (Tests V)}
  [LinearOrder L] {key : Old V → L} {p : Ranking M.toHeadData}

/-- The audit, source and accepted words are taken from the same book. -/
theorem source {H : HeadData V} {Q : Extra m} {t : Num V → Num V}
    (ok : ∀ i, Marked R D (d i)) (b : Book R H D (checks D Q) d t) :
    Source R D d ∧ (∀ i, Sound R D (d i)) ∧ (∀ i, Q.check R (d i)) :=
  ⟨⟨ok,fun i => (b.finalCheck i).1.2,fun i => (b.finalCheck i).2.2.2.2.1.2,
    fun i => (b.finalCheck i).2.2.2.1⟩,fun i => (b.finalCheck i).2.2.2.2.2.1,
    fun i => (b.finalCheck i).2.2.2.2.2.2⟩

theorem issued {H : HeadData V} (names : BareRun.Named H) (s : Source R D d)
    (a : Compares H R D d key) {p : Ranking H} (b : Priced H R p)
    (ok : ∀ i, Sound R D (d i)) (w : ∀ i, member H R d (u i)) (ad : Admissible H u) :
    ∃ (K : Type) (_ : LinearOrder K) (k : Old V → K), Orders R H D d k ∧
      Posts R u (fibre R H u k p) ∧ Nonempty (ClosedGraph V (table R H u k p)) ∧
      (RowLaws R D d → Nonempty (Comparison R D H d (pool R d H key p) (fibre R H u k p))) := by
  obtain ⟨K,o,k,e⟩ := keys R H ok
  exact ⟨K,o,k,e,issue_posts R _ _ _,(old_table R names s w ad e b).1,
    fun h => ⟨comparison R s a e u p h⟩⟩

/-- Both minima are taken using the same old tail operation and physical
size priority. The zero fibre is precisely the set of same-layer tickets. -/
theorem best (names : BareRun.Named M.toHeadData) (s : Source R D d)
    (a : Compares M.toHeadData R D d key) (b : Priced M.toHeadData R p)
    (ok : ∀ i, Sound R D (d i)) (law : RowLaws R D d)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (selected : Selected M.toHeadData A h (pool R d M.toHeadData key p) p) :
    let H := M.toHeadData
    ∃ (K : Type) (_ : LinearOrder K) (k : Old V → K), Orders R H D d k ∧
      ∃ u, Posts R u (fibre R H u k p) ∧
        Nonempty (Comparison R D H d (pool R d H key p) (fibre R H u k p)) ∧
        Nonempty (ClosedGraph V (table R H u k p)) ∧
        (let C := pool R d H key p
         let F := fibre R H u k p
         letI := numOrder H
         letI := numBot (H := H) h
         ∃ tails : Tails (Num V) (Old V), tails.admissible = Admissible H ∧
           tails.shift = (PA.numbers A).plus ∧ Best C tails p.rank () u ∧
           ∃ v, Best F tails p.rank ↑(zero H) v) := by
  let H := M.toHeadData
  obtain ⟨K,o,k,e⟩ := keys R H ok
  obtain ⟨T',u,adm,shift,bestU,bad⟩ := selected
  let F := fibre R H u k p
  let C := table R H u k p
  have posts : Posts R u F := issue_posts R _ _ _
  have cmp := comparison R s a e u p law
  have w : ∀ i, member H R d (u i) := by
    letI := numOrder H
    letI := numBot (H := H) h
    exact fun i => (bestU.valid.2.1 i).1
  have au : Admissible H u := by
    letI := numOrder H
    letI := numBot (H := H) h
    rw [← adm]; exact bestU.valid.1
  obtain ⟨⟨g⟩,r,prior⟩ := old_table R names s w au e b
  obtain ⟨B,_⟩ := children R names s a b w posts cmp
  obtain ⟨v,av,mv,lv⟩ := bad F B
  refine ⟨K,o,k,e,u,posts,⟨cmp⟩,⟨g⟩,T',adm,shift,bestU,?_⟩
  have pr (x y) (l : C.member x) (z : C.member y) :
      Graph.Entry (part V) r x y ↔ p.rank x ≤ p.rank y :=
    (prior x y).trans ((and_iff_right ((member_iff R (k := k) p x).mp l)).trans
      (and_iff_right ((member_iff R (k := k) p y).mp z)))
  letI := numOrder H
  letI := numBot (H := H) h
  have cand : C.candidate T' () v := ⟨by rw [adm];exact av,fun i => ⟨(mv i).1,rfl⟩,lv⟩
  obtain ⟨y,by'⟩ := g.pick names h p r pr T' adm ⟨v,cand⟩
  refine ⟨y,⟨by'.valid.1,fun i => ⟨(by'.valid.2.1 i).1,rfl⟩,by'.valid.2.2⟩,?_⟩
  rintro i x ⟨z,c,rfl⟩ l
  exact by'.min i _ ⟨z,⟨c.1,fun j => ⟨(c.2.1 j).1,rfl⟩,c.2.2⟩,rfl⟩ l
end
end R5WMixed
