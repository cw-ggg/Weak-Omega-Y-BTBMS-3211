import R5HighBackNamed

/-! 从同一旧图读取旧数值列。严格性跨越模型内任意两个有序下标。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighBack
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct RankTransfer HeadClock.OldDef R5HighUp R5WDescent R5WInternal
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {k n : ℕ} {E : Base} {z : Obj E}

theorem decode (names : BareRun.Named E.H) (path : oldGraph E k n z)
    (ok : ∀ x, terminal k n (Eliminate.relation E.H) x →
      (decoderFor k).vertex (Eliminate.relation E.H) x) :
    letI := numOrder E.H
    let W := Tests E.V
    ∃ f : Num E.V → Num E.V, Admissible E.H (OldInduction.old E.H ∘ f) ∧
      (∀ r : Num E.V → Obj E, Admissible E.H r → Admissible E.H (r ∘ f)) ∧
      (∀ i y, Descent.At W (Reduct.read E.V z.val) i y ↔ f i = y) ∧
      (∀ i, terminal k n W (f i)) ∧ (∀ i, (decoderFor k).vertex W (f i)) ∧
      ∀ i j, i < j → falls k n W (f j) (f i) := by
  letI := numOrder E.H
  have eq : Eliminate.relation E.H = Tests E.V :=
    funext fun t => funext fun x => funext fun y => propext (names.ok t x y)
  let D := decoderFor k
  have lin : D.Linear := (R5WReselectReview.extended (R5WEqualityAudit.checks k)).2.1
  have line := lin E.H
  have desc : Descent.Path (Eliminate.relation E.H) (falls k n (Eliminate.relation E.H))
      (Reduct.read E.V z.val) := path.2
  rw [eq] at desc ok line
  have lower : Descent.Path (Tests E.V) (D.lower (Tests E.V)) (Reduct.read E.V z.val) := by
    intro i
    obtain ⟨x,a,u,j,y,s,b,e,d,l⟩ := desc i
    exact ⟨x,a,u,j,y,s,b,ok y e,ok x d,l⟩
  have real : OldReals E.H (Reduct.read E.V z.val) := ⟨z,path.1,fun _ => Iff.rfl⟩
  obtain ⟨f,_,read,_,strict⟩ := path_raw names D.tests.dom D.tests.rel real.outer (D.raw lower) line
  obtain ⟨_,a⟩ := R5WLogic.decode names z read
  have t (i) : terminal k n (Tests E.V) (f i) := by
    obtain ⟨x,b,_,_,_,_,_,_,h,_⟩ := desc i
    rwa [(read i x).mp b]
  exact ⟨f,R5WLogic.precomp E.H a (R5WLogic.numeral_graph E.H),
    fun _ h => R5WLogic.precomp E.H a h,read,t,fun i => ok _ (t i),
    fun i j l => ⟨t j,t i,strict i j l⟩⟩

/-- 在任意匹配的内部算术坐标中，得到实际物理检查、严格比较及全部历史簿。 -/
theorem book (names : BareRun.Named E.H) (path : oldGraph E k n z)
    (ok : ∀ x, terminal k n (Eliminate.relation E.H) x →
      (decoderFor k).vertex (Eliminate.relation E.H) x)
    [LinearOrder (Num E.V)] [Zero (Num E.V)] (R : RawModel (Tests E.V)) :
    ∃ f : Num E.V → Num E.V, Admissible E.H (OldInduction.old E.H ∘ f) ∧
      (∀ i y, Descent.At (Tests E.V) (Reduct.read E.V z.val) i y ↔ f i = y) ∧
      (∀ i, terminal k n (Tests E.V) (f i)) ∧ (∀ i, Marked R (decoderFor k) (f i)) ∧
      (∀ i j, i < j → Earlier R (f j) (f i)) ∧
      ∃ h, R5WHistory.Book R E.H (decoderFor k)
        (R5WJoin.checks (decoderFor k) (R5WCrossJoin.query (decoderFor k) (R5WEqualityAudit.checks k))) f h := by
  obtain ⟨f,ad,_,read,t,v,lt⟩ := decode names path ok
  obtain ⟨cert,_,ver,_⟩ := R5WReselectReview.extended (R5WEqualityAudit.checks k)
  have m (i) := (marked cert R _).mp (v i)
  refine ⟨f,ad,read,t,m,?_,R5WHistory.histories R names cert ver ad m⟩
  intro i j l
  have e : Tests E.V lessIndex i j := by rw [R.less]; exact l
  exact (cert.edge R (v j) (v i)).mp ⟨v j,v i,(lt i j ((num_lt names i j).mp e)).2.2⟩

#print axioms decode
#print axioms book
end R5HighBack
