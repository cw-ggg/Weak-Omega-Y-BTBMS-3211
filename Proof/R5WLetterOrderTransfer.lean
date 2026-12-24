import R5WLetterOrderDiff
/-! 同一程序的额外检查。任意两个实字母和有限换名表由同一个内数界覆盖。 -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace R5WLetterOrder
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WRegister R5WLogic R5WChoose
open R5WInternal R5WPool R5WBranches R5WCode R5WHistory R5KProgram R5WRebase R5WGoodPart
open R5WLetterRows (Data Located Root Store input dataAt finger mother height)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n} {T : BitTest (good n)}

abbrev query (D : Decoder n) (Q : Extra n) := (extra D).and ((Divide.extra D).and (R5WLetterRows.checks n Q))
abbrev allChecks (D : Decoder n) (Q : Extra n) := R5WJoin.checks D (query D Q)

theorem divide_congr {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
    {E : Decoder n} (e : E.compare = D.compare) (x : N) :
    (Divide.extra E).check R x ↔ (Divide.extra D).check R x := by
  have f : EntryLT R E = EntryLT R D := by funext a b;rw [EntryLT,EntryLT,e]
  simp only [Divide.extra,Divide.Check,Divide.Split,Divide.Less,Divide.LT,priced,R5WRebase.Mixed,
    PaidLT,CleanLT,R5WBlocks.EarlierCol,f,e]

theorem program (c : Certified D T) (l : D.Linear) (Q : Extra n := R5WSiblings.unitCheck n) :
    ∃ E : Decoder n, Certified E T ∧ E.Linear ∧ Verified E (allChecks E Q) ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := joint c l ((Divide.extra D).and (R5WLetterRows.checks n Q))
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro M _ _ Y R i ne e
  obtain ⟨z,h⟩ := w R i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,m,α,β,γ,δ,ε,ζ,η,θ,ι,κ,τ,x,y,h₁,h₂,h₃,h₄,h₅⟩ := h j g
  exact ⟨r,s,q,p,d,f,m,α,β,γ,δ,ε,ζ,η,θ,ι,κ,τ,x,y,h₁,h₂,h₃,(divide_congr R b _).mpr h₄,h₅⟩

variable {U : Type} {V : Nat → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  {X : R5WJoin.Request M R D (query D Q) A₀} {u : Fin (n+1)} {B : Data X u}
  {c d : X.C} (A : Row X u B c) (E : Row X u B d) {f g b j : Num V}
  (fall : ∀ i j, i < j → Earlier R (X.d j) (X.d i))
local notation "H₀" => M.toHeadData
local notation "ma" => R5WKeys.bareMatch R X.names X.ad X.k X.p X.h X.F X.adm
local notation "ph" => R5WKeys.barePhysical R X.names
local notation "run₀" => And.left (Classical.choose_spec (execute M X.pre))

namespace Row
abbrev data (f : Num V) := R.pair A.q f

theorem source_eq (f : Num V) : Divide.src R (A.data f) = A.z := by
  simp only [Divide.src,data,q,dataAt,R5WLetterRows.parent,input,R.left_pair]

theorem slot_eq (f : Num V) : Divide.slot R (A.data f) = A.t := by
  simp only [Divide.slot,data,q,dataAt,input,R.left_pair,R.right_pair]

theorem cols_eq (f : Num V) : Divide.cols R (A.data f) = height R A.z A.t := by
  change height R (Divide.src R (A.data f)) (Divide.slot R (A.data f)) = _
  rw [A.source_eq,A.slot_eq]

theorem off_eq (f : Num V) : Divide.off R (A.data f) = num H₀ (n-u.val) := by
  simp only [Divide.off,data,q,dataAt,input,R5WLetterRows.start,R.left_pair,R.right_pair]

theorem beginAt (f : Num V) : Divide.Begin R (A.data f) := by
  rw [Divide.Begin,A.off_eq,A.cols_eq,A.source_eq,data,R.left_pair]
  exact ⟨A.cut.1,A.cut.2.1,A.cut.2.2.1,fun _ _ => A.read.2.1.loc R (R5WLetterRows.source X A.o).2.2.1 _ _⟩

theorem width (f : Num V) : Divide.size R (A.data f) = B.len c := by
  rw [Divide.size,data,R.left_pair,A.size]

theorem addr (f j : Num V) : Divide.addressAt R (A.data f) j = A.arg f j := by
  rw [Divide.addressAt,Divide.root,A.source_eq,Divide.numAt,data,R.left_pair,R.right_pair];rfl

include fall

theorem available (f : Num V) : ∃ l, ∀ t, l ≤ t → A.data f < R.S t ∧ Divide.Valid R n t (A.data f) := by
  have pick := R5WLetterRows.picked X A.o
  obtain ⟨r,i,ne,s⟩ := covered_live ma ph run₀ X.src X.pool fall (R5WChanges.present run₀ pick)
  refine ⟨max (A.data f) (X.t i),fun t h => ⟨(R5WBlocks.lt_next R).mpr (max_le_iff.mp h).1,?_⟩⟩
  rw [Divide.Valid,A.source_eq,A.slot_eq]
  refine ⟨⟨r,X.t i,(R5WBlocks.lt_next R).mpr (max_le_iff.mp h).2,?_⟩,(R5WLetterRows.physical X u A.o A.read.1).1⟩
  rw [show R5WMixedRows.terminal R n (X.t i) = X.d i from (X.history.finish i).2];exact ⟨ne,s⟩

abbrev painted (f b : Num V) := Divide.shade R (A.data f) b

theorem test (f g b : Num V) :
    Prints R f b (phys R A.z) (R5WKeys.rise R A.z A.t) (R5WKeys.expr R (A.painted f b)) ∧
    Divide.Split R D (A.data f) (E.data g) b := by
  obtain ⟨i,p⟩ := A.available fall f
  obtain ⟨j,q⟩ := E.available fall g
  obtain ⟨t,h⟩ := R5WMixedRows.unbounded R X.names X.old fall (max b (max i j))
  rw [max_le_iff,max_le_iff] at h
  obtain ⟨_,_,_,_,_,_,_,a⟩ := R5WTapes.checked X.names X.history X.old fall X.src.marked
  have w := (a t).2.1 b ((R5WBlocks.lt_next R).mpr h.1) _ (p _ h.2.1).1 (p _ h.2.1).2
    _ (q _ h.2.2).1 (q _ h.2.2).2
  rw [A.source_eq,A.cols_eq,show R.right (A.data f) = _ from R.right_pair _ _] at w
  exact w

theorem lt (l : c < d) {a : O H₀} (table : Common R A.o.val.1 E.o.val.1 a f g b) :
    Divide.LT R D (A.painted f b) (E.painted g b) := by
  have t := (R5WLetterRows.physical X u A.o A.read.1).2.2
  have v := (R5WLetterRows.physical X u E.o E.read.1).2.2
  have h : X.P.height A.o.val.1 A.t < X.P.height E.o.val.1 E.t := by
    apply (X.trim.alpha.mono (n-u.val)).lt_iff_lt t.1 v.1 |>.mp
    rw [t.2,v.2];exact l
  rw [X.top.top] at h
  obtain ⟨s,_,p,q,m⟩ := table.shared
  have left : Printed R H₀ A.o.val.1 s b (R5WKeys.rise R A.z A.t) (R5WKeys.expr R (A.painted f b)) := by
    have z := (A.test E fall f g b).1
    exact ⟨z.1,fun k hk => colour R p (z.2 k hk)⟩
  have right : Printed R H₀ E.o.val.1 s b (R5WKeys.rise R E.z E.t) (R5WKeys.expr R (E.painted g b)) := by
    have z := (E.test A fall g f b).1
    exact ⟨z.1,fun k hk => colour R q (z.2 k hk)⟩
  obtain ⟨_,_,law,_⟩ := R5WTapes.checked X.names X.history X.old fall X.src.marked
  rcases (law (A.painted f b) (E.painted g b) R.zero).2.2.1 with lt|eq|gt
  · exact lt
  · exact (h.ne (equal_weight R m left right (congrArg (R5WKeys.expr R) eq))).elim
  exact (h.asymm (less_weight R (fun _ u => m _ u.symm) right left ((X.b.sound _ _).1.1 gt))).elim

theorem less (hj : j < B.len c) (hk : j < B.len d) {a : O H₀}
    (l : R5WTerminal.Under R H₀ A.o.val.1 a) (r : R5WTerminal.Under R H₀ E.o.val.1 a)
    (table : Common R A.o.val.1 E.o.val.1 a f g b) :
    Divide.Less R D (A.data f) (E.data g) b j ↔ key X (B.kid c j) < key X (B.kid d j) := by
  obtain ⟨_,film,_⟩ := R5WTapes.checked X.names X.history X.old fall X.src.marked
  have colors := (R5WRebase.checked R X.names (R5WTapes.terminal X.history) X.old fall X.src.marked).2.2.2.1
  obtain ⟨_,p,q⟩ := R5WTerminal.common_scale table l r
  rw [Divide.less_iff R D b (hj.trans_eq (A.width f).symm) (hk.trans_eq (E.width g).symm),A.addr,E.addr]
  exact A.mixed E film colors hj hk l r p q

include A E in
theorem split (l : c < d) : ∃ i, i < B.len d ∧
    (∀ j, j < i → j < B.len d ∧ j < B.len c ∧ key X (B.kid d j) = key X (B.kid c j)) ∧
    (i < B.len c → key X (B.kid c i) < key X (B.kid d i)) := by
  obtain ⟨a,h⟩ := A.under
  obtain ⟨a',h'⟩ := E.under
  let v := max a a'
  have p : R5WTerminal.Under R H₀ A.o.val.1 v := fun _ _ q => (h _ _ q).trans_le (le_max_left ..)
  have q : R5WTerminal.Under R H₀ E.o.val.1 v := fun _ _ r => (h' _ _ r).trans_le (le_max_right ..)
  obtain ⟨_,hit⟩ := R5WTerminal.zero_slot ma ph run₀ (R5WLetterRows.picked X A.o)
  have pos := p _ _ hit
  obtain ⟨f,g,b,t⟩ := common R X.names (append_of R X.names X.cert X.src X.old fall)
    (R5WRebase.under R pos p) (R5WRebase.under R pos q)
  have s := (A.test E fall f g b).2 (A.beginAt f) (E.beginAt g) ((A.off_eq _).trans (E.off_eq _).symm)
    (by rw [A.source_eq,data,R.right_pair];exact t.left)
    (by rw [E.source_eq,data,R.right_pair];exact t.right) (A.lt E fall l t)
  rw [A.width,E.width] at s
  obtain ⟨i,hi,pre,diff⟩ := s
  refine ⟨i,hi,?_,fun h => (A.less E fall h hi p q t).mp (diff h)⟩
  intro j hj
  obtain ⟨x,y,z⟩ := pre j hj
  have u := hj.trans hi
  exact ⟨u,x,le_antisymm (not_lt.mp (mt (A.less E fall x u p q t).mpr y))
    (not_lt.mp (mt (E.less A fall u x q p t.symm).mpr z))⟩
end Row
end
end R5WLetterOrder
