import R5WReselectOrder
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace R5WReselect.Order
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WRegister R5WLogic R5WChoose
open R5WInternal R5WPool R5WBranches R5WCode R5WHistory R5KProgram R5WRebase R5WGoodPart
open R5WLetterRows (Root Store input mother height Frame)
open R5WReselect.Rows (Data Located dataAt finger)
open R5WLetterOrder (extra query)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n} {T : BitTest (good n)}

variable {U : Type} {V : Nat → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  {X : Request M R D (R5WLetterOrder.query D Q) A₀} {u : Fin (n+1)} {B : Data X u}
  {c d : X.C} (A : Row X u B c) (E : Row X u B d) {f g b j : Num V}
  (fall : ∀ i j, i < j → Earlier R (X.d j) (X.d i))
local notation "H₀" => M.toHeadData
local notation "ma" => X.mat
local notation "ph" => R5WKeys.barePhysical R X.names
local notation "run₀" => And.left (Classical.choose_spec (execute M X.pre))

namespace Row
abbrev data (f : Num V) := R.pair A.q f

theorem source_eq (f : Num V) : R5WLetterOrder.Divide.src R (A.data f) = A.z := by
  simp only [R5WLetterOrder.Divide.src,data,q,dataAt,R5WLetterRows.parent,input,R.left_pair]

theorem slot_eq (f : Num V) : R5WLetterOrder.Divide.slot R (A.data f) = A.t := by
  simp only [R5WLetterOrder.Divide.slot,data,q,dataAt,input,R.left_pair,R.right_pair]

theorem cols_eq (f : Num V) : R5WLetterOrder.Divide.cols R (A.data f) = height R A.z A.t := by
  change height R (R5WLetterOrder.Divide.src R (A.data f)) (R5WLetterOrder.Divide.slot R (A.data f)) = _
  rw [A.source_eq,A.slot_eq]

theorem off_eq (f : Num V) : R5WLetterOrder.Divide.off R (A.data f) = num H₀ (n-u.val) := by
  simp only [R5WLetterOrder.Divide.off,data,q,dataAt,input,R5WLetterRows.start,R.left_pair,R.right_pair]

theorem beginAt (f : Num V) : R5WLetterOrder.Divide.Begin R (A.data f) := by
  rw [R5WLetterOrder.Divide.Begin,A.off_eq,A.cols_eq,A.source_eq,data,R.left_pair]
  exact ⟨A.cut.1,A.cut.2.1,A.cut.2.2.1,fun _ _ => A.read.2.1.loc R (Rows.source X A.o).2.2.1 _ _⟩

theorem width (f : Num V) : R5WLetterOrder.Divide.size R (A.data f) = B.len c := by
  rw [R5WLetterOrder.Divide.size,data,R.left_pair,A.size]

theorem addr (f j : Num V) : R5WLetterOrder.Divide.addressAt R (A.data f) j = A.arg f j := by
  rw [R5WLetterOrder.Divide.addressAt,R5WLetterOrder.Divide.root,A.source_eq,R5WLetterOrder.Divide.numAt,data,R.left_pair,R.right_pair];rfl

include fall

theorem available (f : Num V) : ∃ l, ∀ t, l ≤ t → A.data f < R.S t ∧ R5WLetterOrder.Divide.Valid R n t (A.data f) := by
  have pick := Rows.picked X A.o
  obtain ⟨_,load⟩ := (Rows.source X A.o).1
  obtain ⟨val,i,t,_,ls,att,_⟩ := R5WCrossStep.layer_of ma ph run₀ X.src X.pool pick load
  have r := val.2.1
  have ne := nonzero X.src fall i
  have s : ∃ t, Listed R (X.d i) (R5WBranches.base R A.z) t ∧ Attached R t (R5WBranches.base R A.z) (R5WBranches.word R A.z) t := ⟨t,ls,att⟩
  refine ⟨max (A.data f) (X.t i),fun t h => ⟨(R5WBlocks.lt_next R).mpr (max_le_iff.mp h).1,?_⟩⟩
  rw [R5WLetterOrder.Divide.Valid,A.source_eq,A.slot_eq]
  refine ⟨⟨r,X.t i,(R5WBlocks.lt_next R).mpr (max_le_iff.mp h).2,?_⟩,(Rows.physical X u A.o A.read.1).1⟩
  rw [show R5WMixedRows.terminal R n (X.t i) = X.d i from (X.history.finish i).2];exact ⟨ne,s⟩

abbrev painted (f b : Num V) := R5WLetterOrder.Divide.shade R (A.data f) b

theorem test (f g b : Num V) :
    Prints R f b (phys R A.z) (R5WKeys.rise R A.z A.t) (R5WKeys.expr R (A.painted f b)) ∧
    R5WLetterOrder.Divide.Split R D (A.data f) (E.data g) b := by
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
    R5WLetterOrder.Divide.LT R D (A.painted f b) (E.painted g b) := by
  have t := (Rows.physical X u A.o A.read.1).2.2
  have v := (Rows.physical X u E.o E.read.1).2.2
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
    R5WLetterOrder.Divide.Less R D (A.data f) (E.data g) b j ↔ key X (B.kid c j) < key X (B.kid d j) := by
  obtain ⟨_,film,_⟩ := R5WTapes.checked X.names X.history X.old fall X.src.marked
  have colors := (R5WRebase.checked R X.names (R5WTapes.terminal X.history) X.old fall X.src.marked).2.2.2.1
  obtain ⟨_,p,q⟩ := R5WTerminal.common_scale table l r
  rw [R5WLetterOrder.Divide.less_iff R D b (hj.trans_eq (A.width f).symm) (hk.trans_eq (E.width g).symm),A.addr,E.addr]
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
  obtain ⟨_,hit⟩ := R5WCrossOpen.zero_slot ma ph run₀ (Rows.picked X A.o)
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
end R5WReselect.Order
