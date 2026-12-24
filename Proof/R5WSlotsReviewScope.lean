import R5WSlotsReviewCode

/-! 请求域与真正用于反证的子域。保留指定程序和模型数序。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5WSlotsReview
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WHistory R5KProgram R5WJoin R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
  {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀)

def Fall := ∀ i j, i < j → Earlier R (X.d j) (X.d i)
def Live := Fall X ∧ R5WFreeze.Seed R M.toHeadData D X.u

/-- 同一模型的算术确定唯一的数序。 -/
theorem order_eq (B : RawModel (Tests V)) (names : BareRun.Named M.toHeadData) :
    (inferInstance : LinearOrder (Num V)) = numOrder M.toHeadData := by
  apply LinearOrder.ext_lt
  exact fun i j => (congrFun (congrFun B.less i) j).to_iff.symm.trans (num_lt names i j)

/-- 复制索引而保持闭池、最优母列、预执行、各槽实际字母与原编码。 -/
theorem duplicate (ver : Verified D (checks D Q)) :
    ∃ Y : Request M R D Q A₀, ¬ Fall Y ∧ Y.d = X.d ∘ R.left ∧ Y.u = X.u ∧
      (∀ i, Y.Least i ↔ X.Least i) := by
  let d := X.d ∘ R.left
  obtain ⟨_,read⟩ := run_graph R X.names Raw.PR.id.left
  have ad : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ d) :=
    R5WLogic.precomp M.toHeadData (r := OldInduction.old M.toHeadData ∘ X.d) (f := R.left) read X.old
  have src : R5WBranches.Source R D d := ⟨fun i => X.src.marked (R.left i),
    fun i => X.src.inspect (R.left i),fun i => X.src.simple (R.left i),fun i => X.src.check (R.left i)⟩
  obtain ⟨t,b⟩ := histories R X.names X.cert ver ad src.marked
  have mem : R5WBlocks.member M.toHeadData R d = R5WBlocks.member M.toHeadData R X.d := by
    funext x
    apply propext
    constructor
    · rintro ⟨j,z,e,a,h⟩;exact ⟨R.left j,z,e,a,h⟩
    rintro ⟨j,z,e,a,h⟩
    exact ⟨R.pair j R.zero,z,by rw [show d _ = _ from congrArg X.d (R.left_pair j R.zero)];exact e,a,h⟩
  have pool : R5WBlocks.pool R d M.toHeadData X.key X.r =
      R5WBlocks.pool R X.d M.toHeadData X.key X.r := by unfold R5WBlocks.pool;rw [mem]
  have cmp : R5WPool.Compares M.toHeadData R D d X.key := by
    rintro x y ⟨j,p,q⟩ ⟨k,v,w⟩
    exact X.cmp x y ⟨R.left j,p,q⟩ ⟨R.left k,v,w⟩
  let Y : Request M R D Q A₀ := { X with
    d := d
    t := t
    history := b
    old := ad
    src := src
    profile := fun j => X.profile (R.left j)
    pool := by rw [mem];exact X.pool
    cmp := cmp
    best := by rw [pool];exact X.best }
  refine ⟨Y,?_,rfl,rfl,fun _ => Iff.rfl⟩
  intro fall
  let a := R.pair R.zero R.zero
  let c := R.pair R.zero (R.S R.zero)
  have e : Y.d a = Y.d c := by
    change X.d (R.left a) = X.d (R.left c)
    simp only [a,c,R.left_pair]
  rcases lt_trichotomy a c with l|l|l
  · exact R5WMixedRows.earlier_ne R (fall a c l) e.symm
  · have h := congrArg R.right l
    simp only [a,c,R.right_pair] at h
    exact ((R5WBlocks.lt_next R).mpr (le_refl R.zero)).ne h
  exact R5WMixedRows.earlier_ne R (fall c a l) e

variable (Y : Request M R D (R5WSmallLetters.checks n Q) A₀)

/-- 在保留降列和零名种子的请求中，全槽极小性直接与末阶段冲突。 -/
theorem live_fails (h : Live Y) : ¬ ∀ i, Y.Least i := by
  intro s
  obtain ⟨_,_,d,_,_,w,_⟩ := same_run Y Y.letters s
  exact R5WJoin.stop d.archive d.price Y.cert Y.history Y.old Y.src.marked h.1 Y.pool h.2
    Y.cmp Y.cost Y.best Y.s Y.value Y.top Y.read (congrFun Y.trim.cap_eq 0) Y.priority w

abbrev ExtraCheck (Q : Extra n) := R5WSmallLetters.checks n Q
abbrev Program (Q : Extra n) := R5WJoin.program n (ExtraCheck Q)

def Guarded (D : Decoder n) (Q : Extra n) :=
  ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
    letI := numOrder M.toHeadData
    ∀ [Zero (Num V)] (R : RawModel (Tests V)) (X : Request M R D (ExtraCheck Q) R.toRaw),
      Live X → ∀ i, X.Least i

/-- 不改变解码器或模型维数。正向以 NoOld 排除降列，反向从原路径取真实请求。 -/
theorem guarded_iff {E : BitTest (good n)} (cert : Certified D E) (lin : D.Linear)
    (ver : Verified D (checks D (ExtraCheck Q))) : D.SafeWords (n+1) ↔ Guarded D Q := by
  constructor
  · intro safe U V M _ R X h
    letI := numOrder M.toHeadData
    exact ((R5WInternal.safe_iff cert lin).mp safe V M X.names R
      ⟨X.d,X.old,X.src.marked,h.1⟩).elim
  intro guard U V M W
  rintro ⟨B,real,path⟩
  obtain ⟨N,names⟩ := Eliminate.expanded M
  letI := numOrder N.toHeadData
  obtain ⟨_,_,R,d,t,_,_,_,_,h,mix,col⟩ := from_real cert lin ver M N names real path
  obtain ⟨j,book,src,_,_,I,o,key,r,cmp,cost,_,_,_,_,_,u,seed,ad,pool,_,F,adm,shift,best⟩ :=
    R5WFreeze.input R names cert ver col.words col.marks col.earlier h mix
  obtain rfl := same_history col.book book
  obtain ⟨b,sound,profile⟩ := R5WJoin.checked names col.book col.words col.earlier
  obtain ⟨A,B',C,K,lA,lB,lC,lK,ord,P,s,k,p,trim,top,read,value,_,⟨letters⟩,_,priority⟩ :=
    R5WRender.priced R N names sound
  let X : Request N R D (ExtraCheck Q) R.toRaw :=
    ⟨names,h,mix,E,cert,d,_,col.book,col.words,src,b,sound,profile,u,ad,pool,F,adm,shift,
      I,key,r,cmp,cost,best,A,B',C,K,ord,P,s,k,p,trim,top,read,value,letters,priority⟩
  have live : Live X := ⟨col.earlier,seed⟩
  exact live_fails X live (guard _ N R X live)

theorem fixed_iff (Q : Extra n) : (Program Q).SafeWords (n+1) ↔ Guarded (Program Q) Q := by
  obtain ⟨_,cert,lin,ver⟩ := (R5WJoin.available n (ExtraCheck Q)).choose_spec
  exact guarded_iff cert lin ver

/-- 删除真正下降的请求仍保留全称条件的全部强度。 -/
theorem nonfall_iff (ver : Verified D (checks D (ExtraCheck Q))) : R5WLate.Inputs D Q ↔
    ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
      letI := numOrder M.toHeadData
      ∀ [Zero (Num V)] (R : RawModel (Tests V)) (X : Request M R D (ExtraCheck Q) R.toRaw),
        ¬ Fall X → ∀ i, X.Least i := by
  constructor
  · intro h U V M _ R X _
    letI := numOrder M.toHeadData
    exact (remaining X).mp (h V M R X)
  intro h U V M _ R X
  letI := numOrder M.toHeadData
  obtain ⟨Z,p,_,_,same⟩ := duplicate X ver
  exact (remaining X).mpr (fun i => (same i).mp (h V M R Z p i))
end
end R5WSlotsReview
