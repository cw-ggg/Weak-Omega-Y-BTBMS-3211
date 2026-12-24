import R5WLetterRowsStandard
import R5WLetterPaySource
/-! 读同次验史。用帽区间识别物理列数，排除实体行中的缺槽分支。 -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5WLetterRows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WFreeze R5WGoodPart R5WJoin
open R5WBranches (numeral Reply head)
open R5WTerminal (Inherit Has)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : R5WCode.Decoder n} {Q : R5WHistory.Extra n}
  {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
local notation "H₀" => M.toHeadData

abbrev checks (n : ℕ) (Q : R5WHistory.Extra n := R5WSiblings.unitCheck n) := (extra n).and Q

theorem tested (X : Request M R D (checks n Q) A₀) (k : Num V) : Check R n (X.d k) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := R5WTapes.project (X.history.finalCheck k)
  exact h

variable (X : Request M R D Q A₀) (i : Fin (n+1))

theorem lit_num (R : RawModel (Tests V)) {H : HeadData V} (names : BareRun.Named H) (j : Nat) :
    lit R j = num H j := by
  induction j with
  | zero =>
    apply le_antisymm (R5WBlocks.zero_le R _)
    exact le_of_not_gt fun l => (PacketTower.zero H).choose_spec.2 R.zero.val (R5WPool.cast_order R names l)
  | succ j h => exact (congrArg R.S h).trans (R5WPrices.bump_eq names R j)

theorem inspect (ok : ∀ k, Check R n (X.d k)) (z : X.rows.Occ) {t : Num V}
    (lt : t < R5WKeys.lengthAt R H₀ z.val.1) :
    Fits R n (phys R (mother H₀ R z.val.1)) (height R (mother H₀ R z.val.1) t) := by
  have mat := R5WKeys.bareMatch R X.names X.ad X.k X.p X.h X.F X.adm
  have ph := R5WKeys.barePhysical R X.names
  have run := (execute M X.pre).choose_spec.1
  obtain ⟨f,l⟩ := (source X z).1
  obtain ⟨u,m,s,⟨j,jl,e⟩,att⟩ := R5WChanges.layer_of mat ph run X.src X.pool
    (R5WChanges.present run (picked X z)) l
  let w := mother H₀ R z.val.1
  have h : phys R w < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ u
  have g : get R s (phys R w) = head R w := att.2.2 _ u
  have v := ok m j jl
  simp only [e,R.left_pair,R.right_pair] at v
  have a := v _ h (R5WBranches.base_le R _ _).not_gt t (by rw [g];exact lt)
  rw [g] at a;exact a

theorem cut (ok : ∀ k, Check R n (X.d k)) (z : X.rows.Occ) {j : Num V} {c : X.C}
    (a : X.audit.tails z i j = ↑c) :
    let w := mother H₀ R z.val.1
    let t := finger X i z.val.1 z.val.2 j
    Cut R (num H₀ (n-i.val)) (phys R w) (height R w t) := by
  have p := physical X i z a
  obtain ⟨b,_,shape,h⟩ := inspect X ok z p.1
  have data := R5WKeys.selectedPhysical R X.names X.ad X.k X.p X.h X.F X.adm X.src X.pool X.cert X.profile z
  let u := height R (mother H₀ R z.val.1) (finger X i z.val.1 z.val.2 j)
  have v : X.P.height z.val.1 (finger X i z.val.1 z.val.2 j) ∈
      Set.Ico (X.trim.alpha.cap b) (X.trim.alpha.cap (b+1)) := by
    rw [X.top.top,X.trim.cap_eq]
    change X.ord.weight z.val.1 (R5WKeys.expr R u) ∈ _
    rcases R5WSmallLetters.view X.sound X.names X.ord data.ordered (data.logged _ p.1) shape with eq|q
    · change R5WKeys.expr R u = _ at eq
      rw [eq,R5WPrices.cap_equal X.sound X.names X.ord z.val.1 (OldInduction.old H₀ R.zero)]
      exact ⟨le_rfl,R5WPrices.increasing _ _ (Nat.lt_succ_self _)⟩
    exact ⟨q.lo.le,q.hi⟩
  have eq : b = n-i.val := by
    have ab := X.trim.alpha.strict.lt_iff_lt.mp (v.1.trans_lt p.2.2.1.2)
    have ba := X.trim.alpha.strict.lt_iff_lt.mp (p.2.2.1.1.trans_lt v.2)
    omega
  rw [lit_num R X.names,eq] at h
  exact h

open R5WPool (site loc)

/-- 每一有效位置确实存单裸实址或从旧槽继承的回复。 -/
def Real (r : Old V) (w t d j y : Num V) (a : Old V) :=
  Root R w t d j ∧ loc R y = site R (height R w t) (R.S (phys R w)) j ∧
  ((R5WBlocks.Closed R (height R w t) j ∧ a = numeral H₀ y ∧
    (R5WBlocks.pool R X.d H₀ X.key X.r).member a ∧ (X.pre.raw X.pre.first).name a = ⊥) ∨
   ∃ p < phys R w, Reply R (head R y) p ∧ Has R H₀ r p ∧
    Inherit R H₀ r (numeral H₀ p) (numeral H₀ y) a)

theorem real (ok : ∀ k, Check R n (X.d k)) (z : X.rows.Occ) {j v k : Num V} {c : X.C}
    (a : X.audit.tails z i j = ↑c)
    (fr : Frame R (mother H₀ R z.val.1) (finger X i z.val.1 z.val.2 j) v)
    (hk : k < count R (dataAt X i z.val.1 z.val.2 j v)) {b : Old V}
    (st : Store R H₀ z.val.1 (numeral H₀ (child R (dataAt X i z.val.1 z.val.2 j v) k)) b) :
    let q := dataAt X i z.val.1 z.val.2 j v
    Real X z.val.1 (mother H₀ R z.val.1) (finger X i z.val.1 z.val.2 j)
      (num H₀ (n-i.val)) (pos R q k) (child R q k) b := by
  let w := mother H₀ R z.val.1
  let t := finger X i z.val.1 z.val.2 j
  let q := dataAt X i z.val.1 z.val.2 j v
  let y := child R q k
  have root := atRoot R hk
  obtain ⟨⟨f,l⟩,⟨m,src⟩,lim,_⟩ := source X z
  have atY : loc R y = site R (height R w t) (R.S (phys R w)) (pos R q k) := fr.loc R lim _ _
  have eq : head R y = get R (height R w t) (pos R q k) := by
    rw [head,R5WBranches.word,R5WBranches.col,atY,R5WPool.layer,site,R.right_pair,R.left_pair,R.left_pair]
  refine ⟨root,atY,?_⟩
  obtain ⟨bare,one|⟨p,lt,pa⟩⟩ := (cut X i ok z a).2.2.2 _ root.2.1 root.1 root.2.2
  · left
    have shut : ∀ p, ¬ Reply R (head R y) p := by
      intro p
      rw [eq]
      rintro (⟨_,s⟩|⟨bad,_⟩)
      · exact one.le.not_gt s.1
      exact bad bare
    obtain rfl := (store_closed R shut).mp st
    have walk := fr.1
    rw [src] at walk
    have bound := (R5WPool.level_bound R (X.src.marked m).2.1 walk).2
    rw [fr.2.2.2.2.1,R.left_pair] at bound
    have closed : R5WBlocks.Closed R (height R w t) (pos R q k) :=
      ⟨root.2.1,.inr ⟨one,(R5WBranches.bare R (X.src.marked m).2.1.1 bound root.2.1 root.2.2.1).mpr bare⟩⟩
    have h := R5WLetterPay.closed_member X (picked X z) l fr closed
    have ident : y = R5WLetterPay.child R w v (pos R q k) := address_eq R _ _ _ _ _
    change _ ∧ numeral H₀ y = numeral H₀ y ∧ _
    rw [ident]
    exact ⟨closed,rfl,h.2,h.1⟩
  have e : Reply R (get R (height R w t) (pos R q k)) p := .inl ⟨bare,pa⟩
  have rep : Reply R (head R y) p := eq.symm ▸ e
  have hit := R5WLetterPay.old_slot X (picked X z) l (physical X i z a).1 root.2.1 e lt
  exact .inr ⟨p,lt,rep,hit,(store_open R (slots X z) rep hit).mp st⟩

def PhysicalRows (B : Data X i) := ∀ c, Used X.audit i c → ∃ z : X.rows.Occ, ∃ j v,
    X.audit.tails z i j = ↑c ∧
    let w := mother H₀ R z.val.1
    let t := finger X i z.val.1 z.val.2 j
    let d := num H₀ (n-i.val)
    let q := dataAt X i z.val.1 z.val.2 j v
    Frame R w t v ∧ Cut R d (phys R w) (height R w t) ∧ B.len c = count R q ∧
    ∀ k, k < count R q → Real X z.val.1 w t d (pos R q k) (child R q k) (B.kid c k)

theorem physicalRows (ok : ∀ k, Check R n (X.d k)) {B : Data X i} (l : Located X i B) :
    PhysicalRows X i B := by
  intro c h
  obtain ⟨z,j,v,a,fr,e,st⟩ := l c h
  exact ⟨z,j,v,a,fr,cut X i ok z a,e,fun k hk => real X i ok z a fr hk (st k hk)⟩

theorem checkedRows (Y : Request M R D (checks n Q) A₀) (i : Fin (n+1)) (early : Y.Early) :
    ∃ B : Data Y i, Located Y i B ∧ PhysicalRows Y i B := by
  obtain ⟨B,l⟩ := rows Y i early
  exact ⟨B,l,physicalRows Y i (tested Y) l⟩
end
end R5WLetterRows
