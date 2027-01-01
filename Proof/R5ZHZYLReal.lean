import R5ZHZYLRequest
/-! 在 Ground 的同一预执行上改写 R5WReselectReal。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5ZHZYL.Rows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open R5WPool
open Bare.Endpoint.Local HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WFreeze R5WGoodPart R5WArrivals R5WLetterRows
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : R5WCode.Decoder n} {Q : R5WHistory.Extra n}
  {U Y : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Bare.Ground V} {ℓ : ℕ}
  (X : Request M R D Q ℓ) (i : Fin (n+1))
local notation "H₀" => M.toHeadData
local notation "ma" => X.mat
local notation "ph" => X.ph
local notation "run₀" => X.run

open R5WBranches (numeral Reply head none_of_closed)
open R5WTerminal (Inherit Has)
local notation "Z₀" => X.pre.raw X.pre.first
local notation "T₀" => X.closed
local notation "pick₀" => X.pick
variable {x f y : Old V} {z w j k v : Num V}
open R5ZHZYL.Front (Data Located dataAt finger)
theorem picked (z : X.rows.Occ) : X.pick z.val.1 := X.picked z
theorem slots (z : X.rows.Occ) : Slots R H₀ z.val.1 := X.front.slots z
theorem physical (z : X.rows.Occ) {j : Num V} {c : X.C} (a : X.audit.tails z i j = ↑c) :
    let t := finger X.audit i z.val.1 z.val.2 j
    t < R5WKeys.lengthAt R H₀ z.val.1 ∧
    R5WPrices.keep R D (R5WPrices.col R H₀ z.val.1) (R.S z.val.2) t ∧
    X.P.height z.val.1 t ∈ Set.Ico (X.trim.alpha.cap (n-i.val)) (X.trim.alpha.cap (n-i.val+1)) ∧
    X.trim.alpha.strip (n-i.val) (X.P.height z.val.1 t) = c := by
  exact Front.physical X.audit i X.front z a

theorem source (z : X.rows.Occ) :
    let p := mother H₀ R z.val.1
    (∃ f, Load R H₀ z.val.1 p f) ∧ (∃ m, R.left p = X.d m) ∧ len R (R.left p) ≤ R.left p ∧
    ∀ t, t < R5WKeys.lengthAt R H₀ z.val.1 → ∃ v, Frame R p t v := by
  obtain ⟨p,f,l⟩ := R5WCrossStep.loaded ma ph (R5WChanges.present run₀ (picked X z))
  obtain ⟨v,m,_,eq,_⟩ := R5WCrossStep.layer_of ma ph run₀ X.src X.pool (picked X z) l
  simp only [R5WLetterRows.mother,R5WKeys.lengthAt,R5WFreeze.address_eq R l]
  exact ⟨⟨_,l⟩,⟨_,eq⟩,v.1,fun _ => R5WCrossStep.frame ma ph run₀ X.src X.pool (picked X z) l⟩

theorem closed_tag {w} (ip : InPool R X.d w) : (Z₀).name (numeral H₀ w) = ⊥ := by
  have rt := X.src.atRoot R ip
  obtain ⟨a,e,_⟩ := ip
  rw [X.mat.table]
  apply last_label R
  intro q g load
  rcases load.2 with ⟨eq,p,rep,_⟩|⟨_,_,bad⟩
  · obtain rfl := OldInduction.old_inj H₀ eq
    exact (none_of_closed R (X.src.marked a).2.1.1 (rt.bound.trans_eq e) rt.closed _ rep).elim
  exact (pack_ne bad).elim

theorem closed_member (pick : pick₀ x) (l : Load R H₀ x z f) (a : Frame R z k v)
    (c : R5WBlocks.Closed R (height R z k) j) :
    let r := numeral H₀ (R5WLetterPay.child R z v j)
    (Z₀).name r = ⊥ ∧ (T₀).member r := by
  obtain ⟨_,b,_,e,_⟩ := R5WCrossStep.layer_of ma ph run₀ X.src X.pool pick l
  have ip : InPool R X.d (R5WLetterPay.child R z v j) :=
    ⟨b,by rw [R5WLetterPay.child,R5WLetterRows.inside,R.left_pair,e],R5WLetterPay.occurs R a c⟩
  exact ⟨closed_tag X ip,(inPool_iff H₀ R X.d _).mp ip⟩

theorem pool_shut (ip : InPool R X.d w) (p : Num V) : ¬ Reply R (head R w) p := by
  have rt := X.src.atRoot R ip
  obtain ⟨b,e,_⟩ := ip
  exact none_of_closed R (X.src.marked b).2.1.1 (rt.bound.trans_eq e) rt.closed p

theorem inspect (ok : ∀ k, Check R n (X.d k)) (z : X.rows.Occ) {t : Num V}
    (lt : t < R5WKeys.lengthAt R H₀ z.val.1) :
    Fits R n (phys R (mother H₀ R z.val.1)) (height R (mother H₀ R z.val.1) t) := by

  have run := X.run
  obtain ⟨f,l⟩ := (source X z).1
  obtain ⟨val,m,s,_,⟨j,jl,e⟩,att,_⟩ := R5WCrossStep.layer_of ma ph run X.src X.pool (picked X z) l
  have u := val.2.1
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
    let t := finger X.audit i z.val.1 z.val.2 j
    Cut R (num H₀ (n-i.val)) (phys R w) (height R w t) := by
  have p := physical X i z a
  obtain ⟨b,_,shape,h⟩ := inspect X ok z p.1
  have data := X.physical z
  let u := height R (mother H₀ R z.val.1) (finger X.audit i z.val.1 z.val.2 j)
  have v : X.P.height z.val.1 (finger X.audit i z.val.1 z.val.2 j) ∈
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


/-- 每一有效位置确实存单裸实址或从旧槽继承的回复。 -/
def Real (r : Old V) (w t d j y : Num V) (a : Old V) :=
  Root R w t d j ∧ loc R y = site R (height R w t) (R.S (phys R w)) j ∧
  ((R5WBlocks.Closed R (height R w t) j ∧ a = numeral H₀ y ∧
    (R5WBlocks.pool R X.d H₀ X.key X.r).member a ∧ (X.pre.raw X.pre.first).name a = ⊥) ∨
   ∃ p < phys R w, Reply R (head R y) p ∧ Has R H₀ r p ∧
    Inherit R H₀ r (numeral H₀ p) (numeral H₀ y) a)

theorem real (ok : ∀ k, Check R n (X.d k)) (z : X.rows.Occ) {j v k : Num V} {c : X.C}
    (a : X.audit.tails z i j = ↑c)
    (fr : Frame R (mother H₀ R z.val.1) (finger X.audit i z.val.1 z.val.2 j) v)
    (hk : k < count R (dataAt X.audit i z.val.1 z.val.2 j v)) {b : Old V}
    (st : Store R H₀ z.val.1 (numeral H₀ (child R (dataAt X.audit i z.val.1 z.val.2 j v) k)) b) :
    let q := dataAt X.audit i z.val.1 z.val.2 j v
    Real X z.val.1 (mother H₀ R z.val.1) (finger X.audit i z.val.1 z.val.2 j)
      (num H₀ (n-i.val)) (pos R q k) (child R q k) b := by
  let w := mother H₀ R z.val.1
  let t := finger X.audit i z.val.1 z.val.2 j
  let q := dataAt X.audit i z.val.1 z.val.2 j v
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
    have h := closed_member X (picked X z) l fr closed
    have ident : y = R5WLetterPay.child R w v (pos R q k) := R5WLetterRows.address_eq R _ _ _ _ _
    change _ ∧ numeral H₀ y = numeral H₀ y ∧ _
    rw [ident]
    exact ⟨closed,rfl,h.2,h.1⟩
  have e : Reply R (get R (height R w t) (pos R q k)) p := .inl ⟨bare,pa⟩
  have rep : Reply R (head R y) p := eq.symm ▸ e
  have hit := R5WCrossStep.old_slot ma ph run₀ X.src X.pool (picked X z) l (physical X i z a).1 root.2.1 e lt
  exact .inr ⟨p,lt,rep,hit,(store_open R (slots X z) rep hit).mp st⟩

def PhysicalRows (B : Data X.audit X.letters i) := ∀ c, Used X.audit i c → ∃ z : X.rows.Occ, ∃ j v,
    X.audit.tails z i j = ↑c ∧
    let w := mother H₀ R z.val.1
    let t := finger X.audit i z.val.1 z.val.2 j
    let d := num H₀ (n-i.val)
    let q := dataAt X.audit i z.val.1 z.val.2 j v
    Frame R w t v ∧ Cut R d (phys R w) (height R w t) ∧ B.len c = count R q ∧
    ∀ k, k < count R q → Real X z.val.1 w t d (pos R q k) (child R q k) (B.kid c k)

theorem physicalRows (ok : ∀ k, Check R n (X.d k)) {B : Data X.audit X.letters i} (l : Located X.audit X.letters i B) :
    PhysicalRows X i B := by
  intro c h
  obtain ⟨z,j,v,a,fr,e,st⟩ := l c h
  exact ⟨z,j,v,a,fr,cut X i ok z a,e,fun k hk => real X i ok z a fr hk (st k hk)⟩

end
end R5ZHZYL.Rows
