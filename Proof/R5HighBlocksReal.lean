import R5HighBlocksRows
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace R5HighBlocks.Rows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open R5WPool
open Bare.Endpoint.Local HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WFreeze R5WGoodPart R5WArrivals R5WLetterRows
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : R5WCode.Decoder n} {Q : R5WHistory.Extra n}
  {U Y : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {H : HeadData V} {A₀ : Raw (Tests V)}
  (X : Request H R D Q A₀) (i : Fin (n+1))

open R5WBranches (numeral Reply head none_of_closed)
open R5WTerminal (Inherit Has)
local notation "Z₀" => X.first
local notation "T₀" => X.closed
local notation "pick₀" => X.pick
variable {x f y : Old V} {z w j k v : Num V}
theorem closed_tag {w} (ip : InPool R X.d w) : (Z₀).name (numeral H w) = ⊥ := by
  have rt := X.root.src.atRoot R ip
  obtain ⟨a,e,_⟩ := ip
  apply last_label R
  intro q g load
  rcases load.2 with ⟨eq,p,rep,_⟩|⟨_,_,bad⟩
  · obtain rfl := OldInduction.old_inj H eq
    exact (none_of_closed R (X.root.src.marked a).2.1.1 (rt.bound.trans_eq e) rt.closed _ rep).elim
  exact (pack_ne bad).elim

theorem closed_member (pick : pick₀ x) (l : Load R H x z f) (a : Frame R z k v)
    (c : R5WBlocks.Closed R (height R z k) j) :
    let r := numeral H (R5WLetterPay.child R z v j)
    (Z₀).name r = ⊥ ∧ (T₀).member r := by
  obtain ⟨_,b,_,e,_⟩ := R5HighReadback.layer_of X.root X.k pick l
  have ip : InPool R X.d (R5WLetterPay.child R z v j) :=
    ⟨b,by rw [R5WLetterPay.child,R5WLetterRows.inside,R.left_pair,e],R5WLetterPay.occurs R a c⟩
  exact ⟨closed_tag X ip,(inPool_iff H R X.d _).mp ip⟩

theorem pool_shut (ip : InPool R X.d w) (p : Num V) : ¬ Reply R (head R w) p := by
  have rt := X.root.src.atRoot R ip
  obtain ⟨b,e,_⟩ := ip
  exact none_of_closed R (X.root.src.marked b).2.1.1 (rt.bound.trans_eq e) rt.closed p

theorem inspect (ok : ∀ k, Check R n (X.d k)) (z : X.rows.Occ) {t : Num V}
    (lt : t < R5WKeys.lengthAt R H z.val.1) :
    Fits R n (phys R (mother H R z.val.1)) (height R (mother H R z.val.1) t) := by

  obtain ⟨f,l⟩ := (source X z).1
  obtain ⟨val,m,s,_,⟨j,jl,e⟩,att,_⟩ := R5HighReadback.layer_of X.root X.k (picked X z) l
  have u := val.2.1
  let w := mother H R z.val.1
  have h : phys R w < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ u
  have g : get R s (phys R w) = head R w := att.2.2 _ u
  have v := ok m j jl
  simp only [e,R.left_pair,R.right_pair] at v
  have a := v _ h (R5WBranches.base_le R _ _).not_gt t (by rw [g];exact lt)
  rw [g] at a;exact a

theorem cut (ok : ∀ k, Check R n (X.d k)) (z : X.rows.Occ) {j : Num V} {c : X.C}
    (a : X.audit.tails z i j = ↑c) :
    let w := mother H R z.val.1
    let t := finger X i z.val.1 z.val.2 j
    Cut R (num H (n-i.val)) (phys R w) (height R w t) := by
  have p := physical X i z a
  obtain ⟨b,_,shape,h⟩ := inspect X ok z p.1
  have ordered := (R5HighReadback.stock X.root X.k).ordered (X.picked z)
  let u := height R (mother H R z.val.1) (finger X i z.val.1 z.val.2 j)
  have v : X.P.height z.val.1 (finger X i z.val.1 z.val.2 j) ∈
      Set.Ico (X.trim.alpha.cap b) (X.trim.alpha.cap (b+1)) := by
    rw [X.top.top,X.trim.cap_eq]
    change X.ord.weight z.val.1 (R5WKeys.expr R u) ∈ _
    rcases R5WSmallLetters.view X.sound X.root.names X.ord ordered (X.logged z _ p.1) shape with eq|q
    · change R5WKeys.expr R u = _ at eq
      rw [eq,R5WPrices.cap_equal X.sound X.root.names X.ord z.val.1 (OldInduction.old H R.zero)]
      exact ⟨le_rfl,R5WPrices.increasing _ _ (Nat.lt_succ_self _)⟩
    exact ⟨q.lo.le,q.hi⟩
  have eq : b = n-i.val := by
    have ab := X.trim.alpha.strict.lt_iff_lt.mp (v.1.trans_lt p.2.2.1.2)
    have ba := X.trim.alpha.strict.lt_iff_lt.mp (p.2.2.1.1.trans_lt v.2)
    omega
  rw [lit_num R X.root.names,eq] at h
  exact h


open R5WBranches (base_le first_eq)
open R5WCrossStep (Below)
open R5WHistory (old_iff)
theorem old_slot {i : Num V} (pick : X.pick x) (l : Load R H x z f)
    (hk : i < len R (head R z)) (hj : j < len R (height R z i))
    (e : Reply R (get R (height R z i) j) w) (lt : w < phys R z) : Has R H x w := by
  obtain ⟨val,a,s,_,ls,att,rows⟩ := R5HighReadback.layer_of X.root X.k pick l
  have bound : phys R z < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ val.2.1
  have row := rows z (.inl rfl)
  have inspect := X.root.src.inspect a
  have read := X.root.src.simple a
  obtain ⟨t,ls',at'⟩ := inspect.child ls bound (base_le R _ _) (k := i) (by rw [row];exact hk)
  rw [row] at at'
  let r := add R (R.S (phys R z)) j
  have high : r < len R t := by rw [at'.1];exact R5WBlocks.shift_strict R _ hj
  have lo : R.S (phys R z) ≤ r := base_le R _ _
  have loc : get R t r = get R (height R z i) j := at'.2.2 _ hj
  have par : ∃ q, R5WHistory.Parent R (get R t r) q w := by
    rw [loc];exact e.elim (fun h => ⟨_,h.2⟩) (fun h => ⟨_,h.2⟩)
  obtain ⟨q,h⟩ := par
  obtain ⟨_,law⟩ := inspect.laws read ls' high lo h.1
  obtain rfl := first_eq R law.parent h
  have early := (R5WBlocks.next R).mp lo
  have old := law.support _ early (inspect.owner read ls' high lo) lt
  have simple := read.simple ls' high
  have ok := ((inspect.layer ls').2 _ high lo).1
  refine (R5HighReadback.stock X.root X.k).prior X.root.src X.root.mem pick l ?_ simple ok.2.1 (lt.trans early) early.le
    ((old_iff simple ok early.le (lt.trans early)).mpr old)
  intro b left
  have le : phys R b ≤ phys R z := left.elim (fun e => e ▸ le_rfl) (fun d => (Below.lt R d).le)
  exact (at'.2.1 _ ((R5WBlocks.lt_next R).mpr le)).trans (rows b left)

/-- 每一有效位置确实存单裸实址或从旧槽继承的回复。 -/
def Real (r : Old V) (w t d j y : Num V) (a : Old V) :=
  Root R w t d j ∧ loc R y = site R (height R w t) (R.S (phys R w)) j ∧
  ((R5WBlocks.Closed R (height R w t) j ∧ a = numeral H y ∧
    (R5WBlocks.pool R X.d H X.root.key X.root.r).member a ∧ (X.first).name a = ⊥) ∨
   ∃ p < phys R w, Reply R (head R y) p ∧ Has R H r p ∧
    Inherit R H r (numeral H p) (numeral H y) a)

theorem real (ok : ∀ k, Check R n (X.d k)) (z : X.rows.Occ) {j v k : Num V} {c : X.C}
    (a : X.audit.tails z i j = ↑c)
    (fr : Frame R (mother H R z.val.1) (finger X i z.val.1 z.val.2 j) v)
    (hk : k < count R (dataAt X i z.val.1 z.val.2 j v)) {b : Old V}
    (st : Store R H z.val.1 (numeral H (child R (dataAt X i z.val.1 z.val.2 j v) k)) b) :
    let q := dataAt X i z.val.1 z.val.2 j v
    Real X z.val.1 (mother H R z.val.1) (finger X i z.val.1 z.val.2 j)
      (num H (n-i.val)) (pos R q k) (child R q k) b := by
  let w := mother H R z.val.1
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
    have bound := (R5WPool.level_bound R (X.root.src.marked m).2.1 walk).2
    rw [fr.2.2.2.2.1,R.left_pair] at bound
    have closed : R5WBlocks.Closed R (height R w t) (pos R q k) :=
      ⟨root.2.1,.inr ⟨one,(R5WBranches.bare R (X.root.src.marked m).2.1.1 bound root.2.1 root.2.2.1).mpr bare⟩⟩
    have h := closed_member X (picked X z) l fr closed
    have ident : y = R5WLetterPay.child R w v (pos R q k) := R5WLetterRows.address_eq R _ _ _ _ _
    change _ ∧ numeral H y = numeral H y ∧ _
    rw [ident]
    exact ⟨closed,rfl,h.2,h.1⟩
  have e : Reply R (get R (height R w t) (pos R q k)) p := .inl ⟨bare,pa⟩
  have rep : Reply R (head R y) p := eq.symm ▸ e
  have hit := old_slot X (picked X z) l (physical X i z a).1 root.2.1 e lt
  exact .inr ⟨p,lt,rep,hit,(store_open R (slots X z) rep hit).mp st⟩

end
end R5HighBlocks.Rows
