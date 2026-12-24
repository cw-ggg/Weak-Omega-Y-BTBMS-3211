import R5WLetterPayLast
import R5WLetterRowsReal
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5WLetterPay
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WPool R5WBranches R5WFreeze R5WJoin R5WTerminal
open R5WHistory (Extra Parent)
open R5WLetterRows (Frame height)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
  {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) {x f y : Old V} {z w i j k v p : Num V}
local notation "H₀" => M.toHeadData
local notation "Z₀" => X.pre.raw X.pre.first
local notation "T₀" => R5WBlocks.pool R X.d H₀ X.key X.r
local notation "g₀" => Classical.choose (execute M X.pre)
local notation "pick₀" => X.pre.picked (view V g₀) X.pre.first
local notation "match₀" => R5WKeys.bareMatch R X.names X.ad X.k X.p X.h X.F X.adm
local notation "ph₀" => R5WKeys.barePhysical R X.names
local notation "run₀" => And.left (Classical.choose_spec (execute M X.pre))
open R5WLetterRows (Data Located dataAt mother)
open R5WGoodPart (Used Blocks Payments)
variable (u : Fin (n+1)) (B : Data X u)

/-- 第一个障碍有同名已选出处，却缺首表成员。第二个障碍只可能在非末闭列。 -/
def Obstruction (o : X.rows.Occ) (w : Num V) (y : Old V) :=
  (¬ (Z₀).member y ∧ ¬ (T₀).member y ∧ ∃ p b t,
    p < phys R (mother H₀ R o.val.1) ∧ Reply R (head R w) p ∧
    Slot R H₀ o.val.1 p b ∧ Chain H₀ o.val.1 t ∧ pick₀ t ∧
    (Z₀).name t = ↑b ∧ B.tag y = ↑b) ∨
  ((T₀).member y ∧ y = numeral H₀ w ∧ B.tag y = ⊥ ∧
    R.S (col R w) < len R (word R w) ∧ ¬ Larger X (loc R w))

theorem fail_iff (ok : ∀ a, R5WLetterRows.Check R n (X.d a))
    {c : X.C} {o : X.rows.Occ} (r : Represents X u B c o k v)
    (h : smallLt H₀ j (B.len c)) :
    ¬ Bill X (B.kid c j) ↔ Obstruction X u B o
      (R5WLetterRows.child R (dataAt X u o.val.1 o.val.2 k v) j) (B.kid c j) := by
  let q := dataAt X u o.val.1 o.val.2 k v
  let w := R5WLetterRows.child R q j
  constructor
  · intro fail
    have hj := (R5WKeys.num_order X.names _ _ R.less).mp h
    rw [r.2.2.1] at hj
    obtain ⟨root,eq,⟨_,e,m,t⟩|⟨p,lt,rep,_⟩⟩ :=
      R5WLetterRows.real X u ok o r.1 r.2.1 hj (r.2.2.2 _ hj)
    · have ip := (inPool_iff H₀ R X.d w).mpr (by rw [e] at m;exact m)
      have no : ¬ Larger X (loc R w) := fun v => fail (e.symm ▸ (closed_iff X ip).mpr v)
      refine .inr ⟨m,e,by rw [B.tag_eq];exact t,?_,no⟩
      have b : col R w < len R (word R w) := by
        change loc R w = _ at eq
        rw [R5WBranches.col,R5WBranches.word,eq,layer,site,R.left_pair,R.left_pair,R.right_pair]
        exact root.2.1
      apply ((R5WBlocks.next R).mpr b).lt_of_ne
      obtain ⟨_,ld⟩ := (R5WLetterRows.source X o).1
      exact fun a => no (larger_last X (R5WLetterRows.picked X o) ld a.symm)
    obtain ⟨l,r',_,b,t,m,i,s,e,g⟩ := actual_open X u B r h rep lt
    exact .inl ⟨l,r',p,b,t,lt,rep,m,i,s,e,g⟩
  rintro (⟨l,m,_⟩|⟨m,e,_,_,no⟩) pay
  · exact pay.elim (fun a => m a.2.1) (fun a => l a.2.1)
  rw [e] at m pay
  exact no ((closed_iff X ((inPool_iff H₀ R X.d _).mpr m)).mp pay)

/-- 沿用实选行时，对每一实际代表检查即可。失败见证也必须给出实际 `Used` 和有效格号。 -/
theorem failure (ok : ∀ a, R5WLetterRows.Check R n (X.d a)) (located : Located X u B)
    (G : Blocks H₀ Z₀ T₀ (Used X.audit u) X.letters.code)
    (tag : G.tag = B.tag) (length : G.len = B.len) (kid : G.kid = B.kid) :
    ¬ Payments G (Set.range X.u) pick₀ ↔
    ∃ c, Used X.audit u c ∧ ∃ o k v, Represents X u B c o k v ∧
      ∃ j, smallLt H₀ j (B.len c) ∧ Obstruction X u B o
        (R5WLetterRows.child R (dataAt X u o.val.1 o.val.2 k v) j) (B.kid c j) := by
  have norm : Payments G (Set.range X.u) pick₀ ↔
      ∀ c, Used X.audit u c → ∀ j, smallLt H₀ j (B.len c) → Bill X (B.kid c j) := by
    simp only [Payments,tag,length,kid,B.tag_eq,eq_self,true_and,Bill]
    rfl
  rw [norm]
  constructor
  · intro no
    push Not at no
    obtain ⟨c,h,j,l,f⟩ := no
    obtain ⟨o,k,v,r⟩ := located c h
    exact ⟨c,h,o,k,v,r,j,l,(fail_iff X u B ok r l).mp f⟩
  rintro ⟨c,h,_,_,_,r,j,l,b⟩ paid
  exact (fail_iff X u B ok r l).mpr b (paid c h j l)
end
end R5WLetterPay
