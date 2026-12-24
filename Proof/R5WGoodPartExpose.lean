import R5WGoodPartSelect
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5WGoodPart
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open BoundedDef HullTriangle R4Forest R5WInternal R5WFreeze R5WChanges R5WChart Classical
open R5WLogic HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B C K L : Type} {V : ℕ → U → U → Prop}
  {n : Nat} {M : Thin.Model true (n+1) V} {Q : Raw (Tests V)}
  [LinearOrder K] [LinearOrder L] [LinearOrder A] [LinearOrder B] [LinearOrder C]
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
variable {u : Num V → Old V} (names : BareRun.Named M.toHeadData) (ad : Admissible M.toHeadData u)
  (k : Keys V K) (p : Ranking M.toHeadData)
  (h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q)
  (J₀ : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    R4Forest.Tails (Num V) (Old V))
  (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) h
    J₀.admissible = Admissible M.toHeadData)

local notation "S₀" => bareSetup R names ad k p h J₀ adm
local notation "g₀" => Classical.choose (execute M S₀)
local notation "Y₀" => R5WFreeze.selected R names ad k p h J₀ adm
local notation "Z₀" => Setup.raw S₀ (Setup.first S₀)
local notation "picked₀" => Setup.picked S₀ (view V g₀) (Setup.first S₀)

variable {D : R5WCode.Decoder n} {P : R5WKeys.Parts M.toHeadData A B}
  {F : Alphabet A C} {f : Num V → Num V} {key : Old V → L} {cost : Ranking M.toHeadData}
  {Y : Rows M.toHeadData} (a : R5WPrices.Audit R D P F Y) (b : Letters P F)
  (e : Fin (n+1))

variable {R}

/-- Witnesses at physical occurrences may differ even for equal stripped letters.
`expose` is allowed to be a relation and only needs one successful reading. -/
structure Reading (a : R5WPrices.Audit R D P F Y) (e : Fin (n+1)) where
  expose : Old V → Num V → Num V → Old V → Prop
  test : RowTest (M := M) expose
  total : ∀ z : Y.Occ, ∀ j c, a.tails z e j = ↑c → ∃ g, expose z.val.1 z.val.2 j g
  len : Old V → Num V
  kid : Old V → Num V → Old V

def Shows (r : Reading a e) (c : C) (g : Old V) :=
  ∃ z : Y.Occ, ∃ j, a.tails z e j = ↑c ∧ r.expose z.val.1 z.val.2 j g

variable (r : Reading a e)

theorem offered_iff (c : C) (g : Old V) : Offered a b e r.expose (b.code c) g ↔ Shows a e r c g := by
  constructor
  · rintro ⟨x,i,j,m,⟨v,t,h⟩,q⟩
    obtain rfl := b.inj h
    exact ⟨⟨(x,i),m⟩,j,t,q⟩
  rintro ⟨z,j,t,q⟩
  exact ⟨_,_,j,z.property,⟨c,t,rfl⟩,q⟩

theorem canonical (active : ActiveTest Y) (ranker : Ranking M.toHeadData)
    (pr : Test M.toHeadData (up {old} old) (fun z => ranker.rank z.1 ≤ ranker.rank z.2)) :
    ∃ row : C → Old V, (∀ c, Used a e c → Shows a e r c (row c)) ∧
      Test M.toHeadData (up {old} old) (fun z => ∃ c, Used a e c ∧ b.code c = z.1 ∧ row c = z.2) := by
  have m (x g) (w : Offered a b e r.expose x g) : ∃ c, Used a e c ∧ b.code c = x := by
    obtain ⟨x,i,j,f,⟨c,q,v⟩,_⟩ := w
    exact ⟨c,⟨⟨(x,i),f⟩,j,q⟩,v⟩
  have ex (c) (w : Used a e c) : ∃ g, Offered a b e r.expose (b.code c) g := by
    obtain ⟨x,j,t⟩ := w
    obtain ⟨g,l⟩ := r.total x j c t
    exact ⟨g,(offered_iff a b e r _ _).mpr ⟨x,j,t,l⟩⟩
  obtain ⟨row,h,t⟩ := select_rows b.code (Used a e) a.names ranker pr _ (offered_test a b e active r.test) m ex
  exact ⟨row,fun c v => (offered_iff a b e r _ _).mp (h c v),t⟩

local notation "T₀" => R5WBlocks.pool R f M.toHeadData key cost

/-- Single-record inequalities only. The name is recovered from the raw table. -/
def Wins (Z : Fibre M.toHeadData K (O M.toHeadData)) (T : Table (Old V) Unit L (O M.toHeadData))
    (u : Num V → Old V) (chosen : Old V → Prop) (x : Old V) :=
  (T.member x ∧ ∃ j, T.key x < T.key (u j) ∧ T.size x < T.size (u j)) ∨
  (Z.member x ∧ ∃ y, chosen y ∧ Z.name y = Z.name x ∧ Z.key x < Z.key y ∧ Z.size x < Z.size y)

structure Laws (r : Reading a e) (Z : Fibre M.toHeadData K (O M.toHeadData))
    (T : Table (Old V) Unit L (O M.toHeadData)) (u : Num V → Old V) (chosen : Old V → Prop) : Prop where
  dom : ∀ c g, Shows a e r c g → Graph.OnDomain (part V) g (OldInduction.old M.toHeadData (r.len g))
  entry : ∀ c g, Shows a e r c g → ∀ i, smallLt M.toHeadData i (r.len g) →
    At M.toHeadData g i (r.kid g i) ∧ Wins Z T u chosen (r.kid g i)
  weak :
    let k := R5WRead.letter Z T Z.name (fun _ => false)
    ∀ c g, Shows a e r c g → ∀ i j, ¬ smallLt M.toHeadData j i → smallLt M.toHeadData j (r.len g) → k (r.kid g j) ≤ k (r.kid g i)
  split :
    let k := R5WRead.letter Z T Z.name (fun _ => false)
    ∀ c d g t, Shows a e r c g → Shows a e r d t → d < c → ∃ i, smallLt M.toHeadData i (r.len g) ∧
      (∀ j, smallLt M.toHeadData j i → smallLt M.toHeadData j (r.len g) ∧ smallLt M.toHeadData j (r.len t) ∧ k (r.kid g j) = k (r.kid t j)) ∧
      (smallLt M.toHeadData i (r.len t) → k (r.kid t i) < k (r.kid g i))

theorem assemble (src : R5WBranches.Source R D f)
    (cmp : R5WPool.Compares M.toHeadData R D f key)
    (oldF : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ f))
    (read : R5WKeys.Reads R P k)
    (prio : OnSquares M (fun x y => (R5WFreeze.rank R names p).rank x ≤ (R5WFreeze.rank R names p).rank y))
    (row : C → Old V) (len : C → Num V) (kid : C → Num V → Old V)
    (w : Test M.toHeadData (up {old} old) (fun z => ∃ c, Used a e c ∧ b.code c = z.1 ∧ row c = z.2))
    (dom : ∀ c, Used a e c → Graph.OnDomain (part V) (row c) (OldInduction.old M.toHeadData (len c)))
    (entry : ∀ c, Used a e c → ∀ i, smallLt M.toHeadData i (len c) →
      At M.toHeadData (row c) i (kid c i) ∧ Wins Z₀ T₀ u picked₀ (kid c i))
    (weak : let v := R5WRead.letter Z₀ T₀ (Z₀).name (fun _ => false)
      ∀ c, Used a e c → ∀ i j, ¬ smallLt M.toHeadData j i → smallLt M.toHeadData j (len c) →
        v (kid c j) ≤ v (kid c i))
    (split : let v := R5WRead.letter Z₀ T₀ (Z₀).name (fun _ => false)
      ∀ c d, Used a e c → Used a e d → d < c → ∃ i, smallLt M.toHeadData i (len c) ∧
        (∀ j, smallLt M.toHeadData j i → smallLt M.toHeadData j (len c) ∧ smallLt M.toHeadData j (len d) ∧
          v (kid c j) = v (kid d j)) ∧ (smallLt M.toHeadData i (len d) → v (kid d i) < v (kid c i))) :
    ∃ W : Blocks M.toHeadData Z₀ T₀ (Used a e) b.code, Payments W (Set.range u) picked₀ := by
  let H := M.toHeadData
  have inp := bare_inputs R names ad k p h J₀ adm prio (R5WKeys.localKey names read) (S₀).first
  obtain ⟨same,test,eq⟩ := same_test R names ad k p h J₀ adm (cost := cost) read prio cmp oldF
  have signed' (x) (m : (Z₀).member x) : (Z₀).name x ≠ ⊥ := by
    obtain ⟨t,z,_,child⟩ := m
    rw [signed (R5WKeys.bareMatch R names ad k p h J₀ adm) (R5WKeys.barePhysical R names) t z x child]
    exact WithBot.coe_ne_bot
  have valid (c) (m : Used a e c) (j) (l : smallLt H j (len c)) :
      (Z₀).name (kid c j) = ⊥ → (T₀).member (kid c j) := by
    intro tag
    exact ((entry c m j l).2.resolve_right (fun t => signed' _ t.1 tag)).1
  let B : Blocks H Z₀ T₀ (Used a e) b.code :=
    ⟨row,len,kid,(Z₀).name,inp.named.read,w,dom,
      fun c m j l => (entry c m j l).1,same,by
        intro s
        obtain ⟨g,q⟩ := (squares (M := M) (P := same) test).restrict s
        exact ⟨g,fun x y mx my => (q _ _).trans ((and_iff_right mx).trans (and_iff_right my))⟩,
      fun c d mc md j l t => eq _ _ (valid c mc j l) (valid d md j t),
      fun c m i j l => weak c m i j (by letI := numOrder H; exact not_lt_of_ge l),
      split⟩
  refine ⟨B,?_⟩
  intro c m j l
  rcases (entry c m j l).2 with ⟨v,i,q,t⟩|⟨v,q⟩
  · exact .inl ⟨closed_name R names ad k p h J₀ adm src v,v,_,⟨i,rfl⟩,q,t⟩
  exact .inr ⟨signed' _ v,v,rfl,q⟩

theorem decomposition (src : R5WBranches.Source R D f)
    (cmp : R5WPool.Compares M.toHeadData R D f key)
    (oldF : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ f))
    (read : R5WKeys.Reads R P k)
    (prio : OnSquares M (fun x y => (R5WFreeze.rank R names p).rank x ≤ (R5WFreeze.rank R names p).rank y))
    (active : ActiveTest Y) (law : Laws a e r Z₀ T₀ u picked₀) :
    ∃ W : Blocks M.toHeadData Z₀ T₀ (Used a e) b.code, Payments W (Set.range u) picked₀ := by
  have inp := bare_inputs R names ad k p h J₀ adm prio (R5WKeys.localKey names read) (S₀).first
  obtain ⟨row,v,w⟩ := canonical a b e r active (S₀).p inp.rank
  exact assemble names ad k p h J₀ adm a b e src cmp oldF read prio row (r.len ∘ row) (r.kid ∘ row) w
    (fun c m => law.dom _ _ (v c m)) (fun c m => law.entry _ _ (v c m))
    (fun c m => law.weak _ _ (v c m)) (fun c d mc md => law.split _ _ _ _ (v c mc) (v d md))
end
end R5WGoodPart
