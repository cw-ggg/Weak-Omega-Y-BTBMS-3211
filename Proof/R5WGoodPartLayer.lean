import R5WGoodPartExpose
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

open R5WBranches (Reply numeral head)

/-- The physical address of a numerical ticket or of a positively signed packet. -/
def Carries (H : HeadData V) (v : Num V) (x : Old V) :=
  x = numeral H v ∨ ∃ a r g, pack H a r v g = x

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem address_unique {H : HeadData V} {v w : Num V} {x : Old V}
    (a : Carries H v x) (b : Carries H w x) : v = w := by
  rcases a with rfl|⟨_,_,_,rfl⟩ <;> rcases b with e|⟨_,_,_,e⟩
  · exact OldInduction.old_inj H e
  · exact (pack_ne e).elim
  · exact (pack_ne e).elim
  exact (pack_unique e.symm).2.2.1

theorem beyond {v w q : Num V} (reply : Reply R (head R w) q)
    (low : q < R5WBranches.base R w) : ¬ Step R v w := by
  intro st
  have e := reply_unique R reply st.2.2.2.2
  exact low.not_ge ((same_step st).2.symm.le.trans ((R5WBranches.base_le R _ _).trans_eq e.symm))

theorem not_child {H : HeadData V} {w q : Num V} {x : Old V} (address : Carries H w x)
    (reply : Reply R (head R w) q) (low : q < R5WBranches.base R w) :
    ∀ a y, ¬Child R H a y x := by
  rintro a y ⟨v,z,t,⟨_,_,rfl⟩|⟨_,_,_,rfl⟩⟩
  · obtain rfl := address_unique address (show Carries H z _ from .inl rfl)
    exact beyond R reply low t
  obtain rfl := address_unique address (show Carries H z _ from .inr ⟨_,_,_,rfl⟩)
  exact beyond R reply low t

theorem not_closed {H : HeadData V} (src : R5WBranches.Source R D f)
    {w q : Num V} {x : Old V} (address : Carries H w x) (reply : Reply R (head R w) q) :
    ¬ R5WBlocks.member H R f x := by
  rintro ⟨i,z,e,occ,rfl⟩
  obtain rfl := address_unique address (show Carries H z _ from .inl rfl)
  have root := R5WBranches.root R (src.marked i).2.1 (src.inspect i) e occ
  exact R5WBranches.none_of_closed R (src.marked i).2.1.1 root.bound root.closed _ reply

local notation "T₀" => R5WBlocks.pool R f M.toHeadData key cost

omit [LinearOrder L] in
theorem outside (src : R5WBranches.Source R D f) {x : Old V} {w q : Num V}
    (addr : Carries M.toHeadData w x) (reply : Reply R (head R w) q) (low : q < R5WBranches.base R w) :
    ¬(T₀).member x ∧ ¬(Z₀).member x := by
  refine ⟨not_closed R src addr reply,?_⟩
  rintro ⟨a,y,_,child⟩
  exact not_child R addr reply low a y child

/-- Neither branch of `Payments` can use a literal nested root with
an outgoing reply to a parent preceding its layer. This is independent
of the choice of log, issuing name, and paying mother. -/
theorem no_literal (src : R5WBranches.Source R D f)
    {use : C → Prop} {enc : C → Old V} {c : C} (W : Blocks M.toHeadData Z₀ T₀ use enc)
    (pay : Payments W (Set.range u) picked₀) (used : use c) {i : Num V}
    (hi : smallLt M.toHeadData i (W.len c)) {w q : Num V} (reply : Reply R (head R w) q)
    (low : q < R5WBranches.base R w) : ¬ Carries M.toHeadData w (W.kid c i) := by
  intro addr
  obtain ⟨a,b⟩ := outside R names ad k p h J₀ adm (key := key) (cost := cost) src addr reply low
  exact (pay c used i hi).elim (fun t => a t.2.1) (fun t => b t.2.1)

variable {R} {Y : Rows M.toHeadData} (a : R5WPrices.Audit R D P F Y) (e : Fin (n+1))

def position (z : Y.Occ) (j : Num V) := R5WPrices.index R D M.toHeadData z.val.1 (R.S z.val.2)
  (place a e z.val.1 z.val.2 j)

theorem position_spec (z : Y.Occ) {j : Num V} {c : C} (hit : a.tails z e j = ↑c) :
    let i := position a e z j
    i < R.S z.val.2 ∧ keep R D (col R M.toHeadData z.val.1) (R.S z.val.2) i ∧
    F.strip (n-e.val) (P.height z.val.1 i) = c := by
  let s := place a e z.val.1 z.val.2 j
  have present := (live_iff a e z j).mp (hit ▸ WithBot.coe_ne_bot)
  change F.lo (n-e.val) ≤ normal R D M.toHeadData P.height z.val.1 (R.S z.val.2) s at present
  have l : s < size R D M.toHeadData z.val.1 (R.S z.val.2) := by
    by_contra q
    rw [form,if_neg q] at present
    exact WithBot.not_coe_le_bot _ present
  have p := (R5WPrices.pos R D l).choose_spec
  have win : F.extract (n-e.val) (normal R D M.toHeadData P.height z.val.1 (R.S z.val.2) s) = ↑c := hit
  rw [Alphabet.extract,if_pos present,form,if_pos l,WithBot.map_coe] at win
  unfold R5WPrices.size at l
  refine ⟨?_,?_,WithBot.coe_eq_coe.mp win⟩
  · unfold position R5WPrices.index; rw [dif_pos l];exact p.1
  unfold position R5WPrices.index; rw [dif_pos l];exact p.2.1

variable (R) (src : R5WBranches.Source R D f) (pool : ∀ i, R5WBlocks.member M.toHeadData R f (u i))
include src pool in
theorem physical_layer (au : R5WPrices.Audit R D P F Y₀) (z : (Y₀).Occ)
    {j : Num V} {c : C} (hit : au.tails z e j = ↑c) :
    let i := position au e z j
    ∃ m, R5WBranches.Seen R (f m) (R.S (baseAt R M.toHeadData z.val.1))
      (val R (col R M.toHeadData z.val.1) i) := by
  intro i
  have run := (execute M S₀).choose_spec.1
  have pick := sender R names ad k p h J₀ adm z
  have matchF := R5WKeys.bareMatch R names ad k p h J₀ adm
  have ph := R5WKeys.barePhysical R names
  have mem := R5WChanges.present run pick
  obtain ⟨w,g,load⟩ := R5WTerminal.loaded matchF ph mem
  obtain ⟨l,m,t⟩ := layer_of matchF ph run src pool mem load
  have u := ((trim_iff (rows R names) S₀ g₀ _ _).mp z.property).2.2
  have v : z.val.2 < R5WKeys.lengthAt R M.toHeadData z.val.1 := (R5WKeys.num_order names _ _ R.less).mp u
  have bound : i < R5WKeys.lengthAt R M.toHeadData z.val.1 :=
    (position_spec au e z hit).1.trans_le ((R5WBlocks.next R).mpr v)
  rw [R5WKeys.lengthAt,address_eq R load] at bound
  rw [baseAt,col,address_eq R load]
  exact ⟨m,R5WBranches.descend R (src.inspect m) t l bound⟩

/- Specialization at the physical height behind one surviving R₁ letter.
A bare first head and an inherited second parent cannot be re-enrolled
at the same physical address. -/
omit [LinearOrder L] in
include src pool in
theorem inherited (au : R5WPrices.Audit R D P F Y₀) (z : (Y₀).Occ)
    {j : Num V} {c : C} (hit : au.tails z e j = ↑c)
    {q : Num V} {t : O M.toHeadData} (slot : R5WFreeze.Slot R M.toHeadData z.val.1 q t) :
    let b := R.S (baseAt R M.toHeadData z.val.1)
    let y := val R (col R M.toHeadData z.val.1) (position au e z j)
    (∃ m, R5WBranches.Seen R (f m) b y) ∧ ∀ w, R5WBranches.base R w = b → R5WBranches.word R w = y →
      R.right (get R (head R w) R.zero) = R.zero → R5WHistory.Parent R (head R w) R.one q →
      ∀ x, Carries M.toHeadData w x → ¬ (T₀).member x ∧ ¬ (Z₀).member x := by
  intro b y
  refine ⟨physical_layer R names ad k p h J₀ adm e src pool au z hit,?_⟩
  intro w s _ bare par x addr
  have l : q < baseAt R M.toHeadData z.val.1 := by
    obtain ⟨_,_,load,atQ⟩ := slot
    rw [baseAt,address_eq R load]
    exact (load.1 _ _ atQ).1
  exact outside R names ad k p h J₀ adm src addr (.inl ⟨bare,par⟩)
    (s.symm ▸ ((R5WBlocks.lt_next R).mpr l.le : q < b))
end
end R5WGoodPart
