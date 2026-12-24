import R5WJoin
import R5WSmallLettersSlot

/-! 只在原有 Extra 位加入标准正确的数码检查，不改请求、选中位或字母编码。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5WSmallLetters
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WInternal R5WFreeze R5WChanges R5WJoin R5WGoodPart
open HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals R5WKeys
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {n : ℕ} {D : R5WCode.Decoder n} {Q : R5WHistory.Extra n}
  {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}

local notation "H₀" => M.toHeadData

theorem inspect (X : Request M R D Q A₀) (test : ∀ i, Check R n (X.d i))
    (z : X.rows.Occ) (i : Num V) (l : i < lengthAt R H₀ z.val.1) :
    Witness R n (baseAt R H₀ z.val.1) (rise R (address R H₀ z.val.1) i) := by
  have run := (execute M X.pre).choose_spec.1
  have pick := sender R X.names X.ad X.k X.p X.h X.F X.adm z
  have mat := bareMatch R X.names X.ad X.k X.p X.h X.F X.adm
  have ph := barePhysical R X.names
  have mem := R5WChanges.present run pick
  obtain ⟨w,g,load⟩ := R5WTerminal.loaded mat ph mem
  obtain ⟨u,m,s,ls,att⟩ := layer_of mat ph run X.src X.pool mem load
  have lt : phys R w < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ u
  have atW : get R s (phys R w) = R5WBranches.head R w := att.2.2 _ u
  obtain ⟨j,jl,e⟩ := ls
  have v := test m j jl
  simp only [e,R.left_pair,R.right_pair] at v
  rw [lengthAt,address_eq R load] at l
  have q := v _ lt (R5WBranches.base_le R _ _).not_gt i (by rw [atW];exact l)
  rw [atW] at q
  rw [baseAt,address_eq R load]
  exact q

theorem bound_of_check (X : Request M R D Q A₀) (test : ∀ i, Check R n (X.d i))
    (b : Letters X.P X.trim.alpha) (e : Fin (n+1)) : SmallLetters X.audit b e := by
  refine slot_bound e X.sound X.names X.top X.trim X.audit b
    (selectedPhysical R X.names X.ad X.k X.p X.h X.F X.adm X.src X.pool X.cert X.profile)
    ?_ (inspect X test)
  intro z
  have m := (R5WChart.trim_iff (R5WFreeze.rows R X.names) X.pre (execute M X.pre).choose _ _).mp z.property
  exact (num_order X.names _ _ R.less).mp m.2.2

abbrev checks (n : Nat) (Q : R5WHistory.Extra n := R5WSiblings.unitCheck n) := (extra n).and Q

variable (X : Request M R D (checks n Q) A₀)

theorem tested (i : Num V) : Check R n (X.d i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := R5WTapes.project (X.history.finalCheck i)
  exact h

theorem bound (b : Letters X.P X.trim.alpha) (e : Fin (n+1)) : SmallLetters X.audit b e :=
  bound_of_check X (tested X) b e

theorem slot (e : Fin (n+1)) (h : X.Least e ∨ X.Decomposition e) : X.Slot e :=
  h.imp_left fun l => ⟨bound X X.letters e,l⟩

theorem first (early : X.Early) (slots : ∀ e, X.Least e ∨ X.Decomposition e) : X.First :=
  ⟨early,fun e => slot X e (slots e)⟩

/-- 仍可在同一个请求上任意选一种合法字母码。 -/
def Remaining := ∃ b : Letters X.P X.trim.alpha,
  let Y := { X with letters := b }
  ∃ early : Y.Early, ∃ slots : ∀ e, Y.Least e ∨ Y.Decomposition e,
    Y.Late (Y.priced (first Y early slots)).some

theorem inputs (r : Remaining X) : X.Inputs := by
  obtain ⟨b,early,slots,late⟩ := r
  exact ⟨b,first { X with letters := b } early slots,late⟩

def Local (D : R5WCode.Decoder n) (Q : R5WHistory.Extra n) :=
  ∀ {U : Type} (V : ℕ → U → U → Prop) (M : Thin.Model true (n+1) V),
    letI := numOrder M.toHeadData
    ∀ [Zero (Num V)] (R : RawModel (Tests V)) (X : Request M R D (checks n Q) R.toRaw), Remaining X

/-- 条件式。解码器和附加数码检查均先于模型选定。 -/
theorem cofinal (data : ∀ b, ∃ n, b ≤ n ∧ ∃ Q : R5WHistory.Extra n,
    Local (program n (checks n Q)) Q) : Nonempty (R5Local.belowF ≃r Before) := by
  apply R5WJoin.cofinal_inputs
  intro b
  obtain ⟨n,l,Q,h⟩ := data b
  refine ⟨n,l,checks n Q,?_⟩
  intro U V M _ R X
  letI := numOrder M.toHeadData
  exact inputs X (h V M R X)
end
end R5WSmallLetters
