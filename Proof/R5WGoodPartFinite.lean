import R5WGoodPartLeast
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WGoodPart
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WChanges R5WChart Classical
open HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : Nat} {D : R5WCode.Decoder n} [LinearOrder A] [LinearOrder C] [LinearOrder B]
  {P : R5WKeys.Parts H A B} {F : Alphabet A C} {Y : Rows H}
  {x y : X → Old V} {i j k : X → Num V}
  (a : Audit R D P F Y) (b : Letters P F) (e : Fin (n+1))

open R5WLogic R5WLogic.Packet

variable {M : Thin.Model true (n+1) V}

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem finite_bound (M : Thin.Model true (n+1) V) (names : BareRun.Named M.toHeadData) (u : Old V) :
    ∃ s : Old V, ∀ g : Old V, ∀ k : Num V, Graph.OnDomain (part V) g (OldInduction.old M.toHeadData k) →
      (∀ x y, Graph.Entry (part V) g x y → Mem (part V) y u) → Mem (part V) g s := by
  let H := M.toHeadData
  obtain ⟨_,D,_,_,_,_⟩ := first_layer M
  obtain ⟨_,_,_,big⟩ := D.truth (top D)
  rw [D.head] at big
  obtain ⟨δ,_,_,mu,_,r,_⟩ := reflection M names D big u
  refine ⟨⟨_,level_old D δ⟩,fun g k dom val => ?_⟩
  apply valuation H r.tr r.omega r.room r.small (v := g.val)
  refine (r.small.1 _).mpr ⟨k.val,(Val.finite_iff H _).mpr k.property,(Image.onDomain_part H _ _).mp dom,?_⟩
  intro x y f
  have p := Image.old_coords H g f
  exact r.tr _ mu _ (val _ _ ((Image.entry_part H g ⟨x,p.1⟩ ⟨y,p.2⟩).mpr f))

theorem anti (z : Y.Occ) : Antitone (a.tails z e) := by
  intro i j l
  have q : rawAt a e z.val.1 z.val.2 j ≤ rawAt a e z.val.1 z.val.2 i :=
    (a.read z).anti ((R5WBlocks.shift_strict R _).monotone l)
  rcases q.eq_or_lt with h|h
  · exact (congrArg (F.extract (n-e.val)) h).le
  by_cases p : F.lo (n-e.val) ≤ rawAt a e z.val.1 z.val.2 i
  · exact (F.extract_lt _ h p (upper a e z i)).le
  change F.extract _ (rawAt a e z.val.1 z.val.2 j) ≤ _
  rw [Alphabet.extract,if_neg (fun u => p (u.trans q))]
  exact bot_le

theorem live_iff (z : Y.Occ) (j : Num V) :
    a.tails z e j ≠ ⊥ ↔ F.lo (n-e.val) ≤ rawAt a e z.val.1 z.val.2 j := by
  change F.extract (n-e.val) (rawAt a e z.val.1 z.val.2 j) ≠ ⊥ ↔ _
  unfold Alphabet.extract
  split
  · rename_i h
    obtain ⟨c,q⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h))
    rw [← q, WithBot.map_coe]
    exact iff_of_true (WithBot.coe_ne_bot) (q.symm ▸ h)
  simp_all

theorem length_exists (z : Y.Occ) : ∃ k, ∀ j, a.tails z e j ≠ ⊥ ↔ j < k := by
  have p := present a e (Γ := {nat}) (x := fun _ => z.val.1) (Term.const H (.old z.val.1.property))
    (Eval.constant H z.val.2) (Eval.number H (a := id) (.inl rfl))
  let s := size R D H z.val.1 (R.S z.val.2)
  have l : ¬ F.lo (n-e.val) ≤ rawAt a e z.val.1 z.val.2 s := by
    rw [rawAt,form,if_neg (show ¬ place a e z.val.1 z.val.2 s < s from (R5WBlocks.shift_ge R _ s).not_gt)]
    exact WithBot.not_coe_le_bot _
  obtain ⟨k,t,q⟩ := leastNum H p.neg.forget ⟨s,l⟩
  refine ⟨k,fun j => ⟨fun r => lt_of_not_ge fun m => t ((live_iff a e z k).mp ?_),
    fun r => (live_iff a e z j).mpr (not_not.mp (q _ ((R5WKeys.num_order a.names _ _ R.less).mpr r)))⟩⟩
  exact ne_bot_of_gt ((bot_lt_iff_ne_bot.mpr r).trans_le (anti a e z m))

def length (z : Y.Occ) := (length_exists a e z).choose

theorem domain (z : Y.Occ) : Graph.OnDomain (part V) (code a b e z) (OldInduction.old H (length a e z)) := by
  obtain ⟨clean,atC⟩ := exact_code a b e z
  have len (i) : a.tails z e i ≠ ⊥ ↔ smallLt H i (length a e z) :=
    ((length_exists a e z).choose_spec i).trans (R5WKeys.num_order a.names _ _ R.less).symm
  constructor
  · intro v m
    obtain ⟨x,y,mx,p⟩ := clean v m
    obtain ⟨i,rfl⟩ := NatPlus.numbers H _ mx
    obtain ⟨c,eq,rfl⟩ := (atC i y).mp ⟨_,m,p⟩
    exact ⟨OldInduction.old H i,_,(len i).mp (by rw [eq]; exact WithBot.coe_ne_bot),p⟩
  intro x m
  obtain ⟨i,rfl,l⟩ := NameCode.pos_mem H _ m
  obtain ⟨c,eq⟩ := WithBot.ne_bot_iff_exists.mp ((len i).mpr l)
  refine ⟨_,(atC i _).mpr ⟨c,eq.symm,rfl⟩,fun y h => ?_⟩
  obtain ⟨v,f,rfl⟩ := (atC i y).mp h
  rw [WithBot.coe_eq_coe.mp (f.symm.trans eq.symm)]

/-- Restrict the alphabet to letters which actually occur. -/
def Used (c : C) := ∃ z : Y.Occ, ∃ j, a.tails z e j = ↑c

def SmallLetters := ∀ c, Used a e c → ∃ s : Old V, ∀ d, Used a e d → d ≤ c → Mem (part V) (b.code d) s

variable {Y' : Rows M.toHeadData} {P' : R5WKeys.Parts M.toHeadData A B}
  (a' : Audit R D P' F Y') (b' : Letters P' F)

theorem bounds (sm : SmallLetters a' b' e) (z : Y'.Occ) :
    ∃ s : Old V, ∀ w : Y'.Occ, ¬ Diff (a'.tails z e) (a'.tails w e) → Mem (part V) (code a' b' e w) s := by
  have q : ∃ u : Old V, ∀ d, Used a' e d → ↑d ≤ a'.tails z e R.zero → Mem (part V) (b'.code d) u := by
    cases p : a'.tails z e R.zero using WithBot.recBotCoe with
    | bot => exact ⟨NatPlus.wObj M.toHeadData,fun _ _ l => (WithBot.not_coe_le_bot _ l).elim⟩
    | coe c =>
      obtain ⟨u,r⟩ := sm c ⟨z,_,p⟩
      exact ⟨u,fun d h l => r d h (WithBot.coe_le_coe.mp l)⟩
  obtain ⟨u,mu⟩ := q
  obtain ⟨s,r⟩ := finite_bound M a'.names u
  refine ⟨s,fun w l => r _ _ (domain a' b' e w) ?_⟩
  intro x y t
  obtain ⟨i,rfl,_⟩ := NameCode.pos_mem M.toHeadData _ ((domain a' b' e w).domain t)
  obtain ⟨d,f,rfl⟩ := ((exact_code a' b' e w).2 i y).mp t
  refine mu d ⟨w,_,f⟩ ?_
  rw [← f]
  exact (anti a' e w (R5WBlocks.zero_le R _)).trans (le_of_not_gt fun h =>
    l ⟨R.zero,fun j hj => ((R5WBlocks.zero_le R j).not_gt hj).elim,h⟩)
end
end R5WGoodPart
