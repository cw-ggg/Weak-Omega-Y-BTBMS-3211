import R5WFreezeLow
import OneYTruth.Gap.EarlyHead

/-! 一个含请求图的旧构造层同时界住其所有记录的冻结名。
    初始记录为纯数，唯一的名为零，单独处理。 -/
set_option autoImplicit false
namespace R5HighPay
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open HullTriangle HeadClock R5WDescent
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {b x y z : Old V}

def Stored (s : Slots H) : Prop := ∀ x j a, s.atSlot x j a → a = zero H ∨
    ∀ b, Head.Trans (part V) b → Mem (part V) x b → Mem (part V) (obj H a) b

theorem snd_mem (h : Head.Trans (part V) b) (m : Mem (part V) z b)
    (p : Graph.Pair (part V) z x y) : Mem (part V) y b := by
  obtain ⟨t,u,v⟩ := p.coords.mpr (.inr (rfl : y = y))
  exact h t (h z m t u) _ v

theorem value_mem (h : Head.Trans (part V) b) (m : Mem (part V) z b)
    (p : Graph.Entry (part V) z x y) : Mem (part V) y b := by
  obtain ⟨t,u,v⟩ := p
  exact snd_mem h (h _ m _ u) v

theorem stored [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
    (names : BareRun.Named H) : Stored (R5WFreeze.slots R names) := by
  rintro x j a ⟨i,g,load,entry⟩
  rcases load.2 with ⟨_,k,_,rfl⟩|⟨p,r,rfl⟩
  · exact .inl (R5WFreeze.one_entry.mp entry).2
  right
  intro b h m
  have m₁ := snd_mem h m (NameCode.pair_spec H _ _)
  have m₂ := snd_mem h m₁ (NameCode.pair_spec H _ _)
  have m₃ := snd_mem h m₂ (NameCode.pair_spec H _ _)
  exact value_mem h m₃ entry

/-- 不要求额外的算术谓词、无枚举性或薄模型。一个旧图只用一次可构造性。 -/
theorem issue (vl : Constructible Truth.checks (part V)) {s : Slots H} (st : Stored s)
    {d : Num V → Old V} {g : Old V} (rep : Represents H g d) (u : O H) :
    ∃ a, Issued H a g ∧ zero H < a ∧ u < a ∧ ∀ n j t, s.atSlot (d n) j t → t < a := by
  obtain ⟨c,f,b,r,m⟩ := vl g
  rw [Truth.local_exact] at r
  obtain ⟨v,t,row⟩ := r.2.2.2.2
  let i := asOrd H c r.1
  have run : HullCatalog.Run H i b v t := ⟨c,f,b,r,row⟩
  have tr : Head.Trans (part V) b := by
    obtain ⟨L,D⟩ := PacketTower.family H (HullCatalog.transfer H r)
    have e := ((HullCatalog.window H).record _ _ _ _ _).mp row
    have l := D.trans H _ (D.run.2.2.2.1 _ _ _ _ e).1
    rw [← D.unique e] at l
    exact fun x p y q => l x.val p y.val q
  obtain ⟨k,hk⟩ := HullCatalog.all_covered H vl g
  have high := (combine_lo k (max (zero H) (max u i))).2
  obtain ⟨pos,l⟩ := max_lt_iff.mp high
  obtain ⟨large,above⟩ := max_lt_iff.mp l
  refine ⟨_,⟨k,_,hk,rfl⟩,pos,large,?_⟩
  intro n j a h
  rcases st _ _ _ h with rfl|inside
  · exact pos
  exact (early_bound H run (inside _ tr (value_mem tr m ((rep.2 n _).mpr rfl)))).trans above

#print axioms stored
#print axioms issue
end R5HighPay
