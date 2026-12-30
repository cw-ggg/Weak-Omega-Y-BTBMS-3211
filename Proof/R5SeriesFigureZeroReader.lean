import R5SeriesFigureZeroTop

/-! 两侧各自的直接读取函数。加法的两个分量都变短，完整幂式按层进入指标。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Zero
open R5Translator (EqualRank)
open BTBMS (Forest)
variable {K k j i r : ℕ} {p q s : Data}

structure Side (α : Type) extends Reader α where
  parts : α → α × α
  roof : α → ℕ → Data
  rise : ℕ → α → Data → α
  un : ℕ → α → α
  equal : ∀ {K p q}, Form K p → Form K q → key p = key q → p = q
  ranked : ∀ {p q}, EqualRank p.1 p.2 → EqualRank q.1 q.2 → key p = key q → p = q
  outer : ∀ {K p}, Top K p → tier (key p) = K
  split : ∀ {K p q}, Short K p → Short K q → Fits p q →
    let y := key (add p q)
    parts y = (key p,key q) ∧ size (key p) < size y ∧ size (key q) < size y
  pack_eq : ∀ {K j p q}, Roof K j 0 p → Index K q → q.2 < p.2 →
    let y := key (pack j 0 p q)
    index y = j ∧ roof y j = p ∧ rise j y p = key q ∧ size y = j+size (key q)
  final_eq : ∀ {K j p q}, Roof K j 0 p → Index K q → q.2 < p.2 →
    let y := key (whole j p q)
    index y = j ∧ roof y j = p ∧ un j y = key q

namespace Side

def weak : Side (List ℕ) where
  toReader := Reader.weak
  parts := weakParts
  roof := roofY
  rise j s p := pullY j s p.1
  un := unY
  equal a b e := Prod.ext e ((a.short.1.equal b.short.1).mp e)
  ranked a b e := Prod.ext e ((a.identify b).mp e)
  outer a := a.tier.1
  split := by
    intro K p q a b d
    obtain ⟨_,_,e,f,_⟩ := sizes a b
    exact ⟨weak_parts a b d,e,f⟩
  pack_eq := by
    intro K j p q a b d
    obtain ⟨l,_,h,_,t,_,w,_⟩ := read_pack a b d
    exact ⟨l,h,t,w⟩
  final_eq := by
    intro K j p q a b d
    have g : Image K j p (whole j p q) := ⟨_,b,d,rfl⟩
    exact ⟨((g.window a).indices (g.spec a).1).1,roof_y a (g.window a).front,un_Y a b d⟩

def ordinary : Side Forest where
  toReader := Reader.ordinary
  parts := ordParts
  roof := roofB
  rise j x _ := pullB j 0 x
  un j x := pullB j 0 x
  equal a b e := Prod.ext ((a.short.1.equal b.short.1).mpr e) e
  ranked a b e := Prod.ext ((a.identify b).mpr e) e
  outer a := a.tier.2
  split := by
    intro K p q a b d
    obtain ⟨_,_,_,_,e,f⟩ := sizes a b
    rw [Nest.Floor.wide,Nest.Floor.wide] at e f
    exact ⟨ord_parts a b d,e,f⟩
  pack_eq := by
    intro K j p q a b d
    obtain ⟨_,l,_,h,_,t,_,w⟩ := read_pack a b d
    rw [Nest.Floor.wide,Nest.Floor.wide] at w
    exact ⟨l,h,t,w⟩
  final_eq := by
    intro K j p q a b d
    have g : Image K j p (whole j p q) := ⟨_,b,d,rfl⟩
    exact ⟨((g.window a).indices (g.spec a).1).2,roof_b a ((g.window a).before (g.spec a).1),pull_B a q⟩

end Side
end R5Series.Figure.Gate.Zero
