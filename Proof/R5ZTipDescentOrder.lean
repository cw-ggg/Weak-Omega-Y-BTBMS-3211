import R5ZTipDepth
import R5ZLiftAcrossOrderBook

namespace R5ZTipDescent
open R5Z.Cantor R5Z.Cantor.Queries
set_option maxHeartbeats 1800000
variable {X : Type} [LinearOrder X] {F : Face X} {N : Names X} {x y : X}

/-- 连续的源下标区间可以向右延长，目标下标可以有空档。 -/
theorem extend (n : ℕ) (k : ℕ → Option ℕ)
    (total : ∀ i < n, ∃ j, k i = some j)
    (inc : ∀ i j a b, i < j → k i = some a → k j = some b → a < b) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i < n, k i = some (f i) := by
  cases n with
  | zero => exact ⟨id,strictMono_id,by simp⟩
  | succ n =>
    obtain ⟨b,e⟩ := total n (by omega)
    let f := fun i => if i < n+1 then (k i).getD 0 else b + (i-n)
    have agree : ∀ i < n+1, k i = some (f i) := by
      intro i h
      obtain ⟨a,g⟩ := total i h
      unfold f; rw [if_pos h,g]; rfl
    refine ⟨f,?_,agree⟩
    intro i j lt
    by_cases r : j < n+1
    · exact inc _ _ _ _ lt (agree i (by omega)) (agree j r)
    have t : f j = b + (j-n) := if_neg r
    rw [t]
    by_cases l : i < n+1
    · have m : f i ≤ b := by
        rcases (show i ≤ n by omega).eq_or_lt with rfl|p
        · exact (Option.some.inj ((agree i l).symm.trans e)).le
        exact (inc _ _ _ _ p (agree i l) e).le
      omega
    rw [show f i = b + (i-n) from if_neg l]
    omega

def change (F : Face X) (f : ℕ → ℕ) (z : X) := (F.c.index z).map (F.c.tag ∘ f)

variable (a : F.Model N) (wf : WellFounded ((· < ·) : {x // F.Fin x} → {x // F.Fin x} → Prop))
include a

theorem change_tag (f : ℕ → ℕ) (i : ℕ) : change F f (F.c.tag i) = some (F.c.tag (f i)) := by
  rw [change,a.ready.index]; rfl

theorem change_on {f : ℕ → ℕ} (s : StrictMono f) {l : List X} (v : Tagged F.c l) :
    On N N (change F f) l := by
  constructor
  · intro z m
    obtain ⟨i,rfl⟩ := v _ m
    refine ⟨?_,_,change_tag a f i,?_⟩ <;> rw [Fixed,a.ready.tag,Small.epsilon]
  intro z m t n lt r u p q
  obtain ⟨i,rfl⟩ := v _ m
  obtain ⟨j,rfl⟩ := v _ n
  rw [change_tag a] at p q
  rw [← Option.some.inj p,← Option.some.inj q,a.ready.tag,a.ready.tag]
  rw [a.ready.tag,a.ready.tag,Small.increase.lt_iff_lt] at lt
  exact Small.increase (s lt)

theorem changed {f : ℕ → ℕ} (s : StrictMono f) (v : F.Fin x)
    (e : F.rename (change F f) x = some y) : F.Fin y := by
  obtain ⟨r,p⟩ := a.law.forward v.1 (change_on a s v.2) e
  refine ⟨r,?_⟩
  intro z m
  obtain ⟨w,i,h⟩ := Table.memberRight (Table.map_iff.mp p) m
  obtain ⟨j,rfl⟩ := v.2 _ i
  exact ⟨_,Option.some.inj (h.symm.trans (change_tag a f j))⟩

include wf

/-- 本侧严格自嵌入不可能把某个实头严格下移。 -/
theorem inflation {f : ℕ → ℕ} (s : StrictMono f) (v : F.Fin x)
    (e : F.rename (change F f) x = some y) : x ≤ y := by
  suffices h : ∀ z : {x // F.Fin x}, ∀ u, F.rename (change F f) z.val = some u → z.val ≤ u from
    h ⟨x,v⟩ y e
  intro z
  induction z using wf.induction with
  | h z ih =>
    intro u g
    have j := changed a s z.property g
    obtain ⟨t,q,_⟩ := a.law.run _ j.1 _ (change_on a s j.2)
    apply le_of_not_gt
    intro lt
    have k := a.law.strict _ _ j.1 z.property.1 lt _ (change_on a s
      (List.forall_mem_append.mpr ⟨j.2,z.property.2⟩)) _ _ q g
    exact k.not_ge (ih ⟨u,j⟩ lt _ q)

/-- 一枚实际头只用到整段编号的一部分。延长的是整段的换名。 -/
theorem stretch {n : ℕ} {k : ℕ → Option ℕ} {g : X → Option X}
    (total : ∀ i < n, ∃ j, k i = some j)
    (inc : ∀ i j p q, i < j → k i = some p → k j = some q → p < q)
    (agree : ∀ i < n, g (F.c.tag i) = (k i).map F.c.tag)
    (r : F.real x) (m : ∀ z ∈ F.q.support x, ∃ i < n, z = F.c.tag i)
    (e : F.rename g x = some y) : x ≤ y := by
  obtain ⟨f,s,l⟩ := extend n k total inc
  have v : F.Fin x := ⟨r,fun z j => by obtain ⟨i,_,p⟩ := m z j; exact ⟨i,p⟩⟩
  have eq : ∀ z ∈ F.q.support x, change F f z = g z := by
    intro z j
    obtain ⟨i,h,rfl⟩ := m z j
    rw [change_tag a,agree _ h,l _ h,Option.map_some]
  obtain ⟨u,t,_⟩ := a.law.run _ r _ (change_on a s v.2)
  have p := a.law.compose _ r _ (On.identical (a.law.valid _ r).fixed) _
    (a.law.identity _ r some (fun _ _ => rfl)) _ (change_on a s v.2) _ t g eq
  obtain rfl := Option.some.inj (e.symm.trans p)
  exact inflation a wf s v t

end R5ZTipDescent
