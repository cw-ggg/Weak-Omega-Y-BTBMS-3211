import R5ZRaiseSelfY
import R5ZCoverY
import R5ZCantorLiftFrontierStep

/-! Weak-side promotion on a table that leaves every original index in place. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZFrontGate
open R5Z R5Z.Cantor R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZRaiseJointY
open R5Z.Cantor.Codec (words words_ok)
open R5Z.Letter (Word Blocks)
variable {b c : Books} {t : Tree} {x f : Word} {n : ℕ}

theorem assign_more {u : ChargeLabel.Layer} (e : Extension b c) (a : Named.Assigned words b t u) :
    ∃ v, Named.Assigned words c t v := by
  induction a with
  | tail p =>
    obtain ⟨_,h⟩ := Table.accepts_iff.mpr (fun _ m => e.old (Table.accepts_iff.mp ⟨_,p⟩ _ m))
    exact ⟨_,.tail h⟩
  | node h _ _ left right =>
    obtain ⟨_,l⟩ := left
    obtain ⟨_,r⟩ := right
    have k := e.high (List.mem_of_getElem? ((Table.lookup e.src.high).mp h))
    exact ⟨_,.node ((Table.lookup e.dst.high).mpr (List.getElem?_idxOf k)) l r⟩

theorem charge_more (e : Extension b c) (p : Charged b t x) : ∃ y, Charged c t y := by
  obtain ⟨_,_,a,v,_⟩ := p.data
  obtain ⟨u,k⟩ := assign_more e a.1
  have m : Named.Matched words Y c t u := ⟨k,a.2⟩
  have h := (e.dst.ordered m).mp ((e.src.ordered a).mpr v)
  obtain ⟨z,w,r,_⟩ := words_ok.place h le_rfl
  exact ⟨_,Named.recover words_ok m h e.dst.old e.dst.high le_rfl w,_,z,m,h,rfl,r⟩

theorem mount_more (a : RealHead f) (e : Extension (book f) c) : ∃ bs, Raised c f bs := by
  obtain ⟨_,_,p⟩ := batch (input a.1)
  have aux {ts : List Tree} {xs : Blocks} (q : List.Forall₂ (Charged (book f)) ts xs) :
      ∃ ys, List.Forall₂ (Charged c) ts ys := by
    induction q with
    | nil => exact ⟨[],.nil⟩
    | cons h _ ih =>
      obtain ⟨_,k⟩ := charge_more e h
      obtain ⟨_,l⟩ := ih
      exact ⟨_,.cons k l⟩
  obtain ⟨_,r⟩ := aux p
  obtain ⟨_,_,z⟩ := mount a e r
  exact ⟨_,z⟩
abbrev old (n : ℕ) := (R5ZRaiseImageY.common n).old

def table (n : ℕ) (f : Word) : Books := ⟨(book f).high,old n⟩

theorem old_mono {m : ℕ} (l : m ≤ n) : old m ⊆ old n := by
  intro _ h
  obtain ⟨i,k,rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr ((List.mem_range.mp k).trans_le l),rfl⟩

theorem old_sub (a : RealHead f) : (book f).old ⊆ supportLeaves f := by
  obtain ⟨_,_,q,k,l⟩ := R5ZCoverY.real a
  obtain ⟨_,⟨_,_,_,r,_,s⟩,_⟩ := R5ZCoverY.inverse q k
  obtain rfl := Option.some.inj (l.symm.trans r)
  exact fun _ m => (s _).mpr (.inl m)

theorem padded (a : RealHead f) (p : supportLeaves f ⊆ old n) : Extension (book f) (table n f) := by
  have o := (extensions a.1 a.1).1.src
  exact ⟨o,⟨words_ok,Named.words_order,R5ZRaiseImageY.validity n,o.high⟩,
    fun _ m => p (old_sub a m),List.Subset.refl _⟩

theorem old_slot {i : ℕ} (l : i < n) : Table.number (old n) (words.tag i) = some i := by
  apply (Table.lookup (R5ZRaiseImageY.validity n).order).mpr
  simp [R5ZRaiseImageY.common,List.getElem?_map,List.getElem?_range l]

theorem low_slot {i j : ℕ} (a : RealHead f) (p : supportLeaves f ⊆ old n)
    (e : (book f).old[i]? = some (words.tag j)) :
    relabel (book f) (table n f) (words.tag i) = some (words.tag j) := by
  have q := padded a p
  obtain ⟨l,m,h⟩ := List.mem_map.mp (p (old_sub a (List.mem_of_getElem? e)))
  obtain rfl := words_ok.tag_inj h
  exact TaggedMap.exec ⟨_,_,rfl,rfl,q.low ((Table.lookup q.src.old.order).mpr e)
    (old_slot (List.mem_range.mp m))⟩

theorem high_slot {i : ℕ} (a : RealHead f) (p : supportLeaves f ⊆ old n)
    (e : (book f).high[i]? = some x) :
    relabel (book f) (table n f) (words.tag ((book f).old.length+i)) = some (words.tag (n+i)) := by
  have q := padded a p
  have r := (Table.lookup q.src.high).mpr e
  refine TaggedMap.exec ⟨_,_,rfl,rfl,?_⟩
  simpa only [table,old,R5ZRaiseImageY.common,List.length_map,List.length_range] using q.top r r
end R5ZFrontGate
