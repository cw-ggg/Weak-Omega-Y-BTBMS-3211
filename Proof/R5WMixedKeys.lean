import R5WMixed

/-! One order on residual words for every site bounded by any chosen source.
The same order works for all selected mothers and for non-direct tickets. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5WMixed
open R5WCode R5WInternal R5WBlocks R5WPool R5WBranches OneY.PairPTO.ACA Classical
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WSeed R5WDescent R4Forest
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {m : Nat} {D : Decoder m} {d : Num V → Num V} {u : Num V → Old V}
  [LinearOrder K] {k : Old V → K} {z j : Num V}

def Fits (d : Num V → Num V) (z : Num V) := ∃ i, word R z ≤ d i ∧ base R z ≤ d i ∧ col R z < len R (word R z)

def Orders (H : HeadData V) (D : Decoder m) (d : Num V → Num V) (k : Old V → K) :=
  ∀ x y, Fits R d x → Fits R d y → (k (numeral H x) < k (numeral H y) ↔ Before R D (loc R x) (loc R y))

theorem located (s : Source R D d) (w : InPool R d z) (l : j < len R (word R z)) :
    Fits R d (replace R z j) := by
  obtain ⟨i,e,o⟩ := w
  have a := root R (s.marked i).2.1 (s.inspect i) e o
  refine ⟨i,?_⟩
  simp only [R5WBranches.word,R5WBranches.base,col,(a.move _ l).2.1,layer,bottom,site,R.left_pair,R.right_pair]
  exact ⟨a.bound,a.low,l⟩

theorem ticket (s : Source R D d) (w : ∀ i, member H R d (u i)) {x : Old V}
    (a : Ticket R H u x) : ∃ t, x = numeral H t ∧ Fits R d t := by
  obtain ⟨i,y,j,e,_,l,_,rfl⟩ := a
  exact ⟨_,rfl,located R s ((inPool_iff H R d _).mpr (by have v := w i; rw [e] at v; exact v)) l⟩

theorem triples (ok : ∀ i, Sound R D (d i)) (x y z : {w // Fits R d w}) :
    Triple (Before R D) (loc R x.val) (loc R y.val) (loc R z.val) := by
  obtain ⟨x,i,lx,bx,hx⟩ := x
  obtain ⟨y,j,ly,by',hy⟩ := y
  obtain ⟨z,t,lz,bz,hz⟩ := z
  have top : ∃ v, d i ≤ d v ∧ d j ≤ d v ∧ d t ≤ d v := by
    rcases le_total (d i) (d j) with a|a
    · rcases le_total (d j) (d t) with b|b
      · exact ⟨t,a.trans b,b,le_rfl⟩
      exact ⟨j,a,le_rfl,b⟩
    rcases le_total (d i) (d t) with b|b
    · exact ⟨t,b,a.trans b,le_rfl⟩
    exact ⟨i,le_rfl,a,b⟩
  obtain ⟨v,a,b,c⟩ := top
  have e := ok v _ (lx.trans a) _ (bx.trans a) _ hx _ (ly.trans b) _ (by'.trans b) _ hy
    _ (lz.trans c) _ (bz.trans c) _ hz
  simpa only [R5WBranches.word,R5WBranches.base,col,site,layer,bottom,R.pair_unpair] using e

theorem keys (H : HeadData V) (ok : ∀ i, Sound R D (d i)) :
    ∃ (K : Type) (_ : LinearOrder K) (k : Old V → K), Orders R H D d k := by
  let S := {x // Fits R d x}
  obtain ⟨K,o,f,e⟩ := cuts (fun x y : S => Before R D (loc R x.val) (loc R y.val)) (triples R ok)
  let g := fun x => if l : Fits R d (read R H x) then (↑(f ⟨_,l⟩) : WithBot K) else ⊥
  refine ⟨WithBot K,inferInstance,g,?_⟩
  intro x y a b
  simp only [g,read_num,dif_pos a,dif_pos b,WithBot.coe_lt_coe]
  exact e ⟨_,a⟩ ⟨_,b⟩

abbrev fibre (H : HeadData V) (u : Num V → Old V) (k : Old V → K) (p : Ranking H) :=
  issue R H u (fun _ => False) k p.size

omit [LinearOrder K] in
theorem member_iff (p : Ranking H) (x : Old V) : (fibre R H u k p).member x ↔ Ticket R H u x :=
  Iff.of_eq (or_false _)
end
end R5WMixed
