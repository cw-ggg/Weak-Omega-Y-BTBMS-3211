import R5ZFanComponents

/-! 按第一枚完整裸列切开。对数差先给出标准余项，再用编码单射核定原表。 -/
set_option maxHeartbeats 1200000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global R5Global.Layers R5Series
open R5Global.Layers.Eps (DeepB Base)
open R5Series.Figure.Gate (pullB placeB fill)
open R5Series.Figure.Gate.Anchor (eq_rank)
open R5Series.Figure.Gate.Fall (powerB unpower)
open BTBMS (Forest Tree)
open OneY.PairPTO (epsilonAbove epsilonAbove_lt)
open Ordinal
open scoped Ordinal
variable {x y a v : Cut}

def separate (x : Forest) : Forest × Forest :=
  let j := x.cols.idxOf lowRoot
  (.node (x.cols.take j),pullB j 0 x)

theorem separate_powerB (h : DeepB a) (v : Cut) :
    separate (powerB a.val.val v.val.val) = (a.val.val,v.val.val) := by
  have n := ((strong_raw _).mpr h).2
  obtain ⟨_,e⟩ := start (Ordinary.positive h.1)
  have pos : 0 < a.val.val.cols.length := by rw [e];simp
  have k : (powerB a.val.val v.val.val).cols.idxOf lowRoot = a.val.val.cols.length := by
    rw [powerB,placeB,Tree.cols,List.take_length,List.idxOf_append_of_notMem n]
    rcases (zero_le : 0 ≤ R v).eq_or_lt with r|r
    · rw [empty.mpr r.symm];rfl
    obtain ⟨_,d⟩ := start r
    rw [R5ZCheck.Outer.shifted,d,R5ZCheck.Outer.moved,List.map_cons,List.map_cons]
    change _ + (lowRoot :: _).idxOf lowRoot = _
    simp
  rw [separate,k,unpower _ _ pos,powerB,placeB,Tree.cols,List.take_length,List.take_left]
  cases a.val.val;rfl

structure Split (a v x : Cut) : Prop where
  base : DeepB a
  raw : powerB a.val.val v.val.val = x.val.val
  rank : R x = R a * ω ^ R v
  top : R x < epsilonAbove (R a)

theorem Split.scan (h : Split a v x) : separate x.val.val = (a.val.val,v.val.val) := by
  rw [← h.raw,separate_powerB h.base]

theorem Split.left (h : Split a v x) : R a ≤ R x := by
  rw [h.rank];exact Ordinal.le_mul_left _ (opow_pos _ omega0_pos)

theorem Split.unique {b t : Cut} (h : Split a v x) (g : Split b t x) : a = b ∧ v = t := by
  obtain ⟨e,f⟩ := Prod.mk.inj (h.scan.symm.trans g.scan)
  exact ⟨Subtype.ext (Subtype.ext e),Subtype.ext (Subtype.ext f)⟩

theorem split (c : Ordinary.Clean x) : ∃ a v, Split a v x := by
  obtain ⟨p,q⟩ := (Ordinary.clean_iff _).mp c
  obtain ⟨a,g,l,u⟩ : ∃ a : Cut, Base (R a) ∧ R a ≤ R x ∧ R x < epsilonAbove (R a) := by
    by_cases d : Base (R x)
    · exact ⟨x,d,le_rfl,epsilonAbove_lt _⟩
    obtain ⟨b,e,l,t⟩ := Eps.bracket p d
    obtain ⟨a,rfl⟩ := lowerAt l
    exact ⟨a,e,l.le,t⟩
  let r := log ω (R x) - log ω (R a)
  have e : R a * ω ^ r = R x := by
    have z := Ordinal.add_sub_cancel_of_le (log_mono_right ω l)
    calc
      _ = ω ^ log ω (R a) * ω ^ r := by rw [Power.logarithm g.pos g.principal]
      _ = R x := by rw [← opow_add,show log ω (R a) + r = _ from z,Power.logarithm p q]
  have d : r < epsilonAbove (R a) := ((Ordinal.sub_le_self _ _).trans (log_le_self _ _)).trans_lt u
  obtain ⟨z,_,j⟩ := jump ((strong a).mpr g)
  obtain ⟨v,b⟩ := lowerAt (d.trans_eq j.symm)
  rw [← b] at e d
  obtain ⟨y,k,f,_⟩ := attach ((strong a).mpr g) d
  obtain rfl := eq_rank (f.trans e)
  exact ⟨a,v,(strong a).mpr g,k,f,u⟩

theorem separate_spec (c : Ordinary.Clean x) : ∃ a v : Cut,
    separate x.val.val = (a.val.val,v.val.val) ∧ Strong a.val.val ∧
    powerB a.val.val v.val.val = x.val.val ∧ R x = R a * ω ^ R v ∧ R x < epsilonAbove (R a) := by
  obtain ⟨a,v,h⟩ := split c
  exact ⟨a,v,h.scan,(strong_raw _).mpr h.base,h.raw,h.rank,h.top⟩

theorem split_of_raw (h : DeepB a) (e : powerB a.val.val v.val.val = x.val.val) : Split a v x := by
  have r : R x = R a * ω ^ R v := by
    obtain ⟨_,j⟩ := h.1.1
    apply Powers.port_rank j
    rw [← Figure.Gate.Fall.code_power,e];rfl
  have c : Ordinary.Clean x := by
    rw [Ordinary.clean_iff,r]
    have f := (strong a).mp h
    have k : R a * ω ^ R v = ω ^ (log ω (R a) + R v) := by
      rw [opow_add,Power.logarithm f.pos f.principal]
    rw [k];exact ⟨opow_pos _ omega0_pos,isPrincipal_add_omega0_opow _⟩
  obtain ⟨b,t,d⟩ := split c
  have q := separate_powerB h v
  rw [e,d.scan] at q
  obtain ⟨i,j⟩ := Prod.mk.inj q
  obtain rfl : b = a := Subtype.ext (Subtype.ext i)
  obtain rfl : t = v := Subtype.ext (Subtype.ext j)
  exact d

theorem attached_iff (h : DeepB a) :
    (∃ x : Cut, powerB a.val.val v.val.val = x.val.val) ↔ R v < epsilonAbove (R a) := by
  constructor
  · rintro ⟨x,e⟩
    have d := split_of_raw h e
    apply lt_of_le_of_lt _ d.top
    rw [d.rank]
    exact (Ordinal.right_le_opow _ one_lt_omega0).trans (Ordinal.le_mul_right _ (Ordinary.positive h.1))
  intro l
  obtain ⟨_,k,_⟩ := attach h l
  exact ⟨_,k⟩
end R5ZFan
