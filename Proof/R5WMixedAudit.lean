import R5WMixedProgram

/-! The residual comparison is a strict weak order on all bounded local sites.
The numerical check also works for sites not belonging to a forest. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5WMixed
open R5WCode R5WInternal R5WBlocks R5WPool R5WHistory OneY.PairPTO.ACA Classical
open TBMS.Native Denumerable
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m)

def text (z : Nat) : Lex (Nat → WithBot Column) := toLex fun k =>
  if present StdM z k then ↑(ofNat Column (value StdM z k)) else ⊥

theorem before_std (x b i y c j : Nat) (hj : j < len StdM y) :
    Before StdM D (site StdM x b i) (site StdM y c j) ↔
      text (site StdM x b i) < text (site StdM y c j) := by
  let z := site StdM x b i
  let v := site StdM y c j
  have inj : Function.Injective (ofNat Column) := fun s t e => by
    simpa only [encode_ofNat] using congrArg Encodable.encode e
  have same (k : Nat) (p : present StdM v k) : ofLex (text z) k = ofLex (text v) k ↔
      present StdM z k ∧ value StdM z k = value StdM v k := by
    by_cases q : present StdM z k
    · simp only [text,ofLex_toLex,if_pos p,if_pos q,WithBot.coe_eq_coe,inj.eq_iff,and_iff_right q]
    simp [text,p,q]
  have diff (k : Nat) (p : present StdM v k) : ofLex (text z) k < ofLex (text v) k ↔
      ¬present StdM z k ∨ EarlierCol StdM D (value StdM z k) (value StdM v k) := by
    by_cases q : present StdM z k <;> simp [text,p,q,Standard.earlier]
  constructor
  · rintro ⟨k,_,p,t,d⟩
    refine ⟨k,fun l h => ?_,(diff _ p).mpr d⟩
    have g := earlier_present hj p h
    exact (same _ g).mpr (t _ h g)
  rintro ⟨k,t,d⟩
  have p : present StdM v k := by
    by_contra no
    change ofLex (text z) k < ofLex (text v) k at d
    simp [text,no] at d
  exact ⟨k,(shift_ge StdM _ _).trans_lt p.1,p,fun l h u => (same _ u).mp (t l h),(diff k p).mp d⟩

def Sound (u : N) := All R u fun x => All R u fun y => All R u fun z =>
  Triple (Before R D) x y z

theorem sound_pr : Raw.PRPred (fun A z => Sound A D z) := by
  have x := Raw.PR.id.left.left.right
  have y := Raw.PR.id.left.right
  have z := Raw.PR.id.right
  have p := before_pr D x y
  have q := before_pr D y z
  have r := before_pr D x z
  have tri := (before_pr D x x).neg.and ((p.imp (q.imp r)).and (p.neg.imp (q.neg.imp r.neg)))
  refine (all_pr Raw.PR.id (all_pr Raw.PR.id.left (all_pr Raw.PR.id.left.left tri))).of_iff ?_
  intro M _ _ V B u
  simp only [Sound,All,Triple,B.left_pair,B.right_pair]

theorem sound_std (u : Nat) : Sound StdM D u := by
  intro x _ a _ i hi y _ b _ j hj z _ c _ k hk
  rw [Triple,before_std D x a i x a i hi,before_std D x a i y b j hj,
    before_std D y b j z c k hk,before_std D x a i z c k hk]
  exact ⟨lt_irrefl _,lt_trans,fun g h => not_lt.mpr ((not_lt.mp h).trans (not_lt.mp g))⟩

def audit : Extra m where
  check A u := Sound A D u
  pr := sound_pr D
  std _ _ := sound_std D _

theorem audit_congr {E : Decoder m} (e : E.compare = D.compare) (z : N) :
    (audit E).check R z ↔ (audit D).check R z := by
  simp only [audit,Sound,before_congr R D e]
end
end R5WMixed
