import R5WPoolGuard

/-! One order on all occurrences of every word in the chosen old sequence. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WPool
open R5WInternal R5WCode R5WBlocks OneY.PairPTO.ACA Second R5WDescent R5WSeed
open OmegaY.PTO.Gap Thin Reduct Classical R5KProgram R4Forest HeadClock R5WHistory
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U K : Type} {V : Nat → U → U → Prop} (H : HeadData V)
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {m : Nat} (D : Decoder m) (d : Num V → Num V) [LinearOrder K]

/-- Every numerical occurrence retains its source and route. -/
def InPool (z : Num V) := ∃ i, R.left z = d i ∧ Occurs R z

def Compares (key : Old V → K) := ∀ x y, InPool R d x → InPool R d y →
  (key (OldInduction.old H x) < key (OldInduction.old H y) ↔ CleanLT R D (loc R x) (loc R y))

def Priced (p : Ranking H) := ∀ z, p.size (OldInduction.old H z) = HeadClock.cast H (charge R (loc R z)) ∧
  p.code (OldInduction.old H z) = HeadClock.cast H z

theorem inPool_iff (x : Num V) : InPool R d x ↔ member H R d (OldInduction.old H x) := by
  constructor
  · rintro ⟨i,e,p⟩;exact ⟨i,x,e,p,rfl⟩
  rintro ⟨i,z,e,p,a⟩
  obtain rfl := OldInduction.old_inj H a
  exact ⟨i,e,p⟩

theorem triple (phys : ∀ i, Physical R m (d i)) (ok : ∀ i, Coherent R D (d i))
    (x y z : {s // InPool R d s}) : Triple (CleanLT R D) (loc R x.val) (loc R y.val) (loc R z.val) := by
  obtain ⟨x,i,a,h⟩ := x
  obtain ⟨y,j,b,g⟩ := y
  obtain ⟨z,k,c,f⟩ := z
  have top : ∃ u, d i ≤ d u ∧ d j ≤ d u ∧ d k ≤ d u := by
    rcases le_total (d i) (d j) with t|t
    · rcases le_total (d j) (d k) with s|s
      · exact ⟨k,t.trans s,s,le_rfl⟩
      exact ⟨j,t,le_rfl,s⟩
    rcases le_total (d i) (d k) with s|s
    · exact ⟨k,s,t.trans s,le_rfl⟩
    exact ⟨i,le_rfl,t,s⟩
  obtain ⟨u,l,r,s⟩ := top
  obtain ⟨_,x1,_,x2,_,x3,ex⟩ := located R (phys i) a h
  obtain ⟨_,y1,_,y2,_,y3,ey⟩ := located R (phys j) b g
  obtain ⟨_,z1,_,z2,_,z3,ez⟩ := located R (phys k) c f
  dsimp only
  rw [ex,ey,ez]
  exact ok u _ (x1.trans l) _ (x2.trans l) _ x3 _ (y1.trans r) _ (y2.trans r) _ y3
    _ (z1.trans s) _ (z2.trans s) _ z3

theorem key_exists (phys : ∀ i, Physical R m (d i)) (ok : ∀ i, Coherent R D (d i)) :
    ∃ (L : Type) (_ : LinearOrder L) (key : Old V → L), Compares H R D d key := by
  let S := {z // InPool R d z}
  obtain ⟨L,inst,f,cmp⟩ := cuts (fun x y : S => CleanLT R D (loc R x.val) (loc R y.val))
    (triple R D d phys ok)
  let g : S → Old V := fun a => OldInduction.old H a.val
  let p := fun y => if h : ∃ x, g x = y then (↑(f h.choose) : WithBot L) else ⊥
  have e (x : S) : p (g x) = ↑(f x) := by
    have h : ∃ z, g z = g x := ⟨_,rfl⟩
    have eq : h.choose = x := Subtype.ext (OldInduction.old_inj H h.choose_spec)
    simp only [p,dif_pos h,eq]
  refine ⟨WithBot L,inferInstance,p,?_⟩
  intro x y a b
  change p (g ⟨x,a⟩) < p (g ⟨y,b⟩) ↔ _
  rw [e,e,WithBot.coe_lt_coe]
  exact cmp _ _

theorem outer_realized {key : Old V → K} (w : Compares H R D d key)
    (ok : ∀ i, Exterior R D (d i)) : Realizes R d H D key := by
  intro n i u j a b
  obtain ⟨li,pi,_⟩ := roots.pos_spec R len (x := d n) a
  obtain ⟨lj,pj,_⟩ := roots.pos_spec R len (x := d u) b
  have x := (inPool_iff H R d (recAt R (d n) i)).mpr (cover H R d n i a)
  have y := (inPool_iff H R d (recAt R (d u) j)).mpr (cover H R d u j b)
  refine (w _ _ x y).trans ?_
  unfold recAt Scan.record
  rw [loc_top R li,loc_top R lj]
  rcases le_total (d n) (d u) with l|l
  · exact ok u _ l _ li pi _ le_rfl _ lj pj
  exact ok n _ le_rfl _ li pi _ l _ lj pj

theorem numeric_less {key : Old V → K} (w : Compares H R D d key) :
    NumeralTest R d H (fun x y => key y < key x) := by
  refine ⟨_,clean_pr D (loc_pr.comp Raw.PR.id.right) (loc_pr.comp Raw.PR.id.left),?_⟩
  intro x y a b
  simp only [R.left_pair,R.right_pair]
  exact (w _ _ ((inPool_iff H R d _).mpr b) ((inPool_iff H R d _).mpr a)).symm
end
end R5WPool
