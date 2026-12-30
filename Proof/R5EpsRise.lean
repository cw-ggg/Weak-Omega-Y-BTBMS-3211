import R5EpsFixed
/-! 任意已译底数的 ε 后继。两侧在整秩码末尾各添一个符号。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Global.Layers.Eps
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Zero (Clean)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5PointAnchor (code bare duo)
open BTBMS (Forest)
open Ordinal
open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_le epsilonAbove_fixed)
open scoped Ordinal
open Beyond (Inner strip Check)
open Powers (Basis Door)
variable {K n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {a o v : Ordinal.{0}}
open Higher (Hit)
open Beyond (lift_up extract)

theorem higher (m : Inner K p) (d : Deep p.1) (l : (four p).2 < Jump.front K) : Inner K (four p) := by
  have a := (cert m d).top
  obtain ⟨v,z,e,g⟩ := a
  rw [e] at l ⊢
  apply Beyond.inner_of ⟨_,_,rfl,g⟩
  rw [J,jump_eq,Figure.Nest.rank_lt,Jump.rawJ];exact l

theorem up_four (K : ℕ) (p : Data) : Beyond.up K (four p) = endAt 4 [(2,.empty),(2,.empty)] (Beyond.up K p) := by
  obtain ⟨w,⟨l⟩⟩ := p
  simp [four,Beyond.up,place,endAt,BTBMS.Scan.shift,BTBMS.Tree.map,BTBMS.Tree.cols,
    BTBMS.Scan.treeMapCols_eq_map];rfl

theorem rise_size (a : Inner K p) (c : Deep p.1) (l : (four p).2 < Jump.front K) :
    massY (Beyond.up K p).1 < massY (Beyond.up K (four p)).1 ∧ massB (Beyond.up K p).2 < massB (Beyond.up K (four p)).2 := by
  have b := higher a c l
  rw [(Beyond.size a).1,(Beyond.size a).2,(Beyond.size b).1,(Beyond.size b).2,Figure.Nest.Floor.wide,Figure.Nest.Floor.wide]
  simp [four,BTBMS.Tree.cols]

def Valid (w : List ℕ) (f : Forest) := Check (tag w) w ∧ Deep w ∧ (four (w,unplace f)).2 < Jump.front (tag w)
instance (w : List ℕ) (f : Forest) : Decidable (Valid w f) := by unfold Valid;infer_instance
variable (g : Translation)

def filter : Translation where
  toOrdinary s := (g.toOrdinary s).filter (fun f => decide (Valid s f))
  toWeak x := (g.toWeak x).filter (fun t => decide (Valid t x))
  inverse s x := by simp only [Option.filter_eq_some_iff,decide_eq_true_eq,g.inverse]
  sound := by intro s x h;exact g.sound (Option.filter_eq_some_iff.mp h).1

theorem checked : Hit (filter g) p ↔ Hit g p ∧ Valid p.1 p.2 := by
  simp [Hit,filter,Option.filter_eq_some_iff]

def Rise (H : Data → Prop) (p : Data) := ∃ K q, Inner K q ∧ Deep q.1 ∧ (four q).2 < Jump.front K ∧
    H (Beyond.up K q) ∧ p = Beyond.up K (four q)

theorem valid_iff : Last (filter g) 4 [(2,.empty),(2,.empty)] p ↔ Rise (Hit g) p := by
  constructor
  · rintro ⟨q,rfl,e⟩
    obtain ⟨h,d,c,l⟩ := (checked g).mp e
    obtain ⟨a,f⟩ := extract (p:=q) (g.sound h) d
    exact ⟨_,_,a,c,l,by rw [← f];exact h,by rw [up_four,← f]⟩
  rintro ⟨k,q,a,c,l,h,rfl⟩
  have d := (lift_up a).2
  refine ⟨_,up_four k q,(checked g).mpr ⟨h,?_⟩⟩
  rw [Valid,Beyond.up,Level.recover,d.2.1];exact ⟨d.1,c,l⟩

def rise : Translation := R5Global.extend (filter g) 4 [(2,.empty),(2,.empty)] (by
  intro q e
  obtain ⟨_,_,a,c,l,_,h⟩ := (valid_iff g (p:=endAt 4 [(2,.empty),(2,.empty)] q)).mp ⟨_,rfl,e⟩
  rw [h];exact (lift_up (higher a c l)).1)

end R5Global.Layers.Eps
