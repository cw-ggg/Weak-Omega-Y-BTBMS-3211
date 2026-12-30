import R5BeyondSum
/-! 右乘 ω 的弱侧添加 3，普通整秩侧添加第 2 父号的裸单头。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Beyond
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open R5Series.Figure.Gate.Zero (Clean Fits add)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
open Higher (Hit)

theorem up_times (K : ℕ) (p : Data) : up K (times p) = endAt 3 [(2,.empty)] (up K p) := by
  obtain ⟨w,⟨l⟩⟩ := p
  simp [times,up,place,endAt,BTBMS.Scan.shift,BTBMS.Tree.map,BTBMS.Tree.cols,
    BTBMS.Scan.treeMapCols_eq_map];rfl

def Valid (s : List ℕ) := Check (tag s) s ∧ Clean s
instance (s : List ℕ) : Decidable (Valid s) := by unfold Valid;infer_instance
variable (g : Translation)

def filter : Translation where
  toOrdinary s := if Valid s then g.toOrdinary s else none
  toWeak x := (g.toWeak x).filter (fun t => decide (Valid t))
  inverse s x := by
    rw [Option.filter_eq_some_iff,decide_eq_true_eq,← g.inverse]
    by_cases v : Valid s <;> simp [v]
  sound := by intro s x h;split at h <;> first | exact g.sound h | contradiction

theorem checked : Hit (filter g) p ↔ Valid p.1 ∧ Hit g p := by
  simp [Hit,filter,ite_eq_iff]

def Times (H : Data → Prop) (p : Data) := ∃ K q, Inner K q ∧ Clean q.1 ∧ H (up K q) ∧ p = up K (times q)

theorem valid_iff : Last (filter g) 3 [(2,.empty)] p ↔ Times (Hit g) p := by
  constructor
  · rintro ⟨q,rfl,e⟩
    obtain ⟨⟨d,c⟩,h⟩ := (checked g).mp e
    obtain ⟨a,f⟩ := extract (p:=q) (g.sound h) d
    exact ⟨_,_,a,c,by rw [← f];exact h,by rw [up_times,← f]⟩
  rintro ⟨k,q,a,c,h,rfl⟩
  have d := (lift_up a).2
  exact ⟨_,up_times k q,(checked g).mpr ⟨⟨by change Check (tag q.1) _;rw [d.2.1];exact d.1,c⟩,h⟩⟩

def mul : Translation := R5Global.extend (filter g) 3 [(2,.empty)] (by
  intro q e
  obtain ⟨_,_,a,c,_,h⟩ := (valid_iff g (p:=endAt 3 [(2,.empty)] q)).mp ⟨_,rfl,e⟩
  rw [h];exact (lift_up (times_inner a c)).1)

def step := (sum g).merge (mul g)

theorem action : Hit (step g) p ↔ Joint (Hit g) p ∨ Times (Hit g) p := by
  rw [Hit,step,Translation.merge_iff]
  exact or_congr (plusY_iff g) ((endY_iff _ _ _ _ _).trans (valid_iff g))

theorem plus_size (a : Inner K p) (b : Inner K q) (c : Fits p q) :
    let z := up K (Figure.Gate.Zero.add p q)
    massY (up K p).1 < massY z.1 ∧ massY (up K q).1 < massY z.1 ∧
    massB (up K p).2 < massB z.2 ∧ massB (up K q).2 < massB z.2 := by
  have d := inner_add a b c
  dsimp only;rw [(size a).1,(size a).2,(size b).1,(size b).2,(size d).1,(size d).2]
  obtain ⟨_,_,i,j,u,v⟩ := Figure.Gate.Zero.sizes a.1 b.1;omega

end R5Global.Layers.Beyond
