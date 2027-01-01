import R5EpsBounds

/-! 普通 BTBMS 在整个严格初段上的强项与下一 ε 点。 -/
set_option maxHeartbeats 1400000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5PointAnchor (code bare duo)
open R5Global R5Global.Layers R5Series
open R5Global.Layers.Eps (DeepB Base)
open R5Series.Figure (raw)
open R5Series.Figure.Gate.Anchor (eq_rank)
open R5Series.Figure.Gate.Fall (powerB)
open BTBMS (Forest)
open OneY.PairPTO (epsilonAbove epsilonAbove_fixed epsilonAbove_lt epsilonAbove_le)
open Ordinal
open scoped Ordinal
variable {x y a v : Cut}

def rootBT : Forest := .node [[]]
def lowRoot : BTBMS.Column := [(0,.empty)]
def doubleRoot : BTBMS.Column := lowRoot ++ lowRoot

theorem nonempty : x.val.val ≠ .empty ↔ 0 < R x := by
  constructor
  · intro h
    have n : code x ≠ .nil := fun e => h (R4Validity.enc_injective (e.trans R4Validity.enc_empty.symm))
    exact zero_le.trans_lt (R5PointAnchor.smaller n 0)
  intro l e
  exact l.ne' (R5PointAnchor.rank_nil (by rw [code,e,R4Validity.enc_empty]))

theorem empty : x.val.val = .empty ↔ R x = 0 := by
  exact not_iff_not.mp (nonempty.trans pos_iff_ne_zero)

theorem unit : x.val.val = rootBT ↔ R x = 1 := by
  obtain ⟨b,h,r,_⟩ := Figure.Nest.Floor.one_exists 0
  have e : b.val.val = rootBT := R4Validity.enc_injective (h.trans (by rw [rootBT,R4Validity.enc_node];rfl))
  exact ⟨fun t => by rw [show x = b from Subtype.ext (Subtype.ext (t.trans e.symm)),r],
    fun t => by rw [eq_rank (t.trans r.symm),e]⟩

theorem under (h : 0 < R x) : ∃ K s, Beyond.Inner K (raw s x) := by
  obtain ⟨k,hk,_,l⟩ := R5TriProbe.cofinal_L x
  obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have u : R x < R (R5TriProbe.node (K+1)) := (R5TriProbe.compare _ _).mpr l
  rw [base_eq] at u
  have d := u.trans (Eps.ltJ K)
  obtain ⟨s,t,_⟩ := Figure.Gate.represent h (d.trans (Higher.aboveJ K))
  exact ⟨_,_,(Beyond.inner t).mpr d⟩

theorem strong (x : Cut) : DeepB x ↔ Base (R x) := by
  by_cases h : 0 < R x
  · obtain ⟨_,_,t⟩ := under h
    exact Eps.deepB t
  exact iff_of_false (fun k => h (Ordinary.positive k.1)) (fun k => h k.pos)

theorem jump (h : DeepB a) : ∃ z, code z = (code a).snoc duo ∧ R z = epsilonAbove (R a) := by
  obtain ⟨_,_,t⟩ := under (Ordinary.positive h.1)
  obtain ⟨_,_,d⟩ := Eps.door (Eps.basis t ((Eps.agree t).mpr h) h)
  exact ⟨_,d.col,d.rank⟩

theorem attach (h : DeepB a) (l : R v < epsilonAbove (R a)) :
    ∃ y : Cut, powerB a.val.val v.val.val = y.val.val ∧
      R y = R a * ω ^ R v ∧ R y < epsilonAbove (R a) := by
  obtain ⟨z,e,k⟩ := jump h
  rw [← k] at l ⊢
  exact Powers.ordinary h.1 e l

theorem fixed_gt {o : Ordinal.{0}} (h : ω ^ o = o) : 1 < o :=
  (epsilonAbove_lt 1).trans_le (Powers.least _ h)

def Strong (x : Forest) := Level.RawClean x ∧ lowRoot ∉ x.cols
def leaf (x : Forest) := Strong x ∧ x ≠ rootBT
instance (x : Forest) : Decidable (Strong x) := by unfold Strong; infer_instance
instance (x : Forest) : Decidable (leaf x) := by unfold leaf; infer_instance

theorem col_low (c : BTBMS.Column) : R4Validity.col c = bare 1 ↔ c = lowRoot := by
  have d : R4Validity.col lowRoot = bare 1 := by
    simp only [lowRoot,R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl
  refine ⟨fun e => ?_,by rintro rfl; exact d⟩
  have k : BTBMS.Tree.node [c] = BTBMS.Tree.node [lowRoot] := by
    apply R4Validity.enc_injective
    rw [R4Validity.enc_node,R4Validity.enc_node,List.map_singleton,List.map_singleton,e,d]
  exact List.cons.inj (BTBMS.Tree.node.inj k) |>.1

theorem strong_raw (x : Cut) : Strong x.val.val ↔ DeepB x := by
  rw [Strong,Level.clean,Eps.DeepB]
  apply and_congr_right
  intro h
  have m : bare 1 ∈ (code x).columns ↔ lowRoot ∈ x.val.val.cols := by
    simp only [code,R4Validity.columns,List.mem_map,col_low,exists_eq_right]
  rw [← m]
  obtain ⟨⟨cs,e⟩,d⟩ := h
  rw [e,List.tail_cons] at d ⊢
  simp only [List.mem_cons,show bare 1 ≠ .nil by simp [bare],false_or]
  exact ⟨fun u _ t => ⟨fun v => d (v ▸ t),fun v => u (v ▸ t)⟩,
    fun u t => (u _ t).2 rfl⟩

theorem leaf_iff (x : Cut) : leaf x.val.val ↔ ω ^ R x = R x := by
  rw [leaf,strong_raw,strong,ne_eq,unit]
  exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,(fixed_gt h).ne'⟩⟩
end R5ZFan
