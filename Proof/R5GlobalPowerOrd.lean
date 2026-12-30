import R5GlobalPowerWeak

/-! 普通侧把首个空列替换为裸头，一并搬移后部所有外列与附高。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Global.Power
open R5Series
open R5Series.Ord (Jk node_eq codeJ node_ready)
open R5TriProbe (R node)
open R5WReselectReview (Cut)
open R5PointAnchor (code child bare attach duo Move)
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open Ordinal
open scoped Ordinal
variable {K : ℕ} {x : Cut}

def liftB (K : ℕ) (x : BTBMS.Forest) : BTBMS.Forest :=
  .node ((stamp K).2.cols ++ [(0,.empty)] :: (BTBMS.Scan.shift 0 2 x).cols.tail)

theorem clean_map (h : Ordinary.Clean x) :
    (code x).columns.map attach.outer = bare 1 :: (code x).columns.tail.map (raiseColumn 1 2) := by
  obtain ⟨⟨cs,e⟩,z⟩ := h
  rw [e,List.tail_cons] at z
  rw [e,List.tail_cons,List.map_cons]
  refine congrArg (List.cons _) (List.map_congr_left ?_)
  intro d m
  have q : d ≠ .nil := fun u => z (u ▸ m)
  rw [Move.outer,if_neg q];rfl

theorem code_lift (h : Ordinary.Clean x) : R4Validity.enc (liftB K x.val.val) =
    R5PointAnchor.join (code (node (K+1))) attach (code x) := by
  apply Scope.cols_inj
  have a : (R4Validity.enc (BTBMS.Scan.shift 0 2 x.val.val)).columns =
      (code x).columns.map (raiseColumn 1 2) := by
    rw [← R4Validity.raise_enc,raised_columns];rfl
  rw [Move.transplant,clean_map h,liftB,R4Validity.columns,BTBMS.Tree.cols,List.map_append,
    List.map_cons,List.map_tail,← R4Validity.columns,← R4Validity.columns,a,← List.map_tail]
  simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl

theorem power_eq {a : Ordinal.{0}} (f : ω ^ a = a) (c : Ordinal.{0}) : a * ω ^ c = ω ^ (a+c) := by
  rw [opow_add,f]

theorem clean_child (K n : ℕ) : Ordinary.Clean (child (Jk (K+1)) n) := by
  rw [Ordinary.clean_iff]
  cases n with
  | zero =>
    rw [J_zero,base_eq]
    have p := fixed (by omega : 1 ≤ K+2)
    exact ⟨by conv => rhs; rw [← p]
              exact opow_pos _ omega0_pos,by rw [← p];exact isPrincipal_add_omega0_opow _⟩
  | succ n =>
    rw [R5PointAnchor.double_step (codeJ _) (node_ready _),power_eq (base_fix K)]
    exact ⟨opow_pos _ omega0_pos,isPrincipal_add_omega0_opow _⟩

theorem recursion (K n : ℕ) : code (child (Jk (K+1)) (n+1)) =
    R5PointAnchor.join (code (node (K+1))) attach (code (child (Jk (K+1)) n)) := by
  apply Scope.cols_inj
  obtain ⟨_,cs,e,_⟩ := node_ready (K+1)
  have z : (code (node (K+1))).columns.length = 2 := by rw [node_eq];rfl
  rw [Move.transplant,clean_map (clean_child _ _),R5PointAnchor.double_cols (codeJ _) e,
    R5PointAnchor.recursion e,R5PointAnchor.double_cols (codeJ _) e,z]

theorem ordinary (g : Ordinary.Clean x) (l : R x < R (Jk (K+1))) :
    ∃ y : Cut, y.val.val = liftB K x.val.val ∧ R y = OmegaY.PTO.b (K+2) * ω ^ R x ∧
      R y < R (Jk (K+1)) := by
  obtain ⟨n,h⟩ := R5PointAnchor.cofinal l
  have m : (code (node (K+1))).columns.length = attach.d := by rw [node_eq];rfl
  have a := attach.lift_le m h (by rw [← recursion];exact R5PointAnchor.gen _)
  rw [← recursion] at a
  obtain ⟨y,e,u⟩ := R5PointAnchor.of_path a
  obtain ⟨_,_,q,_⟩ := node_ready (K+1)
  exact ⟨y,R4Validity.enc_injective (e.trans (code_lift g).symm),
    by rw [R5PointAnchor.rank_power q m rfl e,base_eq],
    u.trans_lt (R5PointAnchor.smaller (by rw [codeJ];simp) _)⟩

open R5Translator (EqualRank)
open R5Series.Figure (Data)

def lift (p : Data) : Data := (liftY p.1,liftB (p.1[1]?.getD 0 - 4) p.2)

theorem sound {p : Data} (h : EqualRank p.1 p.2) (w : Window K p.1) :
    EqualRank (lift p).1 (lift p).2 ∧ Window K (lift p).1 := by
  obtain ⟨s,x,e,f,r⟩ := h
  rw [← e] at w
  obtain ⟨t,u,j⟩ := weak w
  obtain ⟨a,l,b⟩ := test.mp w
  rw [jump_eq K,r] at b
  have c := (atom_iff _).mp a
  rw [r] at c
  obtain ⟨y,z,k,m⟩ := ordinary ((Ordinary.clean_iff x).mpr c) b
  have eq : OmegaY.PTO.rho t = R y := by rw [j,k,r]
  unfold lift;dsimp only
  rw [← e,← f,tier w,← u]
  refine ⟨⟨t,y,rfl,z,eq⟩,test.mpr ⟨(atom_iff _).mpr ?_,?_,?_⟩⟩
  · rw [j,power_eq (fixed (by omega : 1 ≤ K+2))]
    exact ⟨opow_pos _ omega0_pos,isPrincipal_add_omega0_opow _⟩
  · rw [j];exact Ordinal.le_mul_left _ (opow_pos _ omega0_pos)
  rw [jump_eq K,eq];exact m

end R5Global.Power
