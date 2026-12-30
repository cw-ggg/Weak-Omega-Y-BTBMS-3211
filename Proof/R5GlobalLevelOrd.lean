import R5GlobalLevel

/-! 普通侧整个区间上的局部指数刻画，允许指数不是主项。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Global.Level
open R5Series
open R5Series.Ord (Jk node_eq codeJ node_ready)
open R5TriProbe (R node)
open R5WReselectReview (Cut)
open R5PointAnchor (code child bare attach Move)
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Global.Power (Window WindowB)
open Ordinal
open scoped Ordinal
variable {K : ℕ} {x y : Cut} {s t : GeneratedExpr}

def place (K : ℕ) (x : BTBMS.Forest) : BTBMS.Forest :=
  .node ((stamp K).2.cols ++ (BTBMS.Scan.shift 0 2 x).cols.map
    (fun c => if c = [] then [(0,.empty)] else c))

theorem code_place : R4Validity.enc (place K x.val.val) =
    R5PointAnchor.join (code (node (K+1))) attach (code x) := by
  apply Scope.cols_inj
  have a : (R4Validity.enc (BTBMS.Scan.shift 0 2 x.val.val)).columns =
      (code x).columns.map (raiseColumn 1 2) := by
    rw [← R4Validity.raise_enc,raised_columns];rfl
  let f := fun c : Column => if c = .nil then bare 1 else c
  have b : (code x).columns.map attach.outer = ((code x).columns.map (raiseColumn 1 2)).map f := by
    rw [List.map_map];apply List.map_congr_left;intro c _;cases c <;> rfl
  rw [Move.transplant,b,← a,place,R4Validity.columns,BTBMS.Tree.cols,List.map_append,
    R4Validity.columns,List.map_map,List.map_map]
  rw [← R4Validity.columns]
  exact congrArg₂ HAppend.hAppend (by rfl : (R4Validity.enc (stamp K).2).columns = (code (node (K+1))).columns) (by
  apply List.map_congr_left;intro c _;cases c with
  | nil => simp [f,R4Validity.col,R4Validity.cell,R4Validity.enc_empty];rfl
  | cons a l =>
    have z : R4Validity.col (a::l) ≠ .nil := by
      intro e;have p := congrArg Column.entries e
      simp [R4Validity.entries] at p;contradiction
    simp only [Function.comp_apply,List.cons_ne_nil,↓reduceIte,f,z])

theorem ordinary (l : R x < J K) :
    ∃ y : Cut, y.val.val = place K x.val.val ∧ R y = root K * ω ^ R x ∧ WindowB K y := by
  have w : R x < R (Jk (K+1)) := by rw [← jump_eq];exact l
  obtain ⟨n,h⟩ := R5PointAnchor.cofinal w
  have m : (code (node (K+1))).columns.length = attach.d := by rw [node_eq];rfl
  have a := attach.lift_le m h (by rw [← Power.recursion];exact R5PointAnchor.gen _)
  rw [← Power.recursion] at a
  obtain ⟨y,e,u⟩ := R5PointAnchor.of_path a
  obtain ⟨_,_,q,_⟩ := node_ready (K+1)
  have eq : R y = root K * ω ^ R x := by rw [R5PointAnchor.rank_power q m rfl e,base_eq]
  refine ⟨y,R4Validity.enc_injective (e.trans code_place.symm),eq,?_,?_,?_⟩
  · rw [Ordinary.clean_iff,eq,Power.power_eq (fixed (by omega : 1 ≤ K+2))]
    exact ⟨opow_pos _ omega0_pos,isPrincipal_add_omega0_opow _⟩
  · rw [← not_lt,← R5TriProbe.compare,not_lt,eq,base_eq]
    exact Ordinal.le_mul_left _ (opow_pos _ omega0_pos)
  exact (R5TriProbe.compare _ _).mp (u.trans_lt (R5PointAnchor.smaller (by rw [codeJ];simp) _))

def unplace (y : BTBMS.Forest) : BTBMS.Forest :=
  BTBMS.Tree.map (fun a => a-2) (.node ((y.cols.drop 2).map
    (fun c => if c = [(0,.empty)] then [] else c)))

theorem recover (K : ℕ) (x : BTBMS.Forest) : unplace (place K x) = x := by
  open BTBMS BTBMS.Scan in
  have e : Tree.map (fun a => a-2) (shift 0 2 x) = x := by
    rw [shift,treeMap_map]
    have f : (fun a => a-2) ∘ BTBMS.shiftVal 0 2 = id := by funext a;simp [BTBMS.shiftVal]
    rw [f,treeMap_id]
  refine Eq.trans ?_ e
  apply congrArg (BTBMS.Tree.map (fun a => a-2))
  rw [place,BTBMS.Tree.cols,List.drop_append_of_le_length (by rfl : 2 ≤ (stamp K).2.cols.length)]
  change BTBMS.Tree.node (([] ++ _).map _) = _
  rw [List.nil_append,List.map_map]
  cases x with
  | node cs =>
    rw [BTBMS.Scan.shift,BTBMS.Tree.map,BTBMS.Tree.cols]
    congr 1
    clear e
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [BTBMS.Tree.mapCols,List.map_cons,ih]
      congr 1
      cases c with
      | nil => simp [BTBMS.Tree.mapCol]
      | cons a l => simp [BTBMS.Tree.mapCol,BTBMS.shiftVal]


theorem paired (a : Window K s.val.val) (e : rho s = R y) : ∃ x : Cut,
    R x = wt 2 (board s) ∧ y.val.val = place K x.val.val ∧ unplace y.val.val = x.val.val := by
  obtain ⟨t,q,_⟩ := OmegaY.PTO.below (bounded a)
  let x := R5WEquality.iso t
  have z : R x = wt 2 (board s) := (R5HighIntegrate.rank R5WEquality.iso t).trans q
  obtain ⟨v,b,d,_⟩ := ordinary (x:=x) (K:=K) (z.trans_lt (bounded a))
  have eq : R y = R v := by rw [← e,← R5Series.core,(slice a).rank,d,z]
  obtain rfl : y = v := R5WEqualityWindow.orderF.trichotomous y v
    (fun h => eq.not_lt ((R5TriProbe.compare _ _).mpr h))
    (fun h => eq.not_gt ((R5TriProbe.compare _ _).mpr h))
  exact ⟨x,z,b,by rw [b,recover]⟩

theorem all (h : WindowB K y) : ∃ x : Cut,
    R x < J K ∧ y.val.val = place K x.val.val ∧ unplace y.val.val = x.val.val ∧
    R y = root K * ω ^ R x := by
  obtain ⟨s,rfl⟩ := R5WEquality.iso.surjective y
  have a := (R5HighIntegrate.rank R5WEquality.iso s).symm
  have w := (Power.window_iff a).mpr h
  obtain ⟨x,v,e,p⟩ := paired w a
  exact ⟨x,v.trans_lt (bounded w),e,p,by rw [← a,← R5Series.core,(slice w).rank,v]⟩

theorem imageB (a : WindowB K y) {x : Cut} (v : unplace y.val.val = x.val.val) :
    Power.ImageB y.val.val ↔ root K ≤ R x ∧ IsPrincipal (· + ·) (R x) := by
  obtain ⟨s,rfl⟩ := R5WEquality.iso.surjective y
  have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
  have w := (Power.window_iff e).mpr a
  obtain ⟨z,u,_,q⟩ := paired w e
  obtain rfl : x = z := Subtype.ext (Subtype.ext (v.symm.trans q))
  rw [← Power.image_iff e,image w,u]

end R5Global.Level
