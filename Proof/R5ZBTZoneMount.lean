import R5ZBTZoneFamily

/-! 在 L 后接双裸与整片弱区。用 mixed 的原生支和开口下移，而无须一般拼接假设。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTZone
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT
open R5WReselectReview (Cut)
open R5Global.Ordinary (Clean)
open R5Series (Socket.run Socket.out)
open R5Series.Figure.Gate (fill filled moved stripPort)
open R5PointAnchor (code J L child mixed mixed_cols code_J code_L)
open R5TriProbe (R)
variable {x : Cut} {c : Column} {F : Forest}

def mount (v : Forest) : Forest := .node (doubleRoot :: (shift 0 2 v).cols.map (fill 1))

theorem mixed_step (n : ℕ) : code (child mixed (n+1)) =
    R5Series.Socket.out (code J).columns 2 (code (child mixed n)) := by
  have j : (code J).columns = [.nil,R5PointAnchor.high,R5PointAnchor.duo] := by rw [code_J,code_L];rfl
  have l : (code J).columns.length = 3 := by rw [j];rfl
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [mixed_cols,← l,R5PointAnchor.recursion j, l,← mixed_cols,
    R5Series.Socket.out_cols,R5Series.Socket.run,R5Series.Socket.full (R5PointAnchor.ready_mixed n),l]

theorem placed (u : R x < R mixed) : ∃ b : Cut, R b < R mixed ∧
    code b = R5Series.Socket.out (code J).columns 2 (code x) := by
  obtain ⟨n,l⟩ := R5PointAnchor.cofinal u
  obtain ⟨b,j,k⟩ := R5Series.Rows.shrink (by rw [code_J,code_L];exact Nat.lt_succ_self 2) (mixed_step n) l
  exact ⟨b,j.trans_lt (R5PointAnchor.smaller R5PointAnchor.mixed_live.ne _),k⟩

theorem mount_column (c : Column) : Tree.mapCol (shiftVal 1 1) (fill 1 (Tree.mapCol (shiftVal 0 2) c)) =
    fill 2 (Tree.mapCol (shiftVal 0 3) c) := by
  cases c with
  | nil => rfl
  | cons a cs =>
    rw [fill,if_neg (by simp [treeMapCol_eq_map]),fill,if_neg (by simp [treeMapCol_eq_map]),treeMapCol_map]
    rfl

theorem mount_raw (F : Forest) : adjoin L.val.val (mount F) =
    Tree.node (J.val.val.cols ++ (shift 0 3 F).cols.map (fill 2)) := by
  have k : J.val.val = double L.val.val := R4Validity.enc_injective
    (code_J.trans (enc_double L.val.val).symm)
  have len : L.val.val.cols.length = 2 := rfl
  cases F with
  | node cs =>
    rw [k,double,Tree.cols,adjoin,len,mount,ker_shift_node,ker_shift_node,ker_shift_node,Tree.cols,
      Tree.cols,Tree.cols,List.map_cons,double_shift,List.append_assoc]
    simp only [List.singleton_append,List.map_map,Function.comp_def,show 2-1=1 from rfl,mount_column]

theorem mount_code (x : Cut) : R4Validity.enc (adjoin L.val.val (mount x.val.val)) =
    R5Series.Socket.out (code J).columns 2 (code x) := by
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  have l : (code J).columns.length = 3 := by rw [code_J,code_L];rfl
  rw [mount_raw,R5Series.Socket.out_cols,R5Series.Socket.run,l,moved,R4Validity.columns,Tree.cols,
    List.map_append,List.map_map,R4Validity.columns (shift 0 3 x.val.val),List.map_map]
  rw [← R4Validity.columns J.val.val,← show code J = _ from rfl]
  exact congrArg ((code J).columns ++ ·) (List.map_congr_left (l:=(shift 0 3 x.val.val).cols) fun c _ => filled c 2)

theorem filled_body (cs : List Column) (m : c ∈ (cs.map (Tree.mapCol (shiftVal 0 2))).map (fill 1)) :
    stays 1 c = true := by
  obtain ⟨b,k,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp k
  cases a with
  | nil => rfl
  | cons a cs => cases a;simp [fill,treeMapCol_eq_map,stays,shiftVal]

theorem mount_double (F : Forest) : DoubleBlock (mount F) := by
  cases F with
  | node cs =>
    refine ⟨rfl,?_⟩
    rw [mount,Tree.cols,List.tail_cons,ker_shift_node,Tree.cols]
    exact fun _ m => filled_body cs m

theorem left_leaf : leaf L.val.val := (leaf_iff _).mpr R5PointAnchor.seed_fixed

theorem left_high : doubleRoot ∉ L.val.val.cols := by
  change doubleRoot ∉ (R5TriProbe.L 1).cols
  decide +kernel

theorem mount_admission (u : R x < R mixed) :
    ∃ b : Cut, Admission L b (mount x.val.val) ∧ R b < R mixed := by
  obtain ⟨b,l,g⟩ := placed u
  have w : b.val.val = adjoin L.val.val (mount x.val.val) :=
    R4Validity.enc_injective (g.trans (mount_code x).symm)
  have q := encode_append (x:=b) (ws:=[mount x.val.val]) left_leaf.1 left_high
    (by simpa [Word] using mount_double x.val.val) (by
      rw [w,adjoin,Tree.cols,emit_cons,show ∀ i, emit i [] = [] from fun _ => rfl,List.append_nil])
  refine ⟨b,⟨left_leaf.1,⟨q.1,?_⟩,w⟩,l⟩
  intro e;have z := q.2.2;rw [e] at z;contradiction

theorem mount_direct (h : Clean x) : mount x.val.val = direct x.val.val := by
  obtain ⟨cs,e,t⟩ := clean_cols h
  have i (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  have no : ((body x.val.val).cols.map (fill 1)) = (body x.val.val).cols := by
    refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
    intro c m
    have v := (body_col h m).1
    exact if_neg (by intro k;rw [k] at v;contradiction)
  rw [mount,direct,← i x.val.val,e,ker_shift_node,Tree.cols,List.map_cons,List.map_cons]
  rw [body,e,List.tail_cons,ker_shift_node,Tree.cols] at no
  rw [body,Tree.cols,List.tail_cons,ker_shift_node,Tree.cols]
  rw [no];rfl

theorem strip_fill (c : Column) : stripPort 1 (fill 1 (Tree.mapCol (shiftVal 0 2) c)) =
    Tree.mapCol (shiftVal 0 2) c := by
  cases c with
  | nil => rfl
  | cons e cs => cases e;simp [stripPort,fill,treeMapCol_eq_map,shiftVal]

theorem undo_fill (F : Forest) : rename 2 1 ((shift 0 2 F).cols.map (fill 1)) = F := by
  have i (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  have k : (((shift 0 2 F).cols.map (fill 1)).map (stripPort 1)) = (shift 0 2 F).cols := by
    cases F;rw [ker_shift_node,Tree.cols];simp only [List.map_map,Function.comp_def,strip_fill]
  rw [rename,k,i,shift,treeMap_map,show (· - 2) ∘ shiftVal 0 2 = id by funext a;simp [shiftVal],treeMap_id]

theorem mount_names (u : 0 < R x) : names (mount x.val.val) = [x.val.val] := by
  obtain ⟨cs,e⟩ := start u
  let ds := (cs.map (Tree.mapCol (shiftVal 0 2))).map (fill 1)
  have t : (shift 0 2 x.val.val).cols.map (fill 1) = bare 1 :: ds := by
    have i (B : Forest) : Tree.node B.cols = B := by cases B;rfl
    rw [← i x.val.val,e,ker_shift_node];rfl
  have k : ds.takeWhile (stays 1) = ds := by
    simpa using List.takeWhile_append_of_pos (p:=stays 1) (l₁:=ds) (l₂:=[]) (fun _ m => filled_body cs m)
  have z : ds.dropWhile (stays 1) = [] := by
    simpa [k] using List.takeWhile_append_dropWhile (l:=ds) (p:=stays 1)
  rw [names_eq (cs:=bare 1 :: ds) (by rw [mount,Tree.cols,t]),unfold_scan]
  change value 2 1 ds :: scan _ (ds.dropWhile (stays 1)) = _
  rw [z,unfold_scan,step,value,segment,k,← t,undo_fill]
end R5ZBTZone
