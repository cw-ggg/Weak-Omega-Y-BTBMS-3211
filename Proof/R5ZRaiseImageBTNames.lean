import R5ZRaiseImageBTBound
import R5ZRaiseDescBT
/-! 没有可见双裸孩子时，升层各片就是普通片，低册按整头共同压名。 -/
set_option maxHeartbeats 1900000
-- 本模块的普通切口论证据 ../raised-bt-stable/R5ZStableBTNames.lean 改写。
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaiseDescBT R5ZRaisedBT
open R5ZTreeBT (packet packets book depth)
open R5Z.Cantor hiding pair
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
variable {d e y : Forest} {cs ds : List Column} {c : Column} {s t : Forward} {n p : ℕ}
  {f : ℕ → ℕ} {b : Book}

theorem port_none (a : trigger true c = none) : port c = none := by
  cases g : port c with
  | none => rfl
  | some => rw [port_iff.mp g] at a;contradiction

theorem ordinary (h : ClearPairs cs) : read true s n cs = read false s n cs := by
  induction h generalizing s n with
  | nil => rfl
  | @skip p cs _ ih =>
    rw [read_cons,read_cons,show trigger true (bare p) = some p from rfl,
      show trigger false (bare p) = some p from rfl]
    dsimp only
    rw [ih,readLayer,if_pos rfl,peel_cons,if_neg (show bare p ≠ pair p by simp [bare,pair,lowRoot])];rfl
  | @keep c cs g _ _ ir it =>
    rw [read_cons,read_cons,g,trigger_false,port_none g]
    have k : R5ZZoneBTRun.row true s n c = R5ZZoneBTRun.row false s n c := by
      unfold R5ZZoneBTRun.row;congr 1;funext a m;exact ir a m
    unfold R5ZZoneBTRun.row at k
    dsimp only;rw [k,it]

theorem layers (u : Supplied d) (h : ClearPairs d.cols.tail) :
    (lifted d).2 = (values d).map plain := by
  change (read true [none,some 0] 1 d.cols.tail).2 = _
  obtain ⟨cs,k⟩ := u.1.start
  rw [ordinary h,read_names,values_eq,names_eq k,k];rfl

theorem books (u : Supplied d) (h : ClearPairs d.cols.tail) :
    (book d).old = atoms d ∧ (book d).high = [] := by
  have v := Named.covers forest_ready (R5ZTreeBT.input_packets u)
  have q : packets d = (values d).map Named.tail := by
    rw [packets,layers u h,List.map_map];rfl
  constructor
  · rw [v.old,q,List.flatMap_map,← support_eq]
    exact congrArg forests.directory (by change (values d).flatMap (fun x => [x]) = _;simp)
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e m
  obtain ⟨w,k,l⟩ := List.mem_flatMap.mp ((v.high _).mp m)
  rw [q] at k;obtain ⟨x,_,rfl⟩ := List.mem_map.mp k;contradiction

theorem plain_price (v : R5Z.Cantor.Table.Valid B.score b.old) (h : Charged b (plain d) e) :
    R5ZRenameBT.Related b.old (forests.low b.old) d e := by
  obtain ⟨a,z,⟨q,t⟩,_,rfl,val⟩ := h.price
  change Named.Assigned forests b (.tail d) a at q
  obtain ⟨x,rfl⟩ := t d (List.mem_singleton_self _)
  cases q with
  | @tail _ l k =>
    have normal := (forests_ok.read x).1
    have ok := (Table.compressed v normal k).1
    obtain ⟨i,_,r,eq,_⟩ := forests_ok.lower_zone v normal k
    have same : i = z := by
      apply B.unique;rw [r,val]
      change _ = R5Z.Cantor.val _ (R5Z.Cantor.number (R5Z.Cantor.parts l.term))
      rw [ok.rebuild]
    subst i
    refine ⟨⟨x,rfl⟩,⟨z,rfl⟩,((R5Z.Cantor.Across.change k).compose eq).sub ?_⟩
    rintro x y ⟨j,g,rfl⟩
    exact ⟨List.mem_of_getElem? ((Table.lookup v.order).mp g),Option.map_eq_some_iff.mpr ⟨_,g,rfl⟩⟩

end R5ZRaiseImageBT
