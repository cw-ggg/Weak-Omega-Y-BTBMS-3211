import R5ZRenameBTRelative

/-! 普通双裸块与实头的换名入口。 -/
set_option maxHeartbeats 1700000
namespace R5ZRenameBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5Z.Cantor
open R5Z.Cantor.Codec (forests forest_ready forests_ok)
open scoped Ordinal


variable {S : List Forest} {f : Map} {x y a b d : Forest}

theorem read_empty (u : DoubleBlock d) (t : FiniteLeaves d) : readSupport d = [] := by
  unfold readSupport
  cases e : (atoms d).getLast? with
  | none => rfl
  | some a =>
    change above d (scanLetters a) = []
    have m : a ∈ atoms d := List.mem_of_mem_getLast? e
    have w := (above_least u m).not_gt
    obtain ⟨i,rfl⟩ := t _ m
    rw [above,finite_scan,List.replicate_succ,List.takeWhile_cons,if_neg (by simpa using w)]

theorem renamed (u : Supplied x) (h : On (atoms x) f) :
    ∃ y, Result (atoms x) f x y ∧ DoubleBlock y ∧ (Supplied y ↔ Local y) ∧
      (RealHead x → (RealHead y ↔ Local y)) := by
  obtain ⟨y,r⟩ := single_map u h
  obtain ⟨p,t⟩ := shape r u.1
  have v := r.relative (valid (R5ZBTMaterial.standard u)) h u
  exact ⟨y,r,p,v,fun a => ⟨fun b => v.mp b.1,fun b => ⟨v.mpr b,t a.2⟩⟩⟩

theorem compressed (u : Supplied x) :
    ∃ y, lower x = some y ∧ Result (atoms x) (forests.low (atoms x)) x y ∧
      atoms y = (List.range (atoms x).length).map R5ZFan.finite ∧
      R5ZZoneBTRun.rename (forests.high (atoms x)) y = some x ∧ lower y = some y ∧ y ≤ x ∧
      DoubleBlock y ∧ R5ZBTMaterial.TableTest [y] ∧ readSupport y = [] ∧
      (Supplied y ↔ Local y) ∧ (Image [y] ↔ Local y) ∧
      (Local y → strictSupport y = []) ∧ (RealHead x → (RealHead y ↔ Local y)) := by
  obtain ⟨y,l,c,n,e,b⟩ := R5ZZoneBTRun.compressed u
  have r := lowered u l
  obtain ⟨p,t⟩ := shape r u.1
  have s := finite_low r
  have a := read_empty p s
  have k := valid (R5ZBTMaterial.standard u)
  have v := r.relative k (On.low k) u
  exact ⟨y,l,r,e,b,compact c.regular n _ e,result_le k r,p,single p s,a,v,(permitted p s).trans v,
    fun g => (R5ZBTMaterial.strict (v.mpr g)).trans a,
    fun g => ⟨fun k => v.mp k.1,fun k => ⟨v.mpr k,t g.2⟩⟩⟩

theorem compressed_mount (u : Mounted x) : ∃ y, lower x = some y ∧ Supplied y ∧ Image [y] := by
  obtain ⟨a,p,g,rfl⟩ := u
  obtain ⟨y,l,r,_⟩ := compressed (mounted_supplied g)
  exact ⟨y,l,mount_low p r⟩

theorem relative_word {xs : List Forest} (u : ∀ x ∈ xs, Supplied x) (o : Desc xs) (n : xs ≠ []) :
    let S := book xs
    ∃ ys, xs.mapM (R5ZZoneBTRun.rename (forests.low S)) = some ys ∧
      List.Forall₂ (Result S (forests.low S)) xs ys ∧ Desc ys ∧ R5ZBTMaterial.TableTest ys ∧
      (Image ys ↔ ∀ y ∈ ys, Local y) := by
  obtain ⟨ys,e,p,d,t,k⟩ := word u o n
  refine ⟨ys,e,p,d,t,k.trans (forall_congr' fun y => forall_congr' fun m => ?_)⟩
  obtain ⟨x,g,r⟩ := Table.memberRight p m
  have h := u x g
  exact (permit_iff (shape r h.1).1).symm.trans
    (r.relative (book_valid u) (On.low (book_valid u)) h)
end R5ZRenameBT
