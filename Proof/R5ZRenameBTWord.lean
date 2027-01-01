import R5ZRenameBTJoint

/-! 词中所有字母共用同一去重表。 -/
set_option maxHeartbeats 1700000
namespace R5ZRenameBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5Z.Cantor
open R5Z.Cantor.Codec (forests forest_ready forests_ok)
open scoped Ordinal


variable {S : List Forest} {f : Map} {x y a b d : Forest}

def book (xs : List Forest) := forests.directory (xs.flatMap values)

variable {xs ys : List Forest}

theorem book_sub (m : d ∈ xs) : atoms d ⊆ book xs := by
  intro b k
  rw [← support_eq,Codec.directory,Table.inside] at k
  obtain ⟨z,l,e⟩ := k
  obtain ⟨q,t,rfl⟩ := List.mem_map.mp l
  exact Table.inside.mpr ⟨_,List.mem_map_of_mem (List.mem_flatMap.mpr ⟨d,m,t⟩),e⟩

theorem book_valid (u : ∀ x ∈ xs, Supplied x) : Table.Valid B.score (book xs) := by
  apply forest_ready.valid
  intro z m
  obtain ⟨x,k,l⟩ := List.mem_flatMap.mp m
  exact native (u _ k) _ l

theorem parallel (u : ∀ x ∈ xs, Supplied x) (s : ∀ x ∈ xs, atoms x ⊆ S)
    (v : Table.Valid B.score S) (h : On S f) :
    ∃ ys, xs.mapM (R5ZZoneBTRun.rename f) = some ys ∧ List.Forall₂ (Result S f) xs ys := by
  induction xs with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons x xs ih =>
    obtain ⟨y,p⟩ := actual h v (u _ (.head _)) (s _ (.head _))
    obtain ⟨ys,e,g⟩ := ih (fun _ m => u _ (.tail _ m)) (fun _ m => s _ (.tail _ m))
    refine ⟨y::ys,?_,.cons p g⟩
    rw [List.mapM_cons,p.run,e];rfl

theorem descending (v : Table.Valid B.score S) (h : On S f)
    (p : List.Forall₂ (Result S f) xs ys) : Desc xs ↔ Desc ys := by
  induction p with
  | nil => rfl
  | cons l t ih =>
    unfold Desc at *
    rw [List.pairwise_cons,List.pairwise_cons,ih]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro r b m
      obtain ⟨a,k,c⟩ := Table.memberRight t m
      exact not_lt.mp (mt (l.cmp c h v).lt.mpr (r _ k).not_gt)
    intro r a m
    obtain ⟨b,k,c⟩ := Table.memberLeft t m
    exact not_lt.mp (mt (l.cmp c h v).lt.mp (r _ k).not_gt)

theorem word (u : ∀ x ∈ xs, Supplied x) (o : Desc xs) (n : xs ≠ []) :
    let S := book xs
    ∃ ys, xs.mapM (R5ZZoneBTRun.rename (forests.low S)) = some ys ∧
      List.Forall₂ (Result S (forests.low S)) xs ys ∧ Desc ys ∧ R5ZBTMaterial.TableTest ys ∧
      (Image ys ↔ ∀ y ∈ ys, Permit y) := by
  have v := book_valid u
  have h := On.low v
  obtain ⟨ys,e,p⟩ := parallel u (fun _ m => book_sub m) v h
  have d := (descending v h p).mp o
  have a (y) (m : y ∈ ys) : DoubleBlock y ∧ FiniteLeaves y := by
    obtain ⟨x,k,r⟩ := Table.memberRight p m
    exact ⟨(shape r (u _ k).1).1,finite_low r⟩
  cases ys with
  | nil => cases p;contradiction
  | cons y ys =>
    have b := automatic d (fun _ m => (a _ m).1) (fun _ m => (a _ m).2)
    refine ⟨_,e,p,d,b,?_⟩
    rw [R5ZBTFirst.ordinary_image,and_iff_right d,and_iff_left b]
    exact forall_congr' fun _ => forall_congr' fun m => permit_iff (a _ m).1
end R5ZRenameBT
