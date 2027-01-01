import R5ZHZYBareGap
/-! 最高字母一旦出现就收列。这个逐列条件恰好判定裸尾的开初段。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5ZHZYBare
open R5ZHZYPhys BTBMS BTBMS.Scan BTBMS.Closure
open R5ZFullPairRank (dst target array stripe)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5Z.Phys (board_lt board tokens)
noncomputable section

theorem bare_physical (n : ℕ) : P 1 0 (A n).val.val := by
  suffices h : All 1 0 0 (A n).val.val from ⟨first (std_inL (A n).val.property) h,h⟩
  rw [rawA,array,all_cons,node]
  refine ⟨⟨by simp [letters,Fits],by simp⟩,?_⟩
  intro j C e
  obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp (by rwa [List.getElem?_map] at e)
  obtain rfl : j = k := by
    obtain ⟨l,eq⟩ := List.getElem?_eq_some_iff.mp hk
    rw [List.getElem_range] at eq;exact eq
  rw [show 0+1+j=j+1 by omega]
  change Good 1 0 (j+1) [(j,S (j+1))]
  constructor
  · change Fits 1 0 [relKey (j+1) (S (j+1))]
    rw [rel_S,Fits.full];trivial
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact double _ 0 _

theorem before {E : Forest} (s : IsStd E) (l : E < target 0 false) : P 1 0 E := by
  rw [← R5ZFullPairRank.raw] at l
  let x : Cut := ⟨⟨E,s⟩,l.trans (dst 0 false).property⟩
  obtain ⟨n,ns,t⟩ := addressed (dst 0 false) x ((R5TriProbe.compare _ _).mpr l)
  rw [R5TriProbe.follow_cons,R5PointAnchor.expand,Option.bind_some] at t
  exact (path (A n).val.property (bare_physical n) _ t).2

theorem first_zero {E : Forest} (s : IsStd E) {j p : ℕ} {H : Forest} {C : Column}
    (e : E.cols[j]? = some ((p,H)::C)) : p < j := by
  have a : E.entryAt ⟨⟨[],j⟩,0⟩ = some (p,H) := by
    rw [Tree.entryAt,show E.colAt ⟨[],j⟩ = _ from e];rfl
  simpa [ColAddr.num] using parent_lt_num_of_condV (std_inL s).1 a

theorem physical_iff {E : Forest} (s : IsStd E) : P 1 0 E ↔ E < target 0 false := by
  refine ⟨?_,before s⟩
  intro h
  obtain ⟨(_|⟨c,cs⟩)⟩ := E
  · exact Forest.empty_lt (by simp [target,Tree.empty])
  cases c with
  | cons a c => exact (Nat.not_lt_zero _ (first_zero s (j:=0) (p:=a.1) (H:=a.2) rfl)).elim
  | nil =>
    cases cs with
    | nil => exact (board_lt _ _).mpr (.cons .nil)
    | cons c cs =>
      cases c with
      | nil => exact (board_lt _ _).mpr (.cons (.rel (List.nil_lt_cons ..)))
      | cons a c =>
        obtain ⟨p,H⟩ := a
        have bound := first_zero s (j:=1) (p:=p) (H:=H) rfl
        obtain rfl : p = 0 := by omega
        have chk : Fits 1 0 (letters 1 ((0,H)::c)) := h.2 ⟨[],1⟩ _ rfl
        have l := height chk (0,H) List.mem_cons_self
        apply (board_lt _ _).mpr
        apply List.Lex.cons
        apply List.Lex.rel
        change H ≤ S 1 at l
        rcases l.lt_or_eq with l|rfl
        · exact List.Lex.rel (Prod.Lex.right _ l)
        rw [letters,List.map_cons] at chk
        change Fits 1 0 (relKey 1 (S 1)::letters 1 c) at chk
        rw [rel_S,Fits.full,Fits.zero] at chk
        obtain rfl : c = [] := by simpa [letters] using chk.1
        exact List.Lex.cons .nil
end
end R5ZHZYBare
