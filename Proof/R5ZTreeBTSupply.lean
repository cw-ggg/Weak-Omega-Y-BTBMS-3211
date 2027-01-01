import R5ZTreeBTCut
import R5ZTreeBTOrder
set_option maxHeartbeats 1800000
namespace R5ZTreeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t a b : T} {es : List Forest}

namespace Site
open R5ZBTAdmit
variable {x y : Cut} {o z a b : ColAddr} {A F G : Forest} {i k q j : ℕ} {W : List Key}
variable (u : Site x z p d)
open R5ZPaste
include u

theorem above (s : Strong x.val.val) (b : Strong y.val.val) (l : x.val.val < y.val.val)
    (h : doubleRoot ∉ y.val.val.cols) : Native (adjoin y.val.val d) := by
  obtain ⟨t,e,r⟩ := high_cover b h u.block ((u.first s).trans (l.le.trans (prefix_le (List.prefix_append _ _))))
  have pre : (double y.val.val).cols <+: (R5PointAnchor.child t (adjoin y.val.val d).cols.tail.length).val.val.cols := by
    obtain ⟨cs,g,_⟩ := clean_cols ((strong_raw _).mp b).1
    have j : 0 < (adjoin y.val.val d).cols.tail.length := by
      have a := (R5ZBTAdmit.front u.block y.val.val).length_le
      rw [double,Tree.cols,List.length_append,List.length_singleton] at a
      have h := R5ZBTAdmit.positive b
      unfold Present at h;rw [List.length_tail];omega
    obtain ⟨m,q⟩ := Nat.exists_eq_succ_of_ne_zero j.ne'
    rw [grows b e,q,Function.iterate_succ_apply',grow,double,Tree.cols,g,List.tail_cons]
    exact ⟨_,by simp; rfl⟩
  by_contra f
  obtain ⟨y',w,m⟩ := (miss_iff r).mp f
  have fr : (double y.val.val).cols <+: y'.val.val.cols := by
    have v := (prefix_le (R5ZBTAdmit.front u.block y.val.val)).trans_lt m.1
    rcases w.eq_or_lt with g|g
    · rw [g];exact pre
    obtain ⟨vs,e0⟩ := pre
    rw [← node_cols (R5PointAnchor.child t (adjoin y.val.val d).cols.tail.length).val.val,← node_cols y'.val.val,← e0,board_lt] at g
    rw [← node_cols (double y.val.val),← node_cols y'.val.val,board_lt] at v
    obtain ⟨ds,o,_⟩ := board_interval v.le g
    exact ⟨ds,o.symm⟩
  obtain ⟨c,k,p,up,cap,no⟩ := missed_cap (u.legal b) m
  rw [← cap] at fr
  apply no
  rcases side y.val.val c with g|⟨a,rfl⟩
  · have v := fr.length_le
    rw [double,Tree.cols,List.length_append,List.length_singleton] at v
    exact (Nat.not_succ_le_self _ (v.trans (left_short g up))).elim
  apply u.at_site s b l up (by rw [cap];exact std_inL y'.val.property)
  intro z e
  subst k
  rw [zero_addr z,first_spot] at up fr
  have a := (litCap_colAt_self up).1
  obtain ⟨ds,g⟩ := fr
  rw [outer,Tree.colAt,Tree.forestAt,Option.bind_some,← g,double,Tree.cols,List.append_assoc,
    List.getElem?_append_right le_rfl,Nat.sub_self,List.take_zero,List.nil_append] at a
  simp [doubleRoot,lowRoot] at a

open R5WEqualityWindow (term forest earlier cofinal) in
theorem supply (s : Strong x.val.val) : Supplied d := by
  obtain ⟨n,_,_,l⟩ := cofinal x
  let y : Cut := ⟨term n,earlier n⟩
  have b : Strong y.val.val ∧ doubleRoot ∉ y.val.val.cols := by
    change Strong (term n).val ∧ doubleRoot ∉ (term n).val.cols
    rw [forest,List.replicate_succ]
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · rw [R4Validity.columns];rfl
    · simp [R4Validity.columns,Tree.cols];intro e;cases e
    · simp [Tree.cols,lowRoot,Tree.empty]
    simp [Tree.cols,doubleRoot,lowRoot]
  exact ((install_iff b.1 u.block).mp (u.above s b.1 l b.2)).1
end Site

theorem children (u : Supplied d) : Desc (layer d).kids ∧ Native (layer d).val ∧
    ∀ e ∈ (layer d).kids, Supplied e ∧ RealHead (head e) ∧ e < d ∧ head e ≤ head d := by
  obtain ⟨x,h,o,p,v⟩ := found u
  refine ⟨(kids u).1,v.last h,fun e m => ?_⟩
  obtain ⟨⟨_,_,g⟩,t⟩ := v.kids m
  have r := g.supply h
  exact ⟨r,real_head r,t,(data r).mono (data u).toRead t.le⟩
end R5ZTreeBT
