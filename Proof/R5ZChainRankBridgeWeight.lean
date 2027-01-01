import R5ZChainRankBridgeSplit

/-! 九位词及其真支在下标 4 处的局部权等于总秩。删除冠后可直接取强代表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZChain.RankBridge
open OmegaY.Normalization Scale OmegaY.Expansion Dynamics
open R5Z.Letter
open OmegaY.PTO (rho)
open Ordinal
open scoped Ordinal
variable {d : ℕ} {v : GeneratedExpr} {w : List ℕ}

theorem last_gap (d : ℕ) : d+5+H d+1 < Vlast d := by
  have := hb d;unfold Vlast;omega

def head (d : ℕ) := [1,d+3,H d,H d+1,2,d+5,d+5+H d,Vlast d]

def low (d : ℕ) := [1,2,d+5,d+5+H d,Vlast d]

theorem low_strong {s : Expr} (e : s.val = low d ++ w) (h : ∀ i ∈ w, 4 ≤ i) : Strong s := by
  have := last_gap d
  have p : ∀ i ∈ s.val.drop 2, 4 ≤ i := by
    rw [e];simp [low];exact ⟨by omega,by omega,h⟩
  refine ⟨⟨⟨_,by rw [e];rfl⟩,?_⟩,by rw [len,e,List.length_append];simp [low];omega,?_⟩
  · have q : 1 ∉ w := fun a => (by decide : ¬4 ≤ 1) (h 1 a)
    simp [e,low,q];omega
  intro i a b
  apply p
  have r : s.val[i] ∈ s.val.drop i := by rw [List.drop_eq_getElem_cons b];exact List.mem_cons_self
  apply List.mem_of_mem_drop (i:=i-2)
  rw [List.drop_drop,Nat.add_sub_of_le a];exact r

theorem factors (e : v.val.val = head d ++ w) (h : ∀ i ∈ w, 4 ≤ i) :
    ∃ (a : GeneratedExpr) (s : Expr), a.val.val = front d ∧ s.val = low d ++ w ∧
      Strong s ∧ Relative s ∧ rho a < rank s ∧ rho v = rank s := by
  have := hb d;have := last_gap d
  have b : R5Global.Atom (R5Z.Roots.raw v) := by
    have q : 1 ∉ w := fun a => (by decide : ¬4 ≤ 1) (h 1 a)
    simp [R5Z.Roots.raw,e,head,R5Global.Atom,q];omega
  have r : 4 < len v.val := by simp [len,e,head]
  obtain ⟨a,s,g,i,_,p,z⟩ := R5Z.Roots.cut b (by decide : 0 < 4) r.le (fun j => by
    have y : v.val.val[4]? = some 2 := by rw [e];rfl
    rw [List.getElem?_eq_getElem j] at y;exact Option.some.inj y)
  rw [R5Z.Roots.raw,R5Z.Roots.raw,e] at g
  rw [R5Z.Roots.raw,e] at i
  change a.val.val = front d at g
  change s.val = low d ++ w at i
  have u := low_strong i h
  obtain ⟨t,f,_⟩ := open_exists (front_high g)
  obtain ⟨j,k,o⟩ := (open_iff (front_high g) a.property).mp f
  have l : rho a < rank s := by
    rw [← generated_rank,← o,(spec t).2.1,rank_iff j.toThin k u.toThin p]
    change Earlier t.val s.val
    rw [front_digits g a.property f,i]
    exact .cons (.cons (.cons (.cons (.rel (last_gap d)))))
  refine ⟨a,s,g,i,u,p,l,?_⟩
  have f₁ : ω ^ rho a = rho a := by rw [← generated_rank];exact ((front_high g).epsilon a.property).2
  have f₂ := u.fixed
  have q : rho a + rank s = rank s := by
    have j := isPrincipal_add_omega0_opow (rank s);rw [f₂] at j;exact j.add_eq_right l
  rw [z,← f₁,← f₂,← opow_add,q,f₂]
end R5ZChain.RankBridge
