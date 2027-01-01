import R5ZChainPrefix
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

variable {d u v : ℕ}

theorem bridge (l : endVal d n < u) (k : u < endVal d n+d+3) (a : 0 < v) (b : v ≤ u) :
    ∃ y : GeneratedExpr, y.val.val = sequence d n ++ [u,v] := by
  obtain ⟨t,m⟩ := between d n (u+1) (by omega) k
  let c := (branch d n).val
  have w : len c = 8+n*3 := width d n
  have f : c.val = sequence d n := formula d n
  have r : 0 < len c := by omega
  let p := snoc c r (u-1)
  have g : 0 < len p := by simp [p]
  let s := snoc p g (v-1)
  have e : s.val = sequence d n ++ [u,v] := by
    simp only [s,p,snoc,f,Nat.sub_add_cancel (show 1 ≤ u by omega),Nat.sub_add_cancel a,List.append_assoc];rfl
  have eq : t.val = snoc c r (u-1+1) := by
    apply Subtype.ext;rw [m];simp [snoc,f,Nat.sub_add_cancel (show 1 ≤ u by omega)]
  obtain ⟨h,i,q,y⟩ := snoc_down r (u-1)
  have z : (sequence d n).length = 8+n*3 := by rw [← f];exact w
  have v0 : s.val[len c]? = some u := by rw [e,w,← z,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have v1 : s.val[len c+1]? = some v := by
    rw [e,w,← z,List.getElem?_append_right (Nat.le_succ _),show (sequence d n).length.succ-(sequence d n).length = 1 by omega];rfl
  refine ⟨⟨s,drop_after (by simp [s,p]) r v0 v1 b (by rw [w];exact new_site e l)
    (eq ▸ t.property) q ?_ ?_⟩,e⟩
  · rw [y,← snoc_len c r (u-1)];exact snoc_pre g _
  rw [w];exact prefix_link _ e l

def bridgeWord (d n v : ℕ) := sequence d n ++ [endVal d n+2,v]

theorem bridge_reached (d n v : ℕ) (l : 0 < v) (b : v ≤ d+5) :
    ∃ y : GeneratedExpr, y.val.val = bridgeWord d n v :=
  bridge (by omega) (by omega) l (by have := end_bound d n;omega)

def bridgeNode (d n : ℕ) := (bridge_reached d n (d+5) (by omega) le_rfl).choose

theorem bridge_eq (d n : ℕ) : (bridgeNode d n).val.val = bridgeWord d n (d+5) :=
  (bridge_reached d n (d+5) (by omega) le_rfl).choose_spec

theorem anchor_reached (d n : ℕ) : ∃ y : GeneratedExpr, y.val.val = bridgeWord d n (d+4) :=
  bridge_reached d n _ (by omega) (by omega)
end
end R5ZChain
