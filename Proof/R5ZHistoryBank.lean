import R5ZHistoryActual
/-! 较早根的历史按实际变动键读取。碰到新根本次已办额，改查 y 的高体。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x w i : ℕ} {X A B U : Stack} {a b c : Column} {s Q : List Key} {L : Log}
    {D H F V G J : Forest}

theorem zero_after (F : Forest) (u : ∀ e ∈ L, s < e.1) : history F L s = F := by
  have k : L.filter (fun e => decide (e.1 ≤ s)) = [] := List.filter_eq_nil_iff.mpr
    (fun e m => by rw [decide_eq_true_eq];exact (u e m).not_ge)
  rw [history,k];rfl

theorem Schedule.at_key (u : Schedule A a D L H) (m : (s,F) ∈ L) : history D L s = F := by
  induction u with
  | nil => contradiction
  | @more t D Y H L k b _ ih =>
    rcases List.mem_cons.mp m with e|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [history_take D F L le_rfl];exact zero_after F b
    rw [history_take D Y L (b _ m).le];exact ih m

def Booked (x w : ℕ) (s : List Key) (G : Forest) (L : Log) :=
  x = w → ∃ F, (s,F) ∈ L ∧ G.cols <+: F.cols

theorem stored (u : Schedule X a D L H) (b : Booked X.length w s G L) (e : X.length = w)
    (l : s ≤ Q) : G ≤ history D L Q := by
  obtain ⟨F,m,v⟩ := b e
  refine le_trans ?_ (u.mono l)
  rw [u.at_key m]
  cases G;cases F
  obtain ⟨T,r⟩ := v
  change _ ++ T = _ at r
  simp only [Tree.cols] at r
  rw [← r,board_le];simp [board,R5Z.OY.pre_le]

/-- 两种旧比较各自在真实被取高段的栈上。第一种可借右侧低段，第二种留在历史时点。 -/
structure Archive (x : ℕ) (D : Forest) (L : Log) (A : Stack) (b : Column) (s : List Key)
    (V : Forest) : Prop where
  prior : ∀ U c J i, Place (receive A b s).length V U c J →
    Exit (receive A b s ++ U) c i x → PhysBT.Bound x D L (receive A b s ++ U) c i J
  own : x = A.length → ∀ U c J i, Place (receive A b s).length V U c J →
    Exit (receive A b s ++ U) c i (A.length+1) →
    ∃ W, J ≤ shift (A.length+1) ((receive A b s ++ U).length-(A.length+1)) (forest (V.cols ++ W))

theorem crown_length (A B : Stack) (b : Column) (s : List Key) :
    (crowned A b s B).length = (A ++ [b] ++ B).length + 1 := by
  simp [crowned];omega

theorem outgoing (A B U : Stack) (b : Column) (s : List Key) (v : Aligned A.length B U) :
    (receive A b s ++ U).length = (A ++ [b] ++ B).length + 1 := by
  rw [← crown_length A B b s];simp [receive,crowned,v.length_eq]

theorem pull_exit (r : Root A.length s (A ++ [b] ++ B) (crowned A b s B))
    (hx : x ≤ A.length) (e : Exit (A ++ [b] ++ B) c i x) (v : Aligned A.length B U)
    (m : Shield (crowned A b s B) (receive A b s ++ U) (move A.length 1 c) i) :
    Exit (receive A b s ++ U) (move A.length 1 c) i
      (dest A.length x s (due (priceRow (A ++ [b] ++ B).length c) i)) := by
  have y := r.exit hx e
  apply shield_exit (aligned_compatible (receive A b s) v) m _ y
  have l : dest A.length x s (due (priceRow (A ++ [b] ++ B).length c) i) < (receive A b s).length := by
    rw [dest];simp [receive];split <;> omega
  unfold crowned receive at *
  rw [PhysBT.read,PhysBT.read,List.getElem?_append_left l,List.getElem?_append_left l]

/-- 实际历史作右界的移位退回。 -/
theorem early_window (hx : x ≤ A.length) (early : ∀ e ∈ L, Early x e.1)
    (v : Aligned A.length B U) (b : Column) (s : List Key)
    (old : PhysBT.Bound x D L (receive A b s ++ U) (move A.length 1 c) i J) :
    J ≤ shift A.length 1 (Window x D L (A ++ [b] ++ B) c i) := by
  have l : A.length ≤ (A ++ [b] ++ B).length := by simp
  rw [PhysBT.Bound,outgoing A B U b s v,moved_inner 1 l,moved_due,fees,
    frozen 1 hx _ _ early,← gap_comp 1 hx l] at old
  exact old

theorem own_window (v : Aligned A.length B U) (b : Column) (s : List Key)
    (g : Closes (A ++ [b]) (project A.length V) G) (h : G ≤ history D L (due (priceRow (A ++ [b] ++ B).length c) i))
    (pos : Place (receive A b s).length V U (move A.length 1 c) J)
    (old : ∃ W, J ≤ shift (A.length+1) ((receive A b s ++ U).length-(A.length+1)) (forest (V.cols ++ W))) :
    J ≤ shift A.length 1 (Window A.length D L (A ++ [b] ++ B) c i) := by
  obtain ⟨W,k⟩ := old
  rw [outgoing A B U b s v,Nat.add_sub_add_right] at k
  obtain ⟨t,j,p⟩ := pos
  exact (project_le _ _ _).mp ((p.project_same W _ _ k).trans (shift_le_shift_D3 _ _ (g.ext.trans h)))

end R5Z.History
