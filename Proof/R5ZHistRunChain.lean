import R5ZHistRunPaid
/-! 新 K 的旧父是供应列本身。旧宿主都严格早于它。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {w d x y z i p q : ℕ} {a b c l : Column} {G H J K : Forest} {P R T A : Stack} {M : List ℕ}

theorem floor_paid {j : ℕ} (e : relKey (z+1) H = floorFee j z) :
    Paid ((z+1)::M) (z+1+1) H := by
  have eq : H = mount (z+1) (floorFee j z) := by
    rw [← e];exact ((mount_relative _ 0 H).trans (shift_zero _ H)).symm
  rw [show H = forest (List.replicate j (pair (z+1) (z+1)) ++ [pair (z+1) z]) from
      cols_inj (by rw [eq,floor_cols];rfl)]
  refine .node ?_
  intro P c T k
  have m : c ∈ List.replicate j (pair (z+1) (z+1)) ++ [pair (z+1) z] := by rw [k];simp
  obtain ⟨q,t,rfl⟩ : ∃ q, z ≤ q ∧ c = pair (z+1) q := by
    rcases List.mem_append.mp m with y|y
    · exact ⟨_,Nat.le_succ _,(List.mem_replicate.mp y).2⟩
    exact ⟨_,le_rfl,List.mem_singleton.mp y⟩
  refine ⟨?_,by simp [pair,paid_empty]⟩
  intro x u i f
  obtain ⟨v,g,rfl⟩ := Option.map_eq_some_iff.mp f

  have l := (List.getElem?_eq_some_iff.mp g).1
  change i < 2 at l
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact le_of_lt (show ([Tree.empty] : List Key) < two from List.cons_lt_cons_iff.mpr (.inr ⟨rfl,List.nil_lt_cons _ _⟩))
  exact le_rfl

theorem next_ticket (l : ∀ x ∈ M, x < z) (h : Ticket M z c) (e : nextMin z c = some a) : Ticket M (z+1) a := by
  have m : (closeLevel z c)[0]? = some a := by rw [close_eq,e];rfl
  refine ⟨fun x u => next_light (l x u) (h.1 _ u) e,?_⟩
  rintro ⟨p,F⟩ v
  rcases chain_height m v with ⟨_,_,k,rfl⟩|⟨q,j,g,t,f⟩
  · have y := (paid_shift (d := 1) (Nat.le_succ z)).mpr (h.2 _ k)
    have eq : M.map (shiftVal z 1) = M := by
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro x m;rw [shiftVal,if_neg (l _ m).not_ge];rfl
    rw [List.map_cons,eq,show shiftVal z 1 z=z+1 by rw [shiftVal,if_pos le_rfl]] at y
    exact y
  obtain rfl : q = z := le_antisymm t g
  exact floor_paid f

theorem min_paid (l : ∀ x ∈ M, x < z) (h : Ticket M z c) : Paid M z (forest (c :: closeLevel z c)) := by
  induction m : debt (priceRow z c) using Nat.strongRecOn generalizing z c with
  | ind i ih =>
    rw [close_eq,paid_cons]
    refine ⟨h,?_⟩
    cases e : nextMin z c with
    | none => exact paid_empty _ _
    | some a => exact ih _ ((debt_min e).trans_eq m) (fun _ g => Nat.lt_succ_of_lt (l _ g)) (next_ticket l h e) rfl

theorem last_ticket (base : w < z) (small : ∀ x ∈ M, w < x ∧ x < z) (k : Last w l p J q H c R)
    (old : Ticket (M.map (shiftVal w 1)) (z+1) (move w 1 l ++ (q,H)::c)) (f : Finish A J K)
    (inner : Paid (z::M) (z+1) K) : Ticket M z (l ++ [(p,K)]) := by
  constructor
  · intro x m
    obtain ⟨u,v⟩ := small _ m
    have g := old.1 _ (List.mem_map_of_mem m)
    rw [shiftVal,if_pos u.le] at g
    exact last_light u v k f g
  rintro ⟨d,V⟩ m
  rcases List.mem_append.mp m with y|y
  · apply (paid_shift (w := w) (d := 1) (by omega)).mp
    rw [List.map_cons,show shiftVal w 1 z=z+1 by rw [shiftVal,if_pos base.le]]
    exact old.2 (shiftVal w 1 d,shift w 1 V) (List.mem_append.mpr (.inl
      (by rw [move,mapCol_eq_map];exact List.mem_map.mpr ⟨_,y,rfl⟩)))
  rw [List.mem_singleton.mp y];exact inner

end R5Z.HistRun
