import R5ZFeeNameGate
/-! 新增的间隙名如能在副列付款，则旧根也能付款，故最后一个可用名恰为移号像。 -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {q d x y i u v m f n : ℕ} {g h H : Addr}
local notation "μ" => push q d

theorem greatest_map {σ : ℕ → ℕ} {X Y : List ℕ} (a : X.Pairwise (· < ·)) (b : Y.Pairwise (· < ·))
    (r : StrictMono σ) (k : ∀ i ∈ X, σ i ∈ Y) (v : ∀ j ∈ Y, ∃ i ∈ X, j ≤ σ i) :
    Y.getLast? = X.getLast?.map σ := by
  by_cases e : X = []
  · have t : Y = [] := List.eq_nil_iff_forall_not_mem.mpr fun j m => by
      obtain ⟨_,c,_⟩ := v j m;rw [e] at c;contradiction
    rw [t,e];rfl
  have t := List.ne_nil_of_mem (k _ (List.getLast_mem e))
  rw [List.getLast?_eq_some_getLast e,List.getLast?_eq_some_getLast t,Option.map_some,Option.some.injEq]
  obtain ⟨i,u,w⟩ := v _ (List.getLast_mem t)
  exact le_antisymm (w.trans (r.monotone ((a.imp (fun g => g.le)).rel_getLast u)))
    ((b.imp (fun g => g.le)).rel_getLast (k _ (List.getLast_mem e)))

variable (w : Window A B q d g) (s : Anchors A) (o : A.Ordered) (p : 2 ≤ q)
    (e : publicRow ≤ g) (pub : publicAt A q) (k : q ≤ m) (l : u+1 ≤ q+d) (a : A ground m (u+1))
include w s o p e k l a

theorem body_moved (i : ℕ) : μ i ∈ bodyNames B (μ m) (u+d) ↔ i ∈ bodyNames A m u := by
  have y := k.trans_lt (Table.lt a)
  have n := Nat.lt_succ_of_le l
  have v := w.slide.carry n a
  rw [ground_map (by omega),push_right y.le,Nat.add_right_comm u 1 d] at v
  rw [body_parent s o a,body_parent (s.same w.same (p.trans_lt w.last.earlier)) w.ord v,
    (pushMono q d).le_iff_le,(pushMono q d).injective.eq_iff]
  refine and_congr_right fun t => ?_
  rw [public_name w p (fun _ => e) (t.trans ((Table.lt a).le.trans l))]
  have b : B secondRow (μ i) (u+d+1) ↔ A secondRow i (u+1) := by
    rw [Nat.add_right_comm u d 1,← push_right y.le (d:=d)]
    exact ⟨fun b => w.slide.reflect n (by rw [second_fixed p];exact b),fun b => by
      have t := w.slide.carry n b;rw [second_fixed p] at t;exact t⟩
  rw [b]

include pub

theorem body_top : (bodyNames B (μ m) (u+d)).getLast? = (bodyNames A m u).getLast?.map (μ) := by
  have y := k.trans_lt (Table.lt a)
  have n := Nat.lt_succ_of_le l
  apply greatest_map ((extended_path A m).filter _) ((extended_path B (μ m)).filter _) (pushMono q d)
    (fun i t => (body_moved w s o p e k l a i).mpr t)
  intro j t
  rcases lt_or_ge j q with z|z
  · have u0 := (body_moved w s o p e k l a j).mp (by rw [push_left z];exact t)
    exact ⟨j,u0,(push_left z).symm.le⟩
  rcases le_or_gt (q+d) j with h|h
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ j)
    have u0 := push_right (d:=d) (by omega : q ≤ i)
    exact ⟨i,(body_moved w s o p e k l a i).mp (by rw [u0];exact t),u0.symm.le⟩
  have r : Round (μ) secondRow secondRow := by
    have u := Round.same (pushMono q d) second_valid
    rw [second_fixed p] at u;exact u
  have g0 : Group (μ) q j := ⟨h.le.trans_eq (push_at q d).symm,
    fun ⦃_⦄ v => (push_left v).trans_lt (v.trans_le z)⟩
  have b : B secondRow j (u+d+1) := of_decide_eq_true (List.mem_filter.mp t).2
  rw [Nat.add_right_comm u d 1,← push_right y.le (d:=d)] at b
  exact ⟨q,(body_parent s o a).mpr ⟨k,(w.slide.project n y g0 r b).2,.inl pub⟩,
    h.le.trans_eq (push_at q d).symm⟩
end
end R5Z.Fee.Pieces
