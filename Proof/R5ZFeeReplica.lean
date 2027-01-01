import R5ZFeeRanges
/-! 从一处起连续取同形副列整棵，唯一的区间表与首个停止点。 -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Outer
noncomputable section
variable {A : Table} {x y i j m f r : ℕ} {g h H : Addr} {s : Symbol} {U X Y : Word} {V : List Word}
    {L R : List (ℕ × ℕ)}

inductive Replicas (A : Table) (s : Symbol) : ℕ → List (ℕ × ℕ) → ℕ → Prop where
  | nil {x : ℕ} : records A x ≠ s → Replicas A s x [] x
  | cons {x y z : ℕ} {R : List (ℕ × ℕ)} : RootRange A s x y → Replicas A s y R z → Replicas A s x ((x,y)::R) z

theorem Replicas.unique (p : Replicas A s x L i) (q : Replicas A s x R j) : L = R ∧ i = j := by
  induction p generalizing R with
  | nil n => cases q with
    | nil => exact ⟨rfl,rfl⟩
    | cons a => exact (n a.starts).elim
  | cons a _ ih => cases q with
    | nil n => exact (n a.starts).elim
    | cons b h =>
      obtain rfl := a.unique b
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩

theorem Replicas.end_le (p : Replicas A s x L i) (a : x ≤ A.n) : x ≤ i ∧ i ≤ A.n ∧ records A i ≠ s := by
  induction p with
  | nil n => exact ⟨le_rfl,a,n⟩
  | cons b _ ih =>
    obtain ⟨t,w⟩ := ih b.bound
    exact ⟨b.nonempty.le.trans t,w⟩

theorem replicas (o : A.Ordered) (n : s ≠ []) (e : after A f = splice s V X) (p : Spread s V X) :
    Replicas A s (f+1) (ranges (f+1) V) (f+1+(unroll s V).length) := by
  induction V generalizing f with
  | nil =>
    apply Replicas.nil
    intro u
    have t := List.exists_mem_of_ne_nil _ (show records A (f+1) ≠ [] by rw [u];exact n)
    obtain ⟨a,v⟩ := t
    have l := Table.bound ((has _).mp v).bit
    rw [splice_nil,after_cons l,u] at e
    exact lt_irrefl _ (p.exit _ _ e.symm)
  | cons U V ih =>
    obtain ⟨a,b⟩ := spread_range o e p
    have k := ih b p.drop
    rw [Nat.add_right_comm (f+1) U.length 1] at k
    change Replicas A s _ ((f+1,f+1+1+U.length)::ranges _ _) _
    have z : f+1+(unroll s (U::V)).length = f+1+1+U.length+(unroll s V).length := by
      simp only [unroll,List.flatMap_cons,List.length_append,List.length_cons];omega
    rw [z];exact .cons a k

def rawRanges (A : Table) (f m : ℕ) (h : Addr) := ranges (f+1) (mirrors A f m h)

def rawStop (A : Table) (f m : ℕ) (h : Addr) := f+1 + (unroll (mirror f m h) (mirrors A f m h)).length

theorem raw_ranges (o : A.Ordered) (t : after A f < limit f m h) :
    Replicas A (mirror f m h) (f+1) (rawRanges A f m h) (rawStop A f m h) := by
  obtain ⟨_,e,p⟩ := mirrors_spec t
  exact replicas o (by simp [mirror]) e p

theorem mirrored_sections (p : LastPaid A r m H) (b : Band A H r g) (v : 0 < g.deg)
    (u : Quiet A r r ground (initial H r)) : mirrors A (r+1) r g = sections A r H := by
  obtain ⟨X,a,s⟩ := mirrors_spec ((direct_test p b v).mp u)
  obtain ⟨_,e⟩ := sections_spec p (v.trans_le (b.le p)) u
  have t : mirror (r+1) r g = sep H r := by rw [mirror,raised_one p b v];rfl
  rw [t] at a s
  exact ((show Segment A r H (mirrors A (r+1) r g) X from ⟨a,s⟩).unique e).1

theorem raw_post (p : LastPaid A r m H) (b : Band A H r g) (v : 0 < g.deg)
    (u : Quiet A r r ground (initial H r)) : rawStop A (r+1) r g = post A r H := by
  rw [rawStop,mirrored_sections p b v u,mirror,raised_one p b v];rfl
end
end R5Z.Fee
