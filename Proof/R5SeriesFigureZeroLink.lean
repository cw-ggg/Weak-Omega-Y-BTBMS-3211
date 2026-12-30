import R5SeriesFigureZeroSupport

/-! 指标的局部底行连通性恰要求最初的 2 以后不再出现 2。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Series.Figure.Gate.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Global.Level (Slice)
open R5Global.Power (down real_down pre)
open R5Global.Exponents (Shift)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Affine (num num_take)
open Ordinal
open scoped Ordinal
variable {K i j n a x : ℕ} {A B C : Table} {h : Addr} {u v : GeneratedExpr} {z t : Cut} {p q : Data}

def Clean (s : List ℕ) := 2 ∉ s.drop 3
instance (s : List ℕ) : Decidable (Clean s) := by unfold Clean;infer_instance

theorem clear_iff {s : List ℕ} : Clean s ↔ ∀ i, 2 < i → i < s.length → num s i ≠ 2 := by
  unfold Clean
  constructor
  · intro h i l m w
    rw [num,List.getElem?_eq_getElem m,Option.getD_some] at w
    exact h (List.mem_iff_getElem.mpr ⟨i-3,by rw [List.length_drop];omega,
      by simp only [List.getElem_drop,show 3+(i-3)=i by omega,w]⟩)
  intro h m
  obtain ⟨i,l,d⟩ := List.mem_iff_getElem.mp m
  rw [List.getElem_drop] at d
  rw [List.length_drop] at l
  exact h (3+i) (by omega) (by omega) (by rw [num,List.getElem?_eq_getElem (by omega),Option.getD_some];exact d)

noncomputable section

theorem peak (s : Slice K (board v)) (w : (board v).n = i+1) (l : 2 ≤ i)
    (g : ∀ {h k}, 2 ≤ k → ¬ board v h k i) : (board v).Peak i G 0 := by
  refine ⟨(s.attached le_rfl (by decide) l (by omega)).mpr ⟨rfl,rfl⟩,?_⟩
  intro h k t
  obtain ⟨rfl,rfl⟩ := (s.attached (Nat.zero_le _) (lt_of_not_ge fun l => g l t) l (bound t)).mp t
  exact ⟨le_rfl,fun _ => le_rfl⟩

theorem linked (s : Slice K (board v)) (c : Clean v.val.val) : Linked (board v) 2 (board v).n := by
  intro i l w
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases active_or (board v) 2 i with b|⟨g,k,d,t⟩
    · let u : GeneratedExpr := ⟨_,v.property.take (i+1)⟩
      have h : board u = (board v).take (i+1) := code_take _ _
      have q : (board u).n = i+1 := by rw [h,take_n,min_eq_left w]
      have z := peak (v:=u) (K:=K) (by rw [h];exact Shift.cut s (by omega)) q l.le (by
        rw [h];exact fun {_ _} l r => b l (take_bit.mp r).2)
      apply False.elim
      apply clear_iff.mp c i l (w.trans_eq (code_n _))
      rw [← num_take _ (Nat.lt_succ_self i)]
      exact Move.two (s:=u.val) ((code_n _).symm.trans q) z
    rcases d.eq_or_lt with rfl|d
    · have k : board v G 0 2 := (s.attached le_rfl (by decide) le_rfl (l.trans w)).mpr ⟨rfl,rfl⟩
      exact Table.lower t (Loc.of_bit k) (minG t)
    exact Table.trans (ih k (Table.lt t) d ((Table.lt t).trans w)) t (minG t)

theorem clean (s : Slice K (board v)) (c : Linked (board v) 2 (board v).n) : Clean v.val.val := by
  rw [clear_iff]
  intro i l w e
  let u : GeneratedExpr := ⟨_,v.property.take (i+1)⟩
  have m : i < (board v).n := w.trans_eq (code_n _).symm
  have h : board u = (board v).take (i+1) := code_take _ _
  have q : (board u).n = i+1 := by rw [h,take_n,min_eq_left m]
  have d : Slice K (board u) := by rw [h];exact Shift.cut s (by omega)
  have t : board u G 2 i := by rw [h];exact take_bit.mpr ⟨Nat.lt_succ_self _,c l m⟩
  obtain ⟨g,a,p⟩ := (split_last (board u) i).resolve_left fun r => r t
  have b := (d.cross (by decide : 0 < 1)).active p le_rfl t
  obtain ⟨u',f⟩ := real_down d.real q p
  obtain ⟨r,n,y,_,z⟩ := Affine.reduce ((code_n u.val).symm.trans q) p
  obtain rfl : r = u'.val := code_injective (y.trans f.symm)
  have k : Attached (board u') 0 2 := by rw [f];exact down d.attached p b
  have e' : num u.val.val i = 2 := (num_take _ (Nat.lt_succ_self i)).trans e
  have x := attached_lower k l.le (by unfold len at n;omega)
  omega

theorem clean_iff (q : Short K (raw v z)) :
    Clean v.val.val ↔ Linked (board v) 2 (board v).n :=
  ⟨linked (slice q).1,clean (slice q).1⟩

theorem live (q : Short K (raw v z)) (c : Clean v.val.val) :
    ∃ u : GeneratedExpr, Slice K (board u) ∧ (board u).n = (board v).n + 1 ∧
      (board u).take (board v).n = board v ∧ (board u).Peak (board v).n G 2 ∧
      u.val.val = v.val.val ++ [3] ∧ wt 2 (board u) = R z * ω := by
  obtain ⟨A,s,w,e,r⟩ := space q ((clean_iff q).mp c)
  obtain ⟨u,rfl⟩ := s.real
  have t : OmegaY.Expansion.Dynamics.take u.val (board v).n = v.val := by
    apply code_injective;rw [code_take];exact e
  have l : u.val.val.length = (board v).n+1 := (code_n _).symm.trans w
  have d : num u.val.val (board v).n = 3 := by
    rw [Affine.base (s:=u.val) l (by decide : 0 < 2) r,top_two s.attached (r.left.trans r.bound)]
  refine ⟨u,s,w,e,r,?_,?_⟩
  · have h := All.take_digit (s:=u.val.val) (i:=(board v).n) (by omega)
    rw [← l,List.take_length,d,show u.val.val.take (board v).n = v.val.val from congrArg Subtype.val t] at h
    exact h
  rw [wt_single r w (s.cross (by decide)),e,(slice q).2.1]

end
end R5Series.Figure.Gate.Zero
