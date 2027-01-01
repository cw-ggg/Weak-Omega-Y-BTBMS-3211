import R5ZRaiseGridY
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRaiseImageY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push pull)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZTreeY R5ZRaisedY R5ZRaiseGridY
variable {s t : Expr} {i j k : ℕ} {g h : Addr}
local notation "μ" => push 2 1
local notation "ν" => pull 2 1

/-- 重复行号 1，列号 2 则保留原来的第 2 列。 -/
def rowIndex (i : ℕ) := if i = 2 then 1 else ν i

def copy (s : Expr) : Bits := fun g i j =>
  i < j ∧ ∃ h, g = h.map (μ) ∧ (code s) h (rowIndex i) (ν j)

theorem idx (i : ℕ) : rowIndex i = if i < 2 then i else i-1 := by
  rw [rowIndex,pull_eq];split_ifs <;> omega

theorem retreat (i : ℕ) : ν (μ i) = i := by
  rw [pull_eq];unfold push;split_ifs <;> omega

theorem idx_back (i : ℕ) : rowIndex (μ i) = i := by
  rw [idx];unfold push;split_ifs <;> omega

theorem mapped : copy s (g.map (μ)) i j ↔ i < j ∧ (code s) g (rowIndex i) (ν j) := by
  refine and_congr_right fun _ => ⟨?_,fun a => ⟨_,rfl,a⟩⟩
  rintro ⟨h,u,v⟩;rwa [(Addr.strict (pushMono 2 1)).injective u]

theorem correspondence : copy s (g.map (μ)) (μ i) (μ j) ↔ (code s) g i j := by
  rw [mapped,idx_back,retreat,and_iff_right_of_imp (fun b => pushMono 2 1 (lt b))]

theorem first (v : Input s) (k : j ≤ 2) : copy s g i j ↔ (code s) g i j := by
  have y {h : Addr} (a : i < j) (b : (code s) h i j) : h.map (μ) = h := by
    rcases early v (by omega : i < 2) b with rfl|rfl <;> rfl
  constructor
  · rintro ⟨a,h,rfl,b⟩
    rw [idx,if_pos (by omega),pull_eq,if_pos (by omega)] at b
    rwa [y a b]
  intro b
  have a := lt b
  exact ⟨a,_,(y a b).symm,by rw [idx,if_pos (by omega),pull_eq,if_pos (by omega)];exact b⟩

theorem copy_loc (a : Loc (code s) i h) : Loc (copy s) (μ i) (h.map (μ)) := by
  refine ⟨(Addr.map_valid (pushMono 2 1)).mpr a.valid,?_⟩
  rcases a.atCol with k|⟨P,d,rfl,p⟩
  · left;rw [Addr.q_map (Table.pos k),correspondence];exact k
  right;refine ⟨P.map (μ),d,rfl,?_⟩
  rcases p with rfl|b
  · exact .inl rfl
  right;rw [Addr.q_map (Table.pos b),correspondence];exact b

theorem original_loc (a : Loc (copy s) (μ i) h) :
    ∃ g, h = g.map (μ) ∧ Loc (code s) i g := by
  have aux {b : Addr} (t : copy s b b.q (μ i)) : ∃ g, b = g.map (μ) ∧ (code s) g g.q i := by
    obtain ⟨_,g,rfl,u⟩ := t
    rw [Addr.q_map (Table.pos u),idx_back,retreat] at u
    exact ⟨_,rfl,u⟩
  rcases a.atCol with k|⟨P,d,rfl,p⟩
  · obtain ⟨g,rfl,b⟩ := aux k;exact ⟨_,rfl,Loc.of_bit b⟩
  rcases p with rfl|b
  · exact ⟨Addr.sky.tip i d,rfl,Loc.head _ _ _⟩
  obtain ⟨g,rfl,y⟩ := aux b
  exact ⟨g.tip i d,rfl,(Addr.map_valid (pushMono 2 1)).mp a.valid,.inr ⟨_,_,rfl,.inr y⟩⟩

theorem small (v : Input s) (b : (code s) h 1 j) : (code s) h 1 2 ∧ h.map (μ) = h ∧ h ≤ second := by
  have f := slot_four v.strong v.first
  rcases early v (by decide : 1 < 2) b with rfl|rfl
  · exact ⟨lower f.1 (loc b) gap.le,rfl,gap.le⟩
  exact ⟨f.1,rfl,le_rfl⟩

theorem shape (v : Input s) (a : copy s h i j) : Loc (copy s) i h ∧ i < j := by
  obtain ⟨k,g,rfl,b⟩ := a
  refine ⟨?_,k⟩
  by_cases l : i = 2
  · subst i
    obtain ⟨m,e,_⟩ := small v b
    rw [e]
    exact ⟨valid b,.inl ((first v le_rfl).mpr (root m))⟩
  rw [rowIndex,if_neg l] at b
  have y := copy_loc (loc b);rwa [unshift l] at y

theorem low_loc (v : Input s) (b : Loc (copy s) 2 g) (k : g ≤ second) : (code s) g 1 2 := by
  rcases b.atCol with y|⟨P,d,rfl,r⟩
  · have a := (first v le_rfl).mp y
    exact lower (slot_four v.strong v.first).1 (by
      rcases early v (lt a) a with rfl|rfl
      · exact base_loc v.strong.toThin (Nat.one_lt_two.trans v.strong.wide)
      exact Loc.head _ _ _) k
  rcases r with rfl|r
  · exact (next_gap.not_ge (((bare_mono 2).monotone (Nat.zero_le d)).trans k)).elim
  have a := (first v le_rfl).mp r
  have z := (Addr.permits_iff (Table.pos a)).mp b.valid.2.2
  rcases early v (lt a) a with rfl|rfl <;> exact (Nat.not_lt_zero _ z).elim

theorem lower_bit (v : Input s) (a : copy s h i j) (b : Loc (copy s) i g) (k : g ≤ h) : copy s g i j := by
  obtain ⟨l,u,rfl,w⟩ := a
  by_cases z : i = 2
  · subst i
    obtain ⟨_,e,h⟩ := small v w
    rw [e] at k
    have q := low_loc v b (k.trans h)
    exact ⟨l,g,(small v q).2.1.symm,lower w (loc q) k⟩
  rw [rowIndex,if_neg z] at w
  obtain ⟨x,rfl,q⟩ := original_loc (i:=ν i) (by rwa [unshift z] : Loc (copy s) (μ (ν i)) g)
  exact mapped.mpr ⟨l,by rw [rowIndex,if_neg z];exact lower w q ((Addr.strict (pushMono 2 1)).le_iff_le.mp k)⟩
end R5ZRaiseImageY
