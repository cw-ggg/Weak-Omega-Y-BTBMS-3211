import R5ZHistRunSpan
/-! 低于下一键的查询在上一轮材料中必查。底父链向前走到完整冠，抵达时真实首段仍严格较高。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x y z i p : ℕ} {A B P R T U : Stack} {a b c : Column} {D G V E F : Forest} {s Q : List Key}
    {t : Patch}

def Within (y : ℕ) (V : Forest) := ∀ B c F, Place (y+1) V B c F →
    ∃ p, PhysBT.parent (priceRow (y+1+B.length) c) 0 = some p ∧ y ≤ p

theorem through_crown (l : y ≤ p) (k : p < A.length) (h : Sound A) (s : x < y)
    (top : Over (PhysBT.read A y) x Q) (mid : ∀ z, y < z → z < A.length →
      ∃ q, PhysBT.parent (PhysBT.read A z) 0 = some q ∧ y ≤ q) : Through A x Q p := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    rcases l.eq_or_lt with rfl|l
    · exact .first s top
    obtain ⟨q,e,u⟩ := mid _ l k
    have t : q < p := by
      obtain ⟨v,m,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨a,g,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? m)
      exact h _ k a g
    exact .next t e (ih _ t u (t.trans k))

theorem mark_needed (len : A.length = y+1) (edge : x < y) (t : Within y V) (ord : Rows (y+1) V)
    (v : Place (y+1) V B c F) (h : Sound (A ++ B ++ [c]))
    (e : Over (PhysBT.read A y) x (due (priceRow (A ++ B).length c) i)) : Needed (A ++ B) c i x := by
  obtain ⟨p,g,big⟩ := t _ _ _ v
  rw [← len,← List.length_append] at g
  have l : p < (A ++ B).length := by
    obtain ⟨r,m,rfl⟩ := Option.map_eq_some_iff.mp g
    obtain ⟨a,k,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? m)
    rw [List.length_append,len];exact (ord _ _ _ v).1 _ k
  refine .inr (.inl ⟨_,g,l,through_crown big l (sound_prefix h (List.prefix_append _ _)) edge ?_ ?_⟩)
  · rw [PhysBT.read,List.getElem?_append_left (show y < A.length by omega)];exact e
  intro z a k
  rw [← len] at v
  obtain ⟨P,b,H,m,r,d⟩ := slot_place v (by omega : A.length ≤ z) k.le
  rw [List.getElem?_append_left k] at d
  rw [PhysBT.read,d,Option.getD_some]
  rw [len] at m r
  rw [r];exact t _ _ _ m

theorem column_sound (base : Sound A) (ord : Rows A.length G) (v : Place A.length G B c F) :
    Sound (A ++ B ++ [c]) := by
  intro p l
  rw [List.length_append,List.length_singleton] at l
  rcases lt_or_ge p A.length with k|k
  · rw [List.getElem?_append_left (by rw [List.length_append];omega : p < (A ++ B).length),List.getElem?_append_left k]
    exact base _ k
  obtain ⟨P,a,K,q,r,t⟩ := slot_place v k (Nat.le_of_lt_succ l)
  rw [t,Option.getD_some,r];exact (ord _ _ _ q).1

theorem crown_over (er : Early A.length s) (n : Noninc s) (lt : Q < s) :
    Over (PhysBT.read (installed A b s P) (A.length+1+P.length)) A.length Q := by
  have f : (A ++ [b] ++ P).length = A.length+1+P.length := by simp;omega
  rw [PhysBT.read,installed,← f,read_prefix (List.prefix_refl _),f,PhysBT.row,History.crown,head_relative (by omega) _ er,reply]
  have len : 0 < (bill A.length s).length := by
    simp [bill];exact List.length_pos_iff.mpr (fun e => List.not_lt_nil _ (e ▸ lt))
  refine ⟨(bill A.length s).length-1,fun j h => bill_at _ _ _ (by simpa [bill] using
    (show j < (bill A.length s).length by omega)),?_⟩
  rw [due,Nat.sub_add_cancel len,cutQuery,keys_append,← keys_length (bill A.length s),List.take_left,keys_bill,nu_of_noninc n]
  exact lt

def area (x : ℕ) (t : Patch) := shift (x+1) t.kept.length t.read

def anchor (x : ℕ) (t : Patch) := x+1+t.kept.length

def aboard (A : Stack) (b : Column) (t : Patch) := installed A b t.fee t.kept

theorem anchor_len (A : Stack) (b : Column) (t : Patch) : (aboard A b t).length = anchor A.length t + 1 := by
  simp [aboard,installed,anchor];omega

theorem Write.area_fit (w : Write A b t) (f : Fit (A.length+1) t.before) :
    Fit (anchor A.length t + 1) (area A.length t) := by
  rw [area,anchor,show A.length+1+t.kept.length+1=A.length+1+1+t.kept.length by omega,fit_shift (Nat.le_succ _)]
  exact w.read.fit f

end R5Z.HistRun
