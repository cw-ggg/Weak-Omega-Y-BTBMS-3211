import R5ZFeeTipPublic
/-! §7.1 从每个真实未满发出者各份私片的外号和首头上界取得全部私价的查名条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {γ β ν : Type} {A : Table} {i m x f q d j : ℕ} {H : Addr}
    {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {s : Material γ β ν} {K : Packet γ β ν}

def tagNumber (t : Tree γ β) := (ofLex (ofLex t).1).1

def useName (K : Packet γ β ν) (i : ℕ) := ∃ a ∈ (ofLex K).1,
  (ofLex (ofLex (ofLex a).1).1).1 / 2 = i ∨ ∃ t ∈ (ofLex (ofLex a).1).2, tagNumber t / 2 = i

structure TipTable (A : Table) (m : ℕ) (s : Material γ β ν) : Prop where
  listed : ∀ a ∈ (ofLex s).1, ∀ t ∈ head a :: rest a, tagNumber t / 2 ∈ pathOf A m ++ [m]
  first : ∀ u V, (ofLex s).1 = u :: V → ∀ a ∈ V, label a ≤ label u

def TipTables (A : Table) (plus : ℕ → Prop) (z : ℕ → Material γ β ν) :=
  ∀ ⦃f m h⦄, Issuer A f m h → publicAt A m → ¬ plus f → TipTable A m (z f)

variable [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β] [LinearOrder ν] [OrderBot ν]

omit [LinearOrder γ] [OrderBot γ] in
theorem use_bill (u : useName (bill s) i) :
    ∃ a ∈ (ofLex s).1, ∃ t ∈ head a :: rest a, tagNumber t / 2 = i := by
  obtain ⟨a,h,k⟩ := u
  obtain ⟨b,w,rfl⟩ := List.mem_map.mp h
  refine ⟨b,w,?_⟩
  rcases k with y|⟨t,p,rfl⟩
  · exact ⟨_,List.mem_cons_self,y⟩
  simp only [wrap,Private.bill,ofLex_toLex] at p
  split at p
  · exact ⟨_,List.mem_cons_of_mem _ p,rfl⟩
  exact ⟨_,p,rfl⟩

omit [OrderBot γ] [OrderBot β] [OrderBot ν] [LinearOrder ν] in
theorem head_upper {a : Heavy γ β ν} {t : Tree γ β} (l : legal a) (u : t ∈ head a :: rest a) :
    tagNumber t ≤ label a := by
  have k : t ≤ head a := (List.mem_cons.mp u).elim Eq.le (fun y => Desc.le l y)
  have h : (ofLex t).1 ≤ (ofLex (head a)).1 := (Prod.Lex.le_iff.mp k).elim le_of_lt (fun y => y.1.le)
  exact (Prod.Lex.le_iff.mp h).elim le_of_lt (fun y => y.1.le)

theorem TipTable.paid (p : TipTable A m s) (l : Legal s) (u : useName (bill s) i) :
    (i = m ∨ i ∈ pathOf A m) ∧ high i ≤ bill s := by
  obtain ⟨a,h,t,y,rfl⟩ := use_bill u
  have z := p.listed a h t y
  rw [List.mem_append,List.mem_singleton] at z
  refine ⟨z.symm,touches.mpr ?_⟩
  have k := head_upper (l _ h) y
  cases e : (ofLex s).1 with
  | nil => rw [e] at h;contradiction
  | cons b V =>
    rw [e] at h
    have z : label a ≤ label b := (List.mem_cons.mp h).elim (fun w => (congrArg label w).le) (p.first b V e a)
    exact ⟨b,V,rfl,le_trans (b:=label a) (by omega) z⟩

theorem TipTables.local_names (p : TipTables A plus z) (l : ∀ i, Legal (z i)) :
    LocalNames A (sheet plus z) useName := by
  constructor
  · intro i; rintro ⟨_,k,_⟩;contradiction
  · intro m i v
    obtain ⟨a,y,b⟩ := v
    obtain rfl := List.mem_singleton.mp y
    rcases b with b|⟨_,k,_⟩
    · change 2*m/2 = i at b;omega
    contradiction
  intro f m h t e n i v
  exact (p t e n).paid (l f) v
end
end R5Z.Fee.Pieces
