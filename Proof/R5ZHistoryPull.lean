import R5ZHistoryLaunch
/-! 一次真实撤保护。写出的新段由上取、补全决定，所取首列按真实位置核对。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x z : ℕ} {A P B W : Stack} {D H F : Forest} {s Q : List Key} {c v : Column}

def FirstPay (x : ℕ) (D : Forest) (Q : List Key) :=
  ∃ v L, D = forest (v::L) ∧ Pays (priceRow (x+1) v) x Q

def Band (x : ℕ) (s : List Key) (A : Stack) :=
  ∀ P v W, A = P ++ v::W → Above x s (x+1+P.length) v

def crown (x : ℕ) (c : Column) (s : List Key) (P : Stack) := headColumn x (x+1+P.length) c s

theorem old_tail (a : Earlier x c) (s : List Key) :
    ∀ v ∈ rest (priceRow x c) s, v.1 < x := by
  intro v m
  obtain ⟨u,k,rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop m)
  exact a u k

theorem crown_below (a : Earlier x c) (n : Noninc (tokens (priceRow x c)))
    (er : Early x s) (ns : Noninc s) (P : Stack) : Below x s (x+1+P.length) (crown x c s P) := by
  have l := old_tail a s
  rw [Below,crown,head_relative (by omega) _ er,reply]
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    rw [List.pairwise_append]
    refine ⟨List.pairwise_map.mpr (ns.imp ?_), (List.pairwise_map.mp n).drop,?_⟩
    · intro u v h;exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,h⟩)
    intro u m v k
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact Prod.Lex.le_iff.mpr (.inl (l _ k))
  · intro y m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m; exact le_rfl
    exact (l y m).le
  rintro ⟨i,f,h⟩
  have le : i < (bill x s).length := by
    by_contra! bad
    have y := f _ bad
    rw [PhysBT.parent,List.getElem?_append_right le_rfl,Nat.sub_self] at y
    obtain ⟨u,m,rfl'⟩ := Option.map_eq_some_iff.mp y
    exact (l _ (List.mem_of_getElem? m)).ne rfl'
  have eq : amount (bill x s) = s := by rw [amount,keys_bill,nu_of_noninc ns]
  apply h.not_ge
  apply le_trans (cutQuery_mono _ le)
  rw [cutQuery,keys_append,← keys_length (bill x s),List.take_left]
  exact eq.le

theorem first_band (a : Band x s P) (er : Early x s) (c : Column) (W : Stack)
    (first : ∀ v V, P = v::V → Earlier (x+1) v) :
    FirstPay x (forest (P ++ crown x c s P :: W)) s := by
  cases P with
  | nil =>
    exact ⟨_,_,rfl,s,List.prefix_iff_eq_take.mpr (by
      simp only [crown,List.length_nil,Nat.add_zero];rw [head_relative (by omega) _ er,reply,List.take_left]),le_rfl⟩
  | cons v P =>
    obtain ⟨n,p,h,l,f⟩ := a [] _ _ rfl
    obtain ⟨u,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨k,t,rfl⟩ := Option.map_eq_some_iff.mp (List.getElem?_map (f := fun q : ℕ × Forest =>
      (q.1,relKey (x+1) q.2)) |>.symm.trans e)
    have down := first _ _ rfl k (List.mem_of_getElem? t)
    obtain ⟨U,q,r⟩ := over_bill n (f (by simp only;omega))
    exact ⟨_,_,rfl,U,q,r.le⟩

/-- 只保留证明办理时点所用的资料。右边 V 在相邻坐标中，
    重新改到读入时的原位置后是首列后的真实前段。后续低段允许删除或保留。 -/
structure Pull (A : Stack) (c : Column) (s : List Key) (D H : Forest) : Prop where
  earlier : Earlier A.length c
  sorted : Noninc (tokens (priceRow A.length c))
  early : Early A.length s
  noninc : Noninc s
  high : two < s
  gate : port (priceRow A.length c) s = true
  split : ∃ P V B Y Z : Stack,
    D = forest (P ++ (crown A.length c s P :: ((shift (A.length+1) P.length (forest V)).cols ++ Y))) ∧
    H = forest (B ++ Z) ∧ Band A.length s P ∧ Band A.length s B ∧
    (∀ v W, P = v::W → Earlier (A.length+1) v) ∧
    Closes (A ++ [c]) (project A.length (forest V)) (forest B) ∧ forest P < forest B

theorem Pull.before (a : Pull A c s D H) : FirstPay A.length D s := by
  obtain ⟨P,V,B,Y,Z,e,_,b,_,f,_⟩ := a.split
  rw [e];exact first_band b a.early _ _ f

theorem Pull.undo (a : Pull A c s D H) : UndoAt A.length s D H := by
  obtain ⟨P,V,B,Y,Z,e,t,_,b,_,_,l⟩ := a.split
  refine ⟨P,B,_,Z,e,t,l,b P,?_⟩
  intro v W eq
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  exact crown_below a.earlier a.sorted a.early a.noninc _

end R5Z.History
