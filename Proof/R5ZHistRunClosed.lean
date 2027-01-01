import R5ZHistRunMark
/-! 按真实相邻列检查最低回复，可以删去任意完整前段，或拼接两个分别完成的段。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x z p : ℕ} {A B P U R T : Stack} {a b c : Column} {D V : Forest}

theorem public_pop (l : p < A.length) (v : Public (A ++ B) p) : Public A p := by
  induction v with
  | stop => exact .stop
  | next h f _ ih =>
    rw [PhysBT.read,List.getElem?_append_left l] at f
    exact .next h f (ih (h.trans l))

def Next (A : Stack) (a : Column) (T : Stack) :=
  ∀ b, Public (A ++ [a]) A.length → nextMin A.length a = some b →
      ∃ r U, T = r::U ∧ single b ≤ single r

theorem seal_cons : Sealed A (forest (a::T)) ↔
    Slots A a ∧ Next A a T ∧ Sealed (A ++ [a]) (forest T) := by
  constructor
  · rintro ⟨l,s⟩
    refine ⟨fun e m => by simpa using s [] a T rfl e m,?_,.node ?_ ?_⟩
    · intro b pub n
      exact l [] a T b rfl (by simpa using (Agree.refl _).public_tail (by simp) pub T) n
    · intro P c U b f active step
      rw [List.length_append,List.length_singleton,show A.length + 1 + P.length = A.length + (a::P).length by simp;omega] at step active
      rw [List.append_assoc,List.singleton_append] at active
      exact l (a::P) c U b (by rw [f];rfl) active step
    intro P c U f e m
    simpa using s (a::P) c U (by rw [f];rfl) e m
  rintro ⟨h,g,⟨l,s⟩⟩
  refine .node ?_ ?_
  · intro P c U b f pub n
    cases P with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj f
      exact g _ (public_pop (by simp) (B := T) (by simpa using pub)) n
    | cons d P =>
      obtain ⟨rfl,k0⟩ := List.cons.inj f
      exact l P c U b k0 (by simpa [Nat.add_assoc,Nat.add_comm 1] using pub)
        (by simpa [Nat.add_assoc,Nat.add_comm 1] using n)
  intro P c U f e m
  cases P with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj f
    simpa using h e m
  | cons d P =>
    obtain ⟨rfl,k0⟩ := List.cons.inj f
    simpa using s P c U k0 e m

theorem seal_empty (A : Stack) : Sealed A Tree.empty :=
  .node (by simp [Local]) (by simp)

theorem seal_drop (h : Sealed A (forest (P ++ R))) : Sealed (A ++ P) (forest R) := by
  induction P generalizing A with
  | nil => simpa using h
  | cons c P ih => simpa using ih (seal_cons.mp h).2.2

theorem seal_join (h : Sealed A (forest P)) (s : Sealed (A ++ P) (forest R)) :
    Sealed A (forest (P ++ R)) := by
  induction P generalizing A with
  | nil => simpa using s
  | cons c P ih =>
    obtain ⟨u,v,f⟩ := seal_cons.mp h
    refine seal_cons.mpr ⟨u,?_,ih f (by simpa using s)⟩
    intro b q k
    obtain ⟨d,T,rfl,l⟩ := v b q k
    exact ⟨_,_,rfl,l⟩

theorem agree_seal (h : Agree A B) (v : Sealed A V) : Sealed B V := by
  induction v generalizing B with
  | @node A R l _ ih =>
    refine .node ?_ ?_
    · intro P c T b f y m
      have u := ((agree_converse h).append R).public_tail
        (by rw [f];simp : B.length+P.length < (B ++ R).length) y []
      rw [List.append_nil,← h.size] at u
      rw [← h.size] at m;exact l P c T b f u m
    intro P c T f e k
    exact ih P c T f e k ((h.append _).append _)

end R5Z.HistRun
