import R5ZTreeYOrdered
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZTreeY
open R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}
open R5ZZoneYRun
variable {pre u₀ v₀ : Word} {g₀ : Zones}

theorem clear_after (eq : t.val = pre ++ u₀ ++ v₀) (c : Clear t pre.length)
    (b : Above m u₀) (f : R5ZZoneYRun.Stop m v₀) : Clear t (pre ++ u₀).length := by
  intro i x k a r u
  have n : pre.length ≤ (pre ++ u₀).length := by simp
  rcases lt_or_ge i pre.length with z|z
  · exact c k z (n.trans r) u
  have y : m < num t.val i := by
    rw [eq,num,List.getElem?_append_left a,List.getElem?_append_right z,
      List.getElem?_eq_getElem (by rw [List.length_append] at a;omega)]
    exact b _ (List.getElem_mem _)
  have h := larger ((code_order t).interval u a r)
  cases v₀ with
  | nil =>
    obtain ⟨_,o⟩ := u;have := bound o;rw [code_n,len,eq,List.append_nil] at this;omega
  | cons v l => rw [at_append eq] at h;have := f v rfl;omega

theorem hole_packet (b : Input t) (q : Failure.Local (code t) 2)
    (eq : t.val = fullHead pre ++ (emit (.hole m bs w) ++ l))
    (f : 4 ∈ pre) (a : Above 4 (emit (.hole m bs w) ++ l))
    (c : Clear t (fullHead pre).length) (k : R5ZZoneYRun.Valid true m bs w)
    (o : owner (fullHead pre) (leading m bs) = some m) :
    Sorted bs ∧ ∀ z ∈ bs, Internal z ∧ z < t.val.drop 2 := by
  by_cases e : bs = []
  · rw [e];exact ⟨.nil,by simp⟩
  obtain ⟨_,⟨r,h⟩,_⟩ := k.data
  rw [leading,if_neg e] at h o
  have v := a (m+2) (by rw [h];simp)
  obtain ⟨n,g,y,_⟩ := owner_data f v
  obtain rfl := Option.some.inj (y.symm.trans o)
  have z : t.val = ([1,2] ++ pre) ++ (n+2) :: (r ++ l) := by rw [eq,h];rfl
  obtain ⟨i,j,l₀,r₀,_,s⟩ := owner_at g z (by decide)
  have i₀ : 2 ≤ i := by
    by_contra! m
    obtain rfl : i = 1 := by omega
    have y : num t.val 1 = 2 := by rw [z];rfl
    omega
  exact packet b q i₀ l₀ r₀ (fun _ _ a h k => c a (h.trans_lt l₀) k) s k.pieces
    (l:=lowOut n w ++ l) (by rw [eq,emit,List.append_assoc,List.append_assoc];rfl)

theorem all_packets (b : Input t) (q : Failure.Local (code t) 2)
    (k : Legal true (fullHead pre) g₀) (eq : t.val = fullHead pre ++ render g₀)
    (f : 4 ∈ pre) (a : Above 4 (render g₀)) (c : Clear t (fullHead pre).length) :
    ∀ m ds v, Cell.hole m ds v ∈ g₀ → Point v ∧ Sorted ds ∧ ∀ z ∈ ds, Internal z ∧ z < t.val.drop 2 := by
  induction g₀ generalizing pre with
  | nil => simp
  | cons cell g ih =>
    cases k with
    | @keep _ _ x m o h rest =>
      rw [render_keep] at eq a
      obtain ⟨n,g,y,_⟩ := owner_data f (a _ List.mem_cons_self)
      obtain rfl := Option.some.inj (y.symm.trans o)
      have s := skipped g (z:=[1,2]) eq (by decide) (by change n+2 < x at h;omega)
      have v := skip_clear b.strong c (by simp [fullHead]) s
      have z := ih (pre:=pre ++ [x]) rest (by rw [eq];simp [fullHead])
        (List.mem_append_left _ f) (fun _ y => a _ (.tail _ y)) (by
          rw [show (fullHead (pre ++ [x])).length = (fullHead pre).length+1 by simp [fullHead]];exact v)
      simpa using z
    | @hole _ _ m ds v h o s rest =>
      rw [render_hole] at eq a
      have e := hole_packet b q eq f a c h o
      rw [←List.append_assoc] at eq
      have z := ih (pre:=pre ++ emit (.hole m ds v)) rest eq (List.mem_append_left _ f)
        (above_append.mp a).2 (clear_after eq c h.data.1 s)
      intro i bs w j
      rcases List.mem_cons.mp j with j|j
      · cases j;exact ⟨h.point,e⟩
      exact z _ _ _ j

theorem holes (i : Internal w) (m : ℕ) (ds : Blocks) (v : Word)
    (mem : Cell.hole m ds v ∈ atHead true w) :
    Point v ∧ Sorted ds ∧ ∀ z ∈ ds, Internal z ∧ z < w ∧ treeHead z ≤ treeHead w := by
  obtain ⟨g,e,k,y⟩ := actual i true
  obtain ⟨d,t,r,q⟩ := i
  have b := input_raw r d
  have h : Clear t 3 := by
    intro a _ l j _ _;obtain rfl : a = 2 := by omega
    exact (slot_four b.strong b.first).1
  have a : Above 4 (render g) := by obtain ⟨_,f,z⟩ := d;cases (List.cons.inj (f.symm.trans y)).2;exact z
  have u := all_packets (pre:=[4]) b q k (by rw [r,y];rfl) List.mem_cons_self a h m ds v (by
    rw [e] at mem;simpa [R5ZZoneYRun.front] using mem)
  rw [r] at u
  refine ⟨u.1,u.2.1,?_⟩
  intro z j
  obtain ⟨d₀,k₀⟩ := u.2.2 z j
  exact ⟨d₀,k₀,mono_head d₀ ⟨d,t,r,q⟩ (show z < w from k₀).le⟩
end R5ZTreeY
