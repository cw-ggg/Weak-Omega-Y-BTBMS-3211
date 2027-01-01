import R5ZPhysShape

/-! 单槽及整层截短不产生空列，故 `Closes` 的输入可以由实际底体自动产生。 -/
set_option autoImplicit false
namespace R5Z.Phys.Protect
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT R5Z.Guard
variable {g : Port} {m : Scope} {H F E : Forest} {p j k n : ℕ} {c : ColAddr} {e : EntryAddr}
  {X : Stack} {v : Column} {Y Z : Fees Forest} {L T : Ledger}

def Holds (g : Port) (n : ℕ) := ∀ (m : Scope), m.good g.x → ∀ (H G : Forest),
  Formed H → (protect g n m).cut H = some G → Formed G

theorem slot_form (h : m.good g.x) (old : Holds g n) (v : Column) (u w : Fee Forest)
    (a : Formed (ofLex u).2) (r : (payment g m (protect g n m.inner) v).cut u = some w) :
    Formed (ofLex w).2 := by
  change ((inside g m (protect g n m.inner) v (ofLex u).1).cut (ofLex u).2).map (fee (ofLex u).1) = _ at r
  rw [paid n h] at r
  obtain ⟨K,t,rfl⟩ := Option.map_eq_some_iff.mp r
  split at t
  · rename_i e
    cases t
    exact charged_formed h v (ofLex u).1 a e
  exact old _ (Scope.deeper h) _ _ a t

theorem line_form (h : m.good g.x) (old : Holds g n) (a : Proper Y) (v : Column)
    (r : Pass.scan (payment g m (protect g n m.inner)) v Y = some Z) : Z ≠ [] ∧ Proper Z := by
  induction Y generalizing v Z with
  | nil => contradiction
  | cons u Y ih =>
    have f := a _ List.mem_cons_self
    cases e : (payment g m (protect g n m.inner) v).cut u with
    | none =>
      rw [Pass.no e] at r
      obtain ⟨K,t,rfl⟩ := Option.map_eq_some_iff.mp r
      have b := (ih (fun x y => a x (List.mem_cons_of_mem _ y)) _ t).2
      refine ⟨by simp,?_⟩
      intro w y;rcases List.mem_cons.mp y with rfl|y
      · exact f
      exact b _ y
    | some w =>
      rw [Pass.yes e] at r
      cases r
      refine ⟨by simp,?_⟩
      intro b y;rw [List.mem_singleton.mp y]
      exact slot_form h old _ _ _ f e

theorem pass_form (h : m.good g.x) (old : Holds g n)
    (a : ∀ Y ∈ L, Y ≠ [] ∧ Proper Y) (r : (firstPass g n m).cut L = some T) :
    ∀ Y ∈ T, Y ≠ [] ∧ Proper Y := by
  let f := fun v : Scope => line g v (protect g n v.inner)
  change Series.run f (advance g) m L = some T at r
  induction L generalizing m T with
  | nil => contradiction
  | cons Y L ih =>
    have u := a _ List.mem_cons_self
    cases e : (f m).cut Y with
    | none =>
      rw [Series.skipped f _ e] at r
      obtain ⟨K,t,rfl⟩ := Option.map_eq_some_iff.mp r
      intro Z z
      rcases List.mem_cons.mp z with rfl|z
      · exact u
      exact ih (advance_good h _) (fun i j => a i (List.mem_cons_of_mem _ j)) t _ z
    | some Z =>
      rw [Series.taken f _ e] at r
      cases r
      intro b y;rw [List.mem_singleton.mp y];exact line_form h old u.2 [] e

theorem holds (g : Port) (n : ℕ) : Holds g n := by
  induction n with
  | zero => intros _ _ _ _ _ e; contradiction
  | succ n ih =>
    intro m h H G a e
    rw [protect_succ] at e
    change ((firstPass g n m).cut (encode H)).map decodeRows = some G at e
    obtain ⟨K,t,rfl⟩ := Option.map_eq_some_iff.mp e
    exact formed_ledger.mpr (pass_form h ih (formed_ledger.mp (by rw [unpacked];exact a)) t)

theorem beta_form (g : Port) (a : Formed F) : Formed (beta g F) := by
  have q : ∀ Y ∈ trim g g.start (encode F), Y ≠ [] ∧ Proper Y :=
    fun Y t => formed_ledger.mp (by rw [unpacked];exact a) _ (trim_sub _ _ _ t)
  rw [beta,clipped,finish]
  cases e : (firstPass g (sizeOf F) g.start).cut (trim g g.start (encode F)) with
  | none => exact formed_ledger.mpr q
  | some L => exact formed_ledger.mpr (pass_form g.first (holds g _) q e)

theorem protect_unique (g : Port) (X : Stack) (h : Formed F) : ∃! G, Protected g X F G := by
  obtain ⟨G,y⟩ := (beta_form g h).close X
  exact ⟨G,y,fun _ w => close_same w y⟩

theorem shorter_formed (a : Formed H) (p : F.cols ⊆ H.cols) : Formed F := by
  cases a with
  | node b c =>
    cases F with
    | node Y =>
      exact .node (fun d t => b d (p t)) (fun d t => c d (p t))

/-- 从任意标准原位选一段真列，末路补全的存在和唯一性不需要预先假设闭合。 -/
theorem native_protected (g : Port) (X : Stack) (std : IsStd E) (c : ColAddr)
    (p : F.cols ⊆ (body E c).cols) : ∃! G, Protected g X F G :=
  protect_unique g X (shorter_formed (native_body_formed (std_inL std).2.1 c) p)

theorem native_fixed (g : Port) (X : Stack) (std : IsStd E) (c : ColAddr)
    (p : F.cols ⊆ (body E c).cols) (closed : Sealed X F) :
    ∃! G, Protected g X F G ∧ G ≤ F ∧ ∀ J, Protected g X G J ↔ J = G := by
  obtain ⟨G,v,k⟩ := native_protected g X std c p
  exact ⟨G,⟨v,v.lower closed,v.fixed closed⟩,fun _ y => k _ y.1⟩

end R5Z.Phys.Protect
