import R5ZBTZoneRead
import R5ZPasteReal

/-! 单裸查询在完整列与活动槽上的栈推进。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

abbrev unitQ : List Key := [Tree.empty]
abbrev raised (b : ℕ) := shiftVal 1 b
abbrev movedCol (b : ℕ) := Tree.mapCol (raised b)
abbrev moved (b : ℕ) (cs : List Column) := cs.map (movedCol b)
abbrev seen (b p : ℕ) := raised b p + 1

variable {b i j p k : ℕ} {s t : Stack} {c : Column} {cs : List Column} {A : ℕ → Prop}

theorem append_walk (w : Walk 1 s unitQ p) (t : Stack) : Walk 1 (s ++ t) unitQ p := by
  induction w with
  | done => exact .done
  | next g r _ ih => exact .next (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp g).1];exact g) r ih

theorem slot_walk (v : Visible) (r : respond (1+s.length) v unitQ = some p)
    (w : Walk 1 s unitQ p) : Walk 1 (s ++ [v]) unitQ (s.length+1) := by
  rw [Nat.add_comm];exact .next List.getElem?_concat_length r (append_walk w _)

theorem reply (ne : c ≠ []) (h : port c = none) (i : ℕ) :
    ∃ p H, (p,H) ∈ c ∧ respond i (whole c) unitQ = some p := by
  obtain ⟨⟨p,H⟩,t,rfl⟩ := List.exists_cons_of_ne_nil ne
  by_cases z : H = Tree.empty
  · subst H
    cases t with
    | nil => contradiction
    | cons e t =>
      refine ⟨e.1,e.2,by simp,?_⟩
      have u : pos (priceRow i ((p,.empty)::e::t)) unitQ = 1 := by
        change cursor (Tree.empty :: keys (priceRow i (e::t))) unitQ = 1
        simp [unitQ,cursor,cursor_nil_right]
      simp only [respond,whole,u];rfl
  refine ⟨p,H,by simp,?_⟩
  have g : (Tree.empty : Key) < relKey i H := by
    cases H with
    | node xs => cases xs with
      | nil => contradiction
      | cons => rfl
  have u : pos (priceRow i ((p,H)::t)) unitQ = 0 := by
    change cursor (relKey i H :: keys (priceRow i t)) unitQ = 0
    simp [unitQ,cursor,g.not_gt,g.ne']
  simp only [respond,whole,u];rfl

theorem active_reply {es : Column} (i p : ℕ) : ∃ q, respond i (active es p) unitQ = some q ∧
    (q = p ∨ ∃ H, (q,H) ∈ es) := by
  simp only [respond,active]
  cases e : es[pos (priceRow i es) unitQ]? with
  | none => exact ⟨_,rfl,.inl rfl⟩
  | some a => exact ⟨a.1,rfl,.inr ⟨a.2,List.mem_of_getElem? e⟩⟩

def Ready (b : ℕ) (s : Stack) (A : ℕ → Prop) (c : Column) :=
  ∀ p, A (seen b p) → seen b p ≤ headP (col (movedCol b c)) → Walk 1 s unitQ p

def Open (b : ℕ) (s : Stack) (A : ℕ → Prop) :=
  ∀ p, A (seen b p) → Walk 1 s unitQ p

theorem Open.ready (o : Open b s A) (c : Column) : Ready b s A c := fun p a _ => o p a

theorem member {e : ℕ × Forest} (u : CheckCol A k j (col (movedCol b c))) (m : e ∈ c) :
    A (seen b e.1) ∧ seen b e.1 ≤ headP (col (movedCol b c)) ∧ seen b e.1 < j ∧
    OK (nextA A j (headP (col (movedCol b c)))) j j (enc (shift 1 b e.2)) := by
  have a := u.2 (cell (raised b e.1,shift 1 b e.2)) (by
    rw [R4Validity.entries];apply List.mem_map_of_mem
    rw [movedCol,treeMapCol_eq_map];exact List.mem_map_of_mem (f:=fun e : ℕ × Forest => (raised b e.1,Tree.map (raised b) e.2)) m)
  exact ⟨a.2.2.2.1,a.2.2.1,a.2.1,a.2.2.2.2⟩

theorem Ready.walk (r : Ready b s A c) (u : CheckCol A k j (col (movedCol b c)))
    {e : ℕ × Forest} (m : e ∈ c) : Walk 1 s unitQ e.1 :=
  r _ (member u m).1 (member u m).2.1

theorem Ready.extend (r : Ready b s A c) {v : Visible} (w : Walk 1 (s ++ [v]) unitQ (s.length+1)) :
    Open b (s ++ [v]) (nextA A (s.length+1+b+1) (headP (col (movedCol b c)))) := by
  intro p h
  rcases h with e|⟨l,t⟩
  · have eq : p = s.length + 1 := by
      simp only [seen,raised,shiftVal] at e;split at e <;> omega
    rw [eq];exact w
  exact append_walk (r p t l) _

theorem Ready.whole_next (r : Ready b s A c) (u : CheckCol A k j (col (movedCol b c)))
    (ne : c ≠ []) (h : port c = none) :
    Open b (s ++ [whole c]) (nextA A (s.length+1+b+1) (headP (col (movedCol b c)))) := by
  obtain ⟨p,H,m,g⟩ := reply ne h (1+s.length)
  exact r.extend (slot_walk _ g (r.walk u m))

theorem Ready.active_next (r : Ready b s A c) (u : CheckCol A k j (col (movedCol b c)))
    {es ts : Column} {H : Forest} (e : c = es ++ (p,H)::ts) :
    Open b (s ++ [active es p]) (nextA A (s.length+1+b+1) (headP (col (movedCol b c)))) := by
  obtain ⟨q,g,y⟩ := active_reply (es:=es) (1+s.length) p
  apply r.extend;apply slot_walk _ g
  rcases y with rfl|⟨D,m⟩
  · exact r.walk u (by rw [e];simp : (q,H) ∈ c)
  exact r.walk u (by rw [e];exact List.mem_append_left _ m : (q,D) ∈ c)

end R5ZBTMaterial
