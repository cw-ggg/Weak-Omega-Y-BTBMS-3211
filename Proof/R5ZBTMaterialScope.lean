import R5ZBTMaterialWalk

/-! 从实表作用域传递可付回性，越过整片后再进入下一处。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {b i j p k : ℕ} {s : Stack} {c : Column} {cs ds : List Column} {A : ℕ → Prop}

abbrev Scope (b : ℕ) (A : ℕ → Prop) (k i : ℕ) (cs : List Column) :=
    OK A k i (enc (.node (moved b cs)))

theorem split_scope (u : Scope b A k i (c::cs)) :
    CheckCol A k (i+1) (col (movedCol b c)) ∧
    Scope b (nextA A (i+1) (headP (col (movedCol b c)))) k (i+1) cs := by
  simp only [Scope,moved,List.map_cons,R4Validity.enc_node,ok_cons] at u ⊢;exact u

theorem skip_scope (u : Scope b A k i (ds ++ cs)) :
    ∃ B, Scope b B k (i+ds.length) cs ∧ ∀ q, B q → q ≤ i → A q := by
  induction ds generalizing i A with
  | nil => exact ⟨_,u,fun _ h _ => h⟩
  | cons d ds ih =>
    obtain ⟨B,r,h⟩ := ih (split_scope u).2
    refine ⟨B,by rw [List.length_cons,show i+(ds.length+1)=i+1+ds.length by omega];exact r,?_⟩
    intro q a l;exact ((h q a (by omega)).resolve_left (by omega)).2

theorem head_lower (h : cs.dropWhile (stays p) = c :: ds) : stays p c ≠ true := by
  induction cs with
  | nil => contradiction
  | cons a cs ih =>
    rw [List.dropWhile_cons] at h;split at h
    · exact ih h
    next g => rw [← (List.cons.inj h).1];exact g

theorem low_seen (h : stays p c ≠ true) (b : ℕ) : headP (col (movedCol b c)) < seen b p := by
  cases c with
  | nil => exact Nat.succ_pos _
  | cons e t =>
    obtain ⟨q,H⟩ := e
    have l : q < p := lt_of_not_ge (mt decide_eq_true h)
    rw [movedCol,treeMapCol_eq_map,List.map_cons,headP,R4Validity.entries,List.map_cons]
    change seen b q < seen b p
    simp only [seen,raised,shiftVal];split_ifs <;> omega

def StartWalk (b : ℕ) (s : Stack) (A : ℕ → Prop) (cs : List Column) :=
  ∀ c ds, cs = c :: ds → Ready b s A c

theorem Open.start (o : Open b s A) (cs : List Column) : StartWalk b s A cs := fun c _ _ => o.ready c

theorem next_zone (u : Scope b A k (s.length+1+b) (bare p :: cs)) (r : Ready b s A (bare p)) :
    let rest := cs.dropWhile (stays p)
    let v := s ++ ((bare p :: segment p cs).map whole)
    ∃ B, Scope b B k (v.length+1+b) rest ∧ StartWalk b v B rest := by
  dsimp only
  have e : (bare p :: segment p cs) ++ cs.dropWhile (stays p) = bare p :: cs := by
    rw [List.cons_append,segment,List.takeWhile_append_dropWhile]
  obtain ⟨B,w,h⟩ := skip_scope (ds:=bare p :: segment p cs) (e.symm ▸ u : Scope b A k (s.length+1+b)
    ((bare p :: segment p cs) ++ cs.dropWhile (stays p)))
  refine ⟨B,by rw [List.length_append,List.length_map,show s.length + (bare p :: segment p cs).length + 1 + b =
      s.length+1+b+(bare p :: segment p cs).length by omega];exact w,?_⟩
  intro c ds t q a l
  have lt := l.trans_lt (low_seen (head_lower t) b)
  have v : seen b p < s.length+1+b+1 := (member (split_scope u).1 (e:=(p,.empty)) (.head _)).2.2.1
  have g : headP (col (movedCol b (bare p))) = seen b p := by
    rw [bare,movedCol,treeMapCol_eq_map,List.map_cons,headP,R4Validity.entries,List.map_cons];rfl
  exact append_walk (r _ (h _ a (by omega)) (lt.le.trans_eq g.symm)) _

theorem all_cols (u : Scope b A k i cs) (l : 0 < k) : ∀ c ∈ cs, c ≠ [] := by
  induction cs generalizing i A with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨h,t⟩ := split_scope u
    refine List.forall_mem_cons.mpr ⟨?_,ih t⟩
    rintro rfl;exact (l.not_ge h.1)

end R5ZBTMaterial
