import R5ZZoneBTRunNames

/-! 父号可见、局部反重号即可推出整个深度优先读写互逆。 -/
set_option maxHeartbeats 1600000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial

def Live (s : Forward) (p : ℕ) := ∃ q, s[p]? = some (some q)

def Inverse (s : Forward) (t : Back) := ∀ p q : ℕ, s[p]? = some (some q) → t[q]? = some p

inductive Safe (m : Bool) : Forward → ℕ → List Column → Prop where
  | nil (s n) : Safe m s n []
  | gap {s n c cs p} : trigger m c = some p → Live s p →
      putLayer s.length p (readLayer m s.length p (c::segment p cs)) = c::segment p cs →
      Safe m (skip s (c::segment p cs).length) n (cs.dropWhile (stays p)) → Safe m s n (c::cs)
  | keep {s n c cs} : trigger m c = none → (∀ e ∈ c, Live s e.1) →
      (∀ e ∈ c, Safe m (s ++ [some n]) (n+1) e.2.cols) →
      Safe m (s ++ [some n]) (n+1) cs → Safe m s n (c::cs)

variable {m : Bool} {s : Forward} {t : Back} {c : Column} {cs : List Column} {p n : ℕ}

theorem Live.append (l : Live s p) (u : Forward) : Live (s ++ u) p := by
  obtain ⟨q,h⟩ := l
  exact ⟨q, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1,h]⟩

theorem Inverse.get (h : Inverse s t) (l : Live s p) : old t (key s p) = p := by
  obtain ⟨q,e⟩ := l
  simp [old,key,e,h _ _ e]

theorem Inverse.push (h : Inverse s t) : Inverse (s ++ [some t.length]) (t ++ [s.length]) := by
  intro p q g
  rcases lt_trichotomy p s.length with l|rfl|l
  · rw [List.getElem?_append_left l] at g
    have e := h _ _ g
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1,e]
  · rw [List.getElem?_concat_length] at g
    obtain rfl := Option.some.inj (Option.some.inj g)
    exact List.getElem?_concat_length
  have a := (List.getElem?_eq_some_iff.mp g).1
  simp only [List.length_append,List.length_singleton] at a;omega

theorem Inverse.skip (h : Inverse s t) (k : ℕ) : Inverse (R5ZZoneBTRun.skip s k) t := by
  intro p q g
  by_cases l : p < s.length
  · rw [R5ZZoneBTRun.skip,List.getElem?_append_left l] at g;exact h _ _ g
  rw [R5ZZoneBTRun.skip,List.getElem?_append_right (not_lt.mp l)] at g
  simp [List.getElem?_replicate] at g

def Backward (m : Bool) (s : Forward) (n : ℕ) (cs : List Column) :=
  ∀ t : Back, n = t.length → Inverse s t → ∀ us,
    write t s.length (read m s n cs).1 ((read m s n cs).2 ++ us) = some (cs,us)

theorem row_back (m : Bool) (h : Inverse s t) (l : ∀ e ∈ c, Live s e.1)
    (ih : ∀ e ∈ c, Backward m (s ++ [some t.length]) (t.length+1) e.2.cols) (us : List Layer) :
    writeRow t s.length (row m s t.length c).1 ((row m s t.length c).2 ++ us) = some (c,us) := by
  induction c generalizing us with
  | nil => rfl
  | cons e c rec =>
    obtain ⟨p,⟨cs⟩⟩ := e
    have z := ih _ (.head _) _ (by simp) h.push
    rw [List.length_append,List.length_singleton] at z
    have a := rec (fun _ b => l _ (.tail _ b)) (fun _ b => ih _ (.tail _ b)) us
    unfold row at a ⊢
    simp only [gather_cons,List.append_assoc,write_entry,h.get (l _ (.head _)),z,Option.bind_eq_bind,
      Option.bind_some,a]
    rfl

theorem Safe.backward (a : Safe m s n cs) : Backward m s n cs := by
  induction a with
  | nil => intro t _ _ us;rw [read_nil];rfl
  | @gap s n c ds p e l r _ ih =>
    rintro t rfl h us
    have z := ih _ rfl (h.skip _) us
    rw [show (skip s (c::segment p ds).length).length = s.length+(c::segment p ds).length by simp [skip]] at z
    simp only [read_cons,e,List.cons_append,write_gap,h.get l,r,z,Option.bind_eq_bind,Option.bind_some]
    rw [segment,List.takeWhile_append_dropWhile];rfl
  | @keep s n c ds e l _ _ ir it =>
    rintro t rfl h us
    have z := it _ (by simp) h.push us
    rw [List.length_append,List.length_singleton] at z
    have a := row_back m h l ir ((read m (s ++ [some t.length]) (t.length+1) ds).2 ++ us)
    unfold row at a
    simp only [read_cons,e,List.append_assoc,write_keep,a,Option.bind_eq_bind,Option.bind_some,z]
    rfl

end R5ZZoneBTRun
