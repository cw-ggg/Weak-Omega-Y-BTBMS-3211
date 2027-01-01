import R5ZRaiseSelfYJoint

/-! 普通扫描穿过带孩子的升层片。前缀只在可见父位处要求平移。 -/
set_option maxHeartbeats 2000000
namespace R5ZRaiseSelfY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZRaiseGridY
open R5Z.Letter (Word Blocks Double Pieces)
open R5Z.Letter.SupportY (owner)
open R5ZRenameY (Walk start)
open R5ZTreeSY (Shadow shadow)
variable {R : Word → Word → Prop} {p q u v x y w z pre tail : Word} {ds es : Blocks} {b k m : ℕ}

theorem shifted_low (l : 1 ≤ m) (k : ℕ) (x : Word) :
    (lowOut m x).map (· + k) = lowOut (m+k) x := by
  rw [lowOut,lowOut,List.map_map]
  apply List.map_congr_left;intro i _;dsimp;omega

theorem shifted_stop (a : Stop m w) (k : ℕ) : Stop (m+k) (w.map (· + k)) := by
  cases w with
  | nil => simp [Stop]
  | cons i w => have := a i rfl;simp [Stop];omega

theorem segment (a : Walk R p w z) (h : Above b w) (l : 1 ≤ b) (e : Shadow b k p q)
    (s : Stop (b+k) u) (t : Stop (b+k) v)
    (r : Walk R (q ++ w.map (· + k)) u v) :
    Walk R q (w.map (· + k) ++ u) (z.map (· + k) ++ v) := by
  induction a generalizing q with
  | done => simpa using r
  | @keep p i m w z o j _ ih =>
    have a := ih (fun _ g => h _ (.tail _ g)) (e.append [i]) (by simpa using r)
    exact .keep (e _ (h _ List.mem_cons_self) _ o) (by dsimp;omega) a
  | @hole p m x y w z g o sw sz _ ih =>
    rw [above_append] at h
    obtain ⟨_,i⟩ := start g.left g.live m
    have high := h.1 (m+1) (by rw [i];simp)
    have own := e _ high _ o
    rw [show m+1+k = m+k+1 by omega] at own
    rw [List.map_append,←List.append_assoc] at r
    have a := ih h.2 (e.append _) r
    have low := shifted_low (m:=m) (by omega) k
    rw [low] at a
    rw [List.map_append,List.map_append,List.append_assoc,List.append_assoc,low,low]
    exact .hole g own (stop_append (shifted_stop sw _) (fun _ j => (s _ j).trans (by omega)))
      (stop_append (shifted_stop sz _) (fun _ j => (t _ j).trans (by omega))) a

theorem tail_walk (a : Walk R [1,2] (4::w) (4::z)) : Walk R anchor w z := by
  generalize h : 4::w = x at a
  generalize j : 4::z = y at a
  cases a with
  | done => contradiction
  | keep _ _ r => cases h;cases j;exact r
  | @hole _ m x y _ _ g o =>
    obtain ⟨_,i⟩ := start g.left g.live m
    rw [i,List.cons_append] at h
    have k := (List.cons.inj h).1
    rw [←k] at o
    have : 2 = m := Option.some.inj o
    omega

theorem emit_cons (w : Word) (ds : Blocks) (z : Word) (m₀ : 4 ≤ m) :
    emit (.hole m (w::ds) z) = w.map (· + (m-2)) ++ emit (.hole m ds z) := by
  rw [emit,kidsOut,List.flatten_cons,List.map_append,List.append_assoc,emit,kidsOut]
  congr 1;apply List.map_congr_left;intro i _;omega

theorem emit_stop (m₀ : 4 ≤ m) (p : Pieces ds) (v : Point z) (s : R5ZZoneYRun.Stop m tail) :
    R5ZZoneYRun.Stop (4+(m-2)) (emit (.hole m ds z) ++ tail) := by
  cases ds with
  | nil =>
    change R5ZZoneYRun.Stop _ (lowOut m z ++ tail)
    rcases (low_out v m).2.2 with e|⟨_,e⟩
    · rw [e,List.nil_append];exact fun i h => (s _ h).trans (by omega)
    rw [e];simp [R5ZZoneYRun.Stop];omega
  | cons w ds =>
    obtain ⟨a,rfl,_⟩ := p.head
    rw [emit_cons _ _ _ m₀];exact fun _ h => (Option.some.inj h).symm.le

theorem next_owner (p : Double w) (m₀ : 4 ≤ m) (o : owner pre (m+2) = some m) :
    owner (pre ++ w.map (· + (m-2))) (leading m ds) = some m := by
  have n : (w.map (· + (m-2))).reverse.find? (· < leading m ds) = none := by
    refine List.find?_eq_none.mpr ?_
    intro i h;obtain ⟨a,k,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
    obtain ⟨_,rfl,b⟩ := p
    have := (lead_range m ds).2
    simp only [decide_eq_true_eq]
    rcases List.mem_cons.mp k with rfl|k
    · omega
    have := b _ k;omega
  rw [owner,List.reverse_append,List.find?_append,n]
  exact owner_lower o (lead_range m ds).1 (lead_range m ds).2

theorem packet_walk (h : List.Forall₂ (Walk R [1,2]) ds es) (a : Pieces ds) (c : Pieces es)
    (i : Point x) (j : Point y) (g : Across R (Codec.words.read x).term (Codec.words.read y).term)
    (l : 4 ≤ m) (o : owner p (leading m ds) = some m) (s : Stop m u)
    (r : Walk R (p ++ emit (.hole m ds x)) u v) :
    Walk R p (emit (.hole m ds x) ++ u) (emit (.hole m es y) ++ v) := by
  have t : Stop m v := by unfold Stop;rw [←r.first];exact s
  induction h generalizing p with
  | nil =>
    have z : x = [] ↔ y = [] := by
      rw [←empty_term i,←empty_term j];exact ⟨zero_of_across g.reverse,zero_of_across g⟩
    by_cases e : x = []
    · rw [z.mp e,e];rw [e,show emit (.hole m [] []) = [] from rfl,List.append_nil] at r;exact r
    exact .hole ⟨i,j,e,mt z.mpr e,g⟩ o s t r
  | @cons d e ds es f _ ih =>
    change owner p (m+2) = some m at o
    rw [emit_cons _ _ _ l,←List.append_assoc] at r
    have rest := ih a.tail c.tail (next_owner a.head l o) r
    have su := emit_stop l a.tail i s
    have tv := emit_stop l c.tail j t
    obtain ⟨_,rfl,big⟩ := a.head
    obtain ⟨_,rfl,_⟩ := c.head
    rw [emit_cons _ _ _ l,emit_cons _ _ _ l,List.append_assoc,List.append_assoc,List.map_cons,List.map_cons,
      List.cons_append,List.cons_append]
    rw [List.map_cons,←List.singleton_append,←List.append_assoc] at rest
    exact .keep (m:=m) (by rw [show 4+(m-2)=m+2 by omega];exact o) (by omega)
      (segment (tail_walk f) big (by decide) (shadow p le_rfl _) su tv rest)

end R5ZRaiseSelfY
