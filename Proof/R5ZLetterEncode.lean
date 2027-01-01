import R5ZLetterWrite

/-! ε 原生域到非空双裸块列的严格保序单射。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r : Expr} {d e : Word} {w v : Blocks}

theorem earlier_trans {a b c : Word} (f : Earlier a b) (g : Earlier b c) : Earlier a c :=
  List.lex_trans (r:=fun a b : ℕ => a < b) (fun j k => j.trans k) f g

theorem chunks_bound (u : Strong s) (q : Relative s) (h : AllHigh r) (p : Cap r e)
    (l : Dynamics.Lex (headWord s) r) (m : chunks s = d :: w) : Earlier d e := by
  obtain ⟨_,k,z,_⟩ := decompose u
  rw [m] at k z
  obtain ⟨f,a,_⟩ := header u
  obtain ⟨b,rfl,_⟩ := k.head
  have j : (headWord s).val.length = 2+f.length := by rw [a];simp;omega
  have y : s.val.drop (2+f.length) = (4 :: b) ++ w.flatten := by
    rw [←j,z,List.drop_left];rfl
  have w' : 2+f.length < len s := by
    unfold len;rw [z,List.length_append,j];simp
  have g : s.val[2+f.length] = 4 := by
    rw [List.drop_eq_getElem_cons w'] at y;exact (List.cons.inj y).1
  have b' := suffix_bound u q h p (below_head u h l) w' g
  rw [y] at b'
  cases v : w.flatten with
  | nil => simpa [v] using b'
  | cons i t =>
    apply earlier_trans _ b'
    apply prefix_strict ⟨_,rfl⟩
    simp [v]

theorem letters_bound (u : Strong s) (q : Relative s) (h : AllHigh r) (p : Cap r e)
    (l : Dynamics.Lex (headWord s) r) (f : Letters s (d :: w)) : Earlier d e := by
  unfold Letters at f
  split at f
  · exact chunks_bound u q h p l f.symm
  next b =>
    obtain ⟨a,y,z⟩ := f
    obtain ⟨_,_,g,_,k⟩ := addCap_head a (chunks s)
    rw [←z] at g
    obtain ⟨rfl,rfl⟩ := List.cons.inj g
    rcases k with rfl|k
    · exact cap_order ((decompose u).2.2.2.resolve_left b) h y p l
    exact chunks_bound u q h p l k

theorem letters_strict (u : Strong s) (q : Relative s) (h : Strong t)
    (f : Letters s w) (g : Letters t v) (l : Dynamics.Lex s t) : Before w v := by
  rcases lex_trichotomy (headWord s) (headWord t) with a|a|a
  · have k := next_high u h a
    have b : (headWord t).val ≠ [1,2] := by
      intro b;have z := k.wide;unfold len at z;rw [b] at z;contradiction
    unfold Letters at g;rw [if_neg b] at g
    obtain ⟨e,p,rfl⟩ := g
    cases w with
    | nil => exact ((letters_spec u q f).2 rfl).elim
    | cons i w =>
      have m := letters_bound u q k p a f
      obtain ⟨_,_,c,z,_⟩ := addCap_head e (chunks t)
      rw [c];exact .rel (z.elim (fun e => e ▸ m) (earlier_trans m))
  · obtain ⟨_,p,x,y⟩ := decompose u
    obtain ⟨_,p',x',_⟩ := decompose h
    change Earlier s.val t.val at l
    rw [x,x',←a] at l
    have c := (flatten_order p p').mp ((append_iff _).mp l)
    unfold Letters at f g;rw [←a] at g
    by_cases b : (headWord s).val = [1,2]
    · rw [if_pos b] at f g;rw [f,g];exact c
    rw [if_neg b] at f g
    obtain ⟨d,m,rfl⟩ := f
    obtain ⟨e,n,rfl⟩ := g
    rw [(cap_total (y.resolve_left b)).unique m n]
    exact addCap_strict _ c
  exact (lex_asymm l (head_strict h u a)).elim

theorem letters_order (u : Strong s) (q : Relative s) (h : Strong t) (k : Relative t)
    (f : Letters s w) (g : Letters t v) : Dynamics.Lex s t ↔ Before w v := by
  refine ⟨letters_strict u q h f g,fun l => ?_⟩
  rcases lex_trichotomy s t with a|rfl|a
  · exact a
  · rw [(letters_total u).unique f g] at l
    exact (List.lex_irrefl (List.lex_irrefl lt_irrefl) _ l).elim
  exact (Std.Asymm.asymm (r:=Before) _ _ l (letters_strict h k u g f a)).elim

def Encode (s : Expr) (w : Blocks) := ∃ t, OpenStrong s t ∧ Letters t w

theorem encode_total (e : Epsilon s) : ∃! w, Encode s w := by
  obtain ⟨t,f,k⟩ := strong_total e
  obtain ⟨w,g,c⟩ := letters_total ((strong_iff e).mp f).1
  refine ⟨w,⟨t,f,g⟩,?_⟩
  rintro v ⟨r,u,p⟩;obtain rfl := k r u;exact c v p

theorem encode_spec (e : Epsilon s) (f : Encode s w) : Pieces w ∧ w ≠ [] := by
  obtain ⟨_,h,p⟩ := f
  obtain ⟨u,q,_⟩ := (strong_iff e).mp h
  exact letters_spec u q p

theorem encode_order (e : Epsilon s) (h : Epsilon t) (f : Encode s w) (g : Encode t v) :
    Dynamics.Lex s t ↔ Before w v := by
  obtain ⟨_,u,p⟩ := f
  obtain ⟨_,k,q⟩ := g
  obtain ⟨a,b,_⟩ := (strong_iff e).mp u
  obtain ⟨c,d,_⟩ := (strong_iff h).mp k
  exact (strong_order e h u k).trans (letters_order a b c d p q)
end R5Z.Letter
