import R5ZSupportYCover
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}

def clipStep (d : Word) (next : Word → Word) : Word → Word
  | [] => []
  | i :: tail =>
    let a := i :: tail.takeWhile (· > i)
    if a < d then [] else a ++ next (tail.dropWhile (· > i))

def clip (d : Word) (n : ℕ) := (clipStep d)^[n] (fun _ => [])

theorem clip_succ (d : Word) (n : ℕ) : clip d (n+1) = clipStep d (clip d n) :=
  Function.iterate_succ_apply' _ _ _

theorem split_tail {h : Word} (z : w = [] ∨ ∃ y b, w = y :: b ∧ y ≤ i) :
    (h ++ w).takeWhile (· > i) = h.takeWhile (· > i) ∧
    (h ++ w).dropWhile (· > i) = h.dropWhile (· > i) ++ w := by
  induction h with
  | nil =>
    rcases z with rfl|⟨y,b,rfl,l⟩
    · exact ⟨rfl,rfl⟩
    simp [not_lt.mpr l]
  | cons a h ih =>
    simp only [List.cons_append,List.takeWhile_cons,List.dropWhile_cons];split <;> simp [ih]

theorem clip_high (z : Double d) (k : OverFour v) (l : v.length+w.length ≤ n)
    (b : w ≤ d) (m : w.length < d.length) : clip d n (v ++ w) = v := by
  induction n generalizing v with
  | zero => have : v = [] := List.eq_nil_of_length_eq_zero (by omega);rw [this];rfl
  | succ n ih =>
    obtain ⟨u,rfl,y⟩ := z
    have h : ∀ i t, w = i :: t → i ≤ 4 := by
      rintro i t rfl;exact le_of_not_gt (fun f => b.not_gt (List.Lex.rel f))
    cases v with
    | nil =>
      cases w with
      | nil => rw [clip_succ];rfl
      | cons i t =>
        have e : i :: t < 4 :: u := b.lt_of_ne (by intro a;rw [a] at m;omega)
        have r : i :: t.takeWhile (· > i) <+: i :: t := by
          obtain ⟨v,a⟩ := List.takeWhile_prefix (l:=t) (· > i)
          exact ⟨_,congrArg (List.cons i) a⟩
        rw [List.nil_append,clip_succ,clipStep,if_pos ((pre_le r).trans_lt e)]
    | cons i t =>
      have a := k _ List.mem_cons_self
      have b' : w = [] ∨ ∃ x r, w = x :: r ∧ x ≤ i := by
        cases w with
        | nil => exact .inl rfl
        | cons x r => exact .inr ⟨_,_,rfl,(h _ _ rfl).trans a.le⟩
      obtain ⟨q,p⟩ := split_tail (h:=t) b'
      have e : OverFour (t.dropWhile (· > i)) := by
        intro x g;apply k;apply List.mem_cons_of_mem;rw [←List.takeWhile_append_dropWhile (l:=t) (p:=(· > i))];exact List.mem_append_right _ g
      have f : (t.dropWhile (· > i)).length + w.length ≤ n := by
        have z := congrArg List.length (List.takeWhile_append_dropWhile (l:=t) (p:=(· > i)))
        rw [List.length_append] at z;rw [List.length_cons] at l;omega
      rw [List.cons_append,clip_succ,clipStep,q,p,if_neg (not_lt_of_gt (show 4 :: u < i :: _ from List.Lex.rel a)),ih e f,
        List.cons_append,List.takeWhile_append_dropWhile]

def best (d v : Word) := ((scan d).map material).foldl max v

def Bound (d : Word) (s : Expr) (v : Word) := v ≤ s.val ∧ v.length ≤ d.length+1

theorem material_bound (g : Witness s t d) {z : ℕ × Word} (e : z ∈ scan d) :
    Bound d s (material z) := by
  obtain ⟨m,v⟩ := z
  have h := scan_zone e
  have a := List.takeWhile_prefix (l:=unbias m v) (· ≥ 4)
  obtain ⟨b,z⟩ := g.strong.start
  refine ⟨le_of_not_gt (fun y => ?_),?_⟩
  · rw [z] at y
    have k := (pre_le a).trans (h.upper g)
    rw [z] at k;exact k.not_gt (List.lex_cons_iff.mp (List.lex_cons_iff.mp y))
  have q := a.length_le
  rw [unbias,List.length_map] at q
  simp only [material,unbias,List.length_cons];have := h.size;omega

theorem best_bound (g : Witness s t d) (p : Bound d s v) : v ≤ best d v ∧ Bound d s (best d v) := by
  suffices h : ∀ (l : List (ℕ × Word)), (∀ z ∈ l, z ∈ scan d) → ∀ v, Bound d s v →
      v ≤ (l.map material).foldl max v ∧ Bound d s ((l.map material).foldl max v) from
    h _ (fun _ e => e) _ p
  intro l
  induction l with
  | nil => exact fun _ _ e => ⟨le_rfl,e⟩
  | cons z l ih =>
    intro h v k
    have f : Bound d s (max v (material z)) := by
      rcases le_total v (material z) with a|a
      · rw [max_eq_right a];exact material_bound g (h _ List.mem_cons_self)
      rwa [max_eq_left a]
    obtain ⟨y,b⟩ := ih (fun _ e => h _ (List.mem_cons_of_mem _ e)) _ f
    exact ⟨(le_max_left _ _).trans y,b⟩

def finish (d v : Word) : Word := [1,2] ++ clip d v.length (v.drop 2)

theorem finish_eq (z : Double d) (l : Level d r) (h : r.val ≤ v) (e : v ≤ r.val ++ d)
    (b : v.length ≤ d.length+1) : finish d v = r.val := by
  obtain ⟨a,y,k⟩ := level_header l
  have p : r.val <+: v := by
    rcases e.eq_or_lt with rfl|m
    · exact List.prefix_append _ _
    apply sandwich (c:=[]) (d:=d) _ m
    rw [List.append_nil];exact h.not_gt
  obtain ⟨w,rfl⟩ := p
  have u : w ≤ d := le_of_not_gt (fun g => e.not_gt ((append_iff _).mpr g))
  rw [y,List.length_append,List.length_cons,List.length_cons] at b
  rw [finish,y,show (1 :: 2 :: a ++ w).drop 2 = a ++ w from rfl,
    clip_high z k (by simp only [List.length_cons,List.length_append];omega) u (by omega)]
  rfl

def Support (d : Word) (a : Expr) := ∃ t r : Expr, t.val = 1 :: 2 :: d ∧ Minimum t r ∧
  a.val = finish d (best d r.val)

theorem Support.unique (p : Support d s) (q : Support d t) : s = t := by
  obtain ⟨a,v,k,f,y⟩ := p
  obtain ⟨b,w,l,g,z⟩ := q
  obtain rfl := Subtype.ext (k.trans l.symm)
  have eq := (f.2 _ g.1).antisymm (g.2 _ f.1)
  exact Subtype.ext (by rw [y,z,eq])

theorem support_of_witness (g : Witness s t d) (l : Level d u) (p : s.val ≤ u.val ++ d) : Support d u := by
  obtain ⟨a,c,y⟩ := g.minimum
  obtain ⟨b,h,z⟩ := best_bound g (v:=a.val) ⟨y,by change len a ≤ _;have := c.1.1;have := g.width;omega⟩
  exact ⟨_,_,g.raw,c,(finish_eq g.block l ((level_le g l c.1).trans b) (h.trans p) z).symm⟩

theorem support_head {bs : Blocks} (p : Admissible (d :: bs)) : ∃ a, Support d a ∧ Level d a := by
  obtain ⟨z,_,s,⟨_,_,a,e,l,f⟩,h,q⟩ := p
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  refine ⟨a,?_,l⟩
  rcases f with ⟨⟨y,c⟩,_⟩|⟨_,y⟩
  · obtain ⟨h,q,_⟩ := l.1.resolve_left y
    obtain ⟨_,g⟩ := cap_witness h q c
    exact support_of_witness g l (pre_le (List.prefix_append _ _))
  let v := a.val ++ d
  let r := Dynamics.take s v.length
  have b : s.val = v ++ bs.flatten := by rw [y,List.flatten_cons];exact (List.append_assoc _ _ _).symm
  have k : r.val = v := by change s.val.take _ = _;rw [b,List.take_left]
  have w : 2 ≤ len a := by obtain ⟨_,z,_⟩ := level_header l;unfold len;rw [z];simp
  have m : Strong r := by
    apply h.take
    · obtain ⟨_,u,_⟩ := z.head
      unfold v;rw [List.length_append,u,List.length_cons];unfold len at w;omega
    unfold len;rw [b];exact (List.prefix_append _ _).length_le
  obtain ⟨_,g⟩ := raw_witness m (by unfold r Relative;rw [code_take];exact trim q _) z.head (r:=a) k w
  exact support_of_witness g l k.le

theorem support_level {bs : Blocks} (p : Admissible (d :: bs)) : Support d u ↔ Level d u := by
  obtain ⟨_,h,l⟩ := support_head p
  exact ⟨fun f => (h.unique f) ▸ l,fun f => (l.unique f) ▸ h⟩
end R5Z.Letter.SupportY
