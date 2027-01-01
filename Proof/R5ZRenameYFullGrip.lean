import R5ZRenameYFullPredict
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZRenameYFull
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a : ℕ} {f g : ℕ → ℕ}

variable {A B C D : Table} {P Q : ℕ → Prop} {H : Addr}

theorem slice_iff (p : Slice A B e P) (l : 1 ≤ i) (b : i < j) :
    B (H.map (push 1 (e-1))) (push 1 (e-1) i) (push 1 (e-1) j) ↔ A H i j := by
  have z := p.pos
  constructor
  · intro bit
    rw [←mv_shift z l,←mv_shift z (l.trans b.le)] at bit
    have f := p.rev (mv_ge l) (bound bit) bit
    rw [mv_cancel l,mv_cancel (l.trans b.le)] at f
    have eq := mv_slide_rev p.toFooting.cross bit (mv_ge l) z
    rw [(shiftMono 1 (e-1)).injective eq] at f;exact f
  intro bit
  have f := p.fwd l (bound bit) bit
  rwa [mv_slide p.cross bit l z,mv_shift z l,mv_shift z (l.trans b.le)] at f

theorem slice_slide (p : Slice A B e P) (q : Slice C D (e+d) Q) (y : Slide B D r d B.n)
    (h : 0 < r) (a : r < e) (b : D.n = B.n+d) : A = C := by
  have w := p.length;have z := q.length
  have l : A.n = C.n := by omega
  apply Table.ext l
  intro g i j k
  by_cases ij : i < j
  case neg => exact iff_of_false (fun f => ij (lt f)) (fun f => ij (lt f))
  rcases lt_or_ge i 1 with i₀|i₀
  · rw [p.low (Nat.zero_le _) i₀ (by omega) k,q.low (Nat.zero_le _) i₀ (by omega) (k.trans_eq l)]
  have m : push r d ∘ push 1 (e-1) = push 1 (e+d-1) := by
    funext i;unfold Function.comp push;split_ifs <;> omega
  rw [←slice_iff p i₀ ij,←slice_iff q i₀ ij,←m,←Addr.map_map]
  exact (y.base (by unfold push;split <;> omega : push 1 (e-1) j < B.n)).symm

structure Grip (s : Expr) (e x b : ℕ) : Prop where
  pos : 0 < b
  peak : (code s).Peak e G b
  end_lt : e < x
  size : x ≤ len s
  hold : ∀ j, e ≤ j → j < x → (code s).Touch b j
  exit : ¬ (code s).Touch b x

theorem Grip.copy (p : Grip s e x b) (y : Prediction (code s) (code t) r d)
    (k : 0 < r) (l : r < e) : Grip t (e+d) (x+d) (push r d b) := by
  have h := p.end_lt;have w := p.size;have v := y.width;rw [code_n,code_n] at v
  have f := (y.slide.restrict (by rw [code_n];omega : e+1 ≤ (code s).n)).peak (Single.push l d) p.peak
  rw [push_right l.le,show G.map (push r d) = G by unfold G bare; simp [Addr.map,push_left k]] at f
  refine ⟨p.pos.trans_le (pushMono r d).le_apply,f,by omega,by omega,?_,?_⟩
  · intro j a u
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ j)
    obtain ⟨g,z⟩ := p.hold i (by omega) (by omega)
    rw [←push_right (by omega : r ≤ i)];exact touch (y.slide.carry (bound z) z)
  rintro ⟨g,z⟩
  have u := bound z;rw [code_n] at u
  rw [←push_right (by omega : r ≤ x)] at z
  obtain ⟨_,g',hit,_⟩ := y.slide.back (by rw [code_n];omega : x < (code s).n)
    (p.peak.left.trans h) (Group.last y.slide.strict b) z
  exact p.exit (touch hit)

theorem Grip.stop (p : Grip s e x b) : R5ZZoneYRun.Stop (num s.val b) (s.val.drop x) := by
  intro i h;rw [List.head?_drop] at h
  obtain ⟨k,rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [←val_num k]
  apply le_of_not_gt;intro y
  have l := p.peak.left;have u := p.end_lt
  apply p.exit;apply under_digits (l.trans u) k
  intro j a b
  rcases b.eq_or_lt with rfl|b
  · exact y
  exact larger ((code_order _).interval (p.hold (x-1) (by omega) (by omega)) a (by omega))

theorem thin_predict (a : Letter.Thin s) (y : Prediction (code s) (code t) r d) (h : 0 < r) :
    Letter.Thin t := by
  have b := y.inside;have w := y.width;rw [code_n] at b;rw [code_n,code_n] at w
  obtain ⟨l,z⟩ := a.start
  have u : Dynamics.take t 2 = Dynamics.take s 2 := code_injective (by
    rw [code_take,code_take];exact (y.pre.restrict (by omega)).cuts (by rw [code_n];omega) (by rw [code_n];omega))
  have q : t.val.take 2 = [1,2] := (show t.val.take 2 = s.val.take 2 from congrArg Subtype.val u).trans (by rw [z];rfl)
  have e : t.val = [1,2] ++ t.val.drop 2 := by rw [←q,List.take_append_drop]
  refine ⟨⟨_,e⟩,?_⟩
  intro m;obtain ⟨i,l,z⟩ := List.mem_iff_getElem.mp m
  rw [List.length_tail] at l
  have k : i+1 < len t := by unfold len;omega
  have v : (code t) G 0 (i+1) := by
    rcases lt_or_ge (i+1) (r+d) with j|j
    · exact (y.pre (by omega : i+1 < r+d+1)).mpr (a.link (by omega) (by rw [code_n];omega))
    obtain ⟨m,p⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ i+1)
    rw [p];exact (y.slide.late (by rw [code_n];omega : m < (code s).n) (by omega) h).mpr
      (a.link (by omega) (by rw [code_n];omega))
  have f := larger (touch v)
  rw [List.getElem_tail,←val_num k] at z
  rw [z,show num t.val 0 = 1 by rw [e];rfl] at f;omega

def part (s : Expr) (e x : ℕ) := (s.val.take x).drop e

theorem Grip.read (g : Grip s e x b) (p : Letter.Thin s) :
    ∃ u P, Slice (code u) (code (Dynamics.take s x)) e P ∧
      part s e x = u.val.tail.map (· + (num s.val b-1)) := by
  have y := g.pos;have z := g.peak.left;have k := g.end_lt
  let v := Dynamics.take s x
  have w : len v = x := List.length_take.trans (min_eq_left g.size)
  have c : Same (code v) (code s) x := by unfold v;rw [code_take];exact take_same _ _
  have l : Letter.Thin v := by
    obtain ⟨o,t⟩ := p.start
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ x)
    have a : v.val = 1 :: 2 :: o.take i := by change s.val.take _ = _;rw [t];rfl
    refine ⟨⟨_,a⟩,?_⟩
    rw [a,List.tail_cons];have := p.tail;rw [t,List.tail_cons] at this
    exact fun h => this ((List.mem_cons.mp h).elim (fun f => by contradiction)
      (fun f => .tail _ (List.mem_of_mem_take f)))
  have peak := g.peak.transport (c.symm k)
  have foot := flat_foot peak l y (fun j a h => (g.hold j a (h.trans_eq w)).change c (h.trans_eq w))
  obtain ⟨u,h⟩ := foot.pick (code_order _)
  have m : 0 < num s.val b := (Nat.zero_le _).trans_lt (larger (touch (p.link y (z.trans g.peak.bound))))
  exact ⟨u,_,h,h.word z peak.bit (fun _ t => (peak.high t).2 rfl)
    ((same_num c w.ge g.size (z.trans k)).trans (Nat.sub_add_cancel m).symm)⟩

theorem Grip.first (g : Grip s e x b) : num s.val e = num s.val b + 1 := by
  have y := g.peak.left;have h := g.end_lt.trans_le g.size
  have q : Same (code (Dynamics.take s (e+1))) (code s) (e+1) := by rw [code_take];exact take_same _ _
  have t := low_digit (s:=Dynamics.take s (e+1)) (List.length_take.trans (min_eq_left h))
    (g.peak.transport (q.symm (Nat.lt_succ_self _)))
  change num (s.val.take _) _ = num (s.val.take _) _ + 1 at t
  rwa [num_take _ (Nat.lt_succ_self _),num_take _ (Nat.lt_succ_of_lt y)] at t

theorem Grip.piece {w : Word} (g : Grip s e x b) (p : Letter.Thin s) (y : Prediction (code s) (code t) r d)
    (k : 0 < r) (l : r < e) (a : part s e x = lowOut (num s.val b) w) :
    part t (e+d) (x+d) = lowOut (num t.val (push r d b)) w := by
  have c := g.copy y k l
  have h := thin_predict p y k
  obtain ⟨u,_,su,zu⟩ := g.read p
  obtain ⟨v,_,tv,zv⟩ := c.read h
  have eq : u = v := by
    apply code_injective;rw [code_take] at su tv
    have f := g.size;have j := c.size
    apply slice_slide su tv _ k l
    · rw [take_n,take_n,code_n,code_n,min_eq_left f,min_eq_left j]
    rw [take_n,code_n,min_eq_left f]
    exact ((y.slide.restrict (by rw [code_n];exact f)).source (take_same _ _)).target
      (take_same _ _).symm (by intro i h;unfold push;split <;> omega)
  have ex (m : ℕ) (l : 0 < m) : lowOut m w = (unpack w).tail.map (· + (m-1)) := by
    unfold lowOut;apply List.map_congr_left;intro i _;omega
  have m : 0 < num s.val b := (Nat.zero_le _).trans_lt (larger (touch (p.link g.pos (g.peak.left.trans g.peak.bound))))
  have n : 0 < num t.val (push r d b) := (Nat.zero_le _).trans_lt
    (larger (touch (h.link c.pos (c.peak.left.trans c.peak.bound))))
  rw [zu,ex _ m] at a
  have b₀ := List.map_injective_iff.mpr (show Function.Injective (· + (num s.val b-1)) from
    fun _ _ x => Nat.add_right_cancel x) a
  rw [zv,←eq,b₀,ex _ n]
end R5ZRenameYFull
