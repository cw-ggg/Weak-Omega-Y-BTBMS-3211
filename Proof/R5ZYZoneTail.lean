import R5ZYZoneThreshold
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

theorem stop_lt (p : Double w) (h : Trimming w z l) : ∃ c, z = l ++ c ∧ c < w := by
  obtain ⟨y,rfl,g⟩ := p
  induction h with
  | done => exact ⟨[],rfl,List.Lex.nil⟩
  | @stop i t e =>
    refine ⟨_,rfl,?_⟩
    rcases List.cons_lt_cons_iff.mp e with a|⟨rfl,a⟩
    · exact List.Lex.rel a
    by_contra! k
    have u : y ≤ t := le_of_not_gt (fun b => k.not_gt (List.Lex.cons b))
    have b := take_mono u (fun i => decide (4 < i)) (by simp only [decide_eq_true_eq];exact fun _ _ a b => a.trans_le b)
    have y' : y.takeWhile (· > 4) = y := by
      simpa using List.takeWhile_append_of_pos (l₁:=y) (l₂:=[]) (p:=(· > 4)) (by simpa using g)
    rw [y'] at b;exact a.not_ge b
  | @keep i t z e _ ih =>
    obtain ⟨c,h,k⟩ := ih
    exact ⟨c,by rw [List.append_assoc,List.cons_append,←h,List.takeWhile_append_dropWhile],k⟩

theorem best_tail_lt (p : Permitted w) (h : AnchorY w t) (g : u.val = SupportY.finish w (best w t.val)) :
    ∃ c, best w t.val = u.val ++ c ∧ c < w := by
  obtain ⟨d₀,f,_⟩ := permitted_data p h
  obtain ⟨v,k,_⟩ := best_tail (d:=w) (high_base f)
  obtain ⟨c,e,l⟩ := stop_lt d₀ ((trim_iff (n:=(1::2::v).length) (by simp;omega : v.length ≤ _)).mpr rfl)
  exact ⟨c,by rw [g,k];exact congrArg (fun x : Word => 1 :: 2 :: x) e,l⟩

def TailBound (w l : Word) := ∀ i, w ≤ l.drop i ++ w

theorem tail_high (d₀ : Double w) (k : OverFour l) (a : TailBound w z) : TailBound w (l ++ z) := by
  induction l with
  | nil => exact a
  | cons i l ih =>
    intro n
    cases n with
    | zero =>
      obtain ⟨_,rfl,_⟩ := d₀
      exact le_of_lt (List.Lex.rel (k _ List.mem_cons_self))
    | succ n => exact ih (fun _ v => k _ (List.mem_cons_of_mem _ v)) n

theorem tail_chunks (d₀ : Double w) (f : Pieces bs) (h : ∀ c ∈ bs, w ≤ c) : TailBound w bs.flatten := by
  induction bs with
  | nil => exact fun _ => by simp
  | cons i bs ih =>
    have k := h _ List.mem_cons_self
    have y := ih f.tail (fun _ u => h _ (List.mem_cons_of_mem _ u))
    obtain ⟨l,rfl,g⟩ := f.head
    intro n
    cases n with
    | zero =>
      rw [List.drop_zero,List.flatten_cons,List.append_assoc]
      exact k.trans (pre_le (List.prefix_append _ _))
    | succ n => exact tail_high d₀ g y n

theorem tail_letters (h : Strong s) (k : Letters s bs) (low : ∀ c ∈ bs, w ≤ c)
    (d₀ : Double w) : TailBound w (s.val.drop 2) := by
  obtain ⟨_,p,f,_⟩ := decompose h
  obtain ⟨l,e,g⟩ := header h
  rw [f,e];apply tail_high d₀ g;apply tail_chunks d₀ p
  intro c m;apply low
  unfold Letters at k;split at k
  · rw [k];exact m
  obtain ⟨_,_,rfl⟩ := k
  cases y : chunks s with
  | nil => rw [y] at m;contradiction
  | cons =>
    rw [y] at m;rw [addCap];split
    · exact m
    exact List.mem_cons_of_mem _ m

theorem bound_best (p : Permitted w) (a : AnchorY w t) (eq : u.val = SupportY.finish w (best w t.val))
    (b : TailBound w (s.val.drop 2)) (l : u.val ≤ s.val) : best w t.val < s.val ++ w := by
  obtain ⟨c,y,k⟩ := best_tail_lt p a eq
  rw [y]
  by_contra! r
  have h : u.val <+: s.val := by
    have f := (pre_le (List.prefix_append _ w)).trans r
    rcases f.eq_or_lt with e|e
    · rw [e];exact List.prefix_append _ _
    exact sandwich (c:=[]) (by rw [List.append_nil];exact l.not_gt) e
  obtain ⟨v,g⟩ := h
  have wide : 2 ≤ u.val.length := by rw [eq,SupportY.finish,List.length_append];simp
  have z := b (u.val.length-2)
  rw [List.drop_drop,Nat.add_sub_of_le wide,←g,List.drop_left] at z
  rw [←g,List.append_assoc] at r
  exact r.not_gt ((append_iff _).mpr (k.trans_le z))

end R5ZYZone
