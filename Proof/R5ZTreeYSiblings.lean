import R5ZTreeYChild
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

/-- 从两个相同首数的相邻物理切口删去中段，内部返回迫使新后缀严格较小。 -/
theorem suffix_lt (q : Failure.Local (code t) 2) (e : t.val = z ++ w ++ l)
    (b : 2 ≤ z.length) (j : w.head? = some m) (k : l.head? = some m)
    (a : ∀ i ∈ w, m ≤ i) : l < w ++ l := by
  have w₀ : 0 < w.length := by cases w <;> simp_all
  have y : num t.val (z.length+w.length) = m := by
    cases l with
    | nil => contradiction
    | cons u l => obtain rfl := Option.some.inj k;rw [←List.length_append];exact at_append e
  have v : z.length + w.length < len t := by cases l <;> simp_all [len]
  have f : (code t).Free z.length w.length := by
    intro h i x u r p d
    apply no_touch t r p _ (touch d)
    rw [y,e,num,List.getElem?_append_left (by rw [List.length_append];exact r),
      List.getElem?_append_right u,List.getElem?_eq_getElem (by omega)]
    exact a _ (List.getElem_mem _)
  obtain ⟨X,o⟩ := f.omit (by rw [code_n];omega)
  obtain ⟨s,rfl⟩ := (o.ordered (code_order _)).represent
  have d := o.width;rw [code_n,code_n] at d
  have pre : s.val.take z.length = z := by
    have h : Dynamics.take s z.length = Dynamics.take t z.length := code_injective (by
      rw [code_take,code_take];exact o.same.symm.cuts o.size (by rw [code_n];omega))
    have e₀ : t.val.take z.length = z := by rw [e,List.append_assoc,List.take_left]
    exact (congrArg Subtype.val h).trans e₀
  have tail := ins_digits o
  rw [e,←List.length_append,List.drop_left] at tail
  have s₀ : s.val = z ++ l := by rw [←List.take_append_drop z.length s.val,pre,←tail]
  have eq : num t.val z.length = m := by
    cases w with
    | nil => contradiction
    | cons i w => obtain rfl := Option.some.inj j;rw [List.append_assoc] at e;exact at_append e
  have eq' : num s.val z.length = m := by
    cases l with
    | nil => contradiction
    | cons i l => obtain rfl := Option.some.inj k;exact at_append s₀
  have c : Same (code s) (code t) (z.length+1) := by
    rcases o.same.symm.tri with h|h|h
    · have := num_short o.same.symm (by omega) (by omega) h;omega
    · exact o.same.symm.column h
    have := num_short o.same (by omega) (by omega) h;omega
  have r := less (o.restricts (len s)) w₀ (fun ⦃_ _ _⦄ u => q (b.trans u)) c d.ge
  rwa [s₀,e,List.append_assoc,R5Z.Thin.lex_left] at r

theorem extend_lt {n : ℕ} {u v : Word} (f : R5ZZoneYRun.Stop n z) (g : Above n v)
    (k : u < v) : u ++ z < v ++ w := by
  change Earlier u v at k
  induction k with
  | nil =>
    have b := g _ List.mem_cons_self
    cases z with
    | nil => exact List.Lex.nil
    | cons i z => exact List.Lex.rel ((f i rfl).trans_lt b)
  | rel k => exact List.Lex.rel k
  | cons _ ih => exact List.Lex.cons (ih fun _ y => g _ (.tail _ y))

/-- 许可排序只用实际列内的后缀比较。 -/
theorem sorted (q : Failure.Local (code t) 2) (p : Pieces bs)
    (e : t.val = z ++ bs.flatten.map (· + m) ++ l) (b : 2 ≤ z.length)
    : Sorted bs := by
  induction bs generalizing z with
  | nil => exact .nil
  | cons d bs ih =>
    rw [List.flatten_cons,List.map_append,←List.append_assoc] at e
    have r := ih p.tail e (by simp;omega)
    cases bs with
    | nil => exact List.pairwise_singleton _ _
    | cons c bs =>
      have h : ¬Earlier d c := by
        obtain ⟨u,rfl,_⟩ := p.head
        obtain ⟨v,rfl,a⟩ := p.tail.head
        intro y
        have r₀ : ∀ i ∈ (4 :: u).map (· + m), 4+m ≤ i := by
          intro i h;obtain ⟨x,g,rfl⟩ := List.mem_map.mp h
          rcases List.mem_cons.mp g with rfl|g
          · exact le_rfl
          obtain ⟨_,j,t⟩ := p.head;cases j;exact Nat.add_le_add_right (t _ g).le _
        rw [List.append_assoc] at e
        have f := suffix_lt q e b (m:=4+m) rfl rfl r₀
        have s : R5ZZoneYRun.Stop (4+m) (((4 :: v) :: bs).flatten.map (· + m) ++ l) := by
          intro i h;obtain rfl := Option.some.inj (show some (4+m) = some i from h);exact le_rfl
        have v' : Above (4+m) (v.map (· + m)) := by
          intro i h;obtain ⟨x,g,rfl⟩ := List.mem_map.mp h;exact Nat.add_lt_add_right (a _ g) _
        rw [List.flatten_cons,List.map_append,List.map_cons,List.cons_append,List.cons_append,
          List.map_cons,List.cons_append,List.append_assoc] at f
        simp only [List.flatten_cons,List.map_append,List.map_cons,List.cons_append,List.append_assoc] at s
        exact (show (v.map (· + m)) ++ (bs.flatten.map (· + m) ++ l) < _ from List.lex_cons_iff.mp f).not_ge
          (extend_lt s v' ((R5Z.Thin.lex_shift _ _ _).mpr (List.lex_cons_iff.mp y))).le
      refine List.pairwise_cons.mpr ⟨?_,r⟩
      intro i y
      rcases List.mem_cons.mp y with rfl|u
      · exact h
      exact (le_trans (show i ≤ c from le_of_not_gt ((List.pairwise_cons.mp r).1 i u)) (show c ≤ d from le_of_not_gt h)).not_gt
end R5ZTreeY
