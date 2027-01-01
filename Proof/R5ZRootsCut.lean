import R5ZRootsSum
import R5ZLetterStrong
import R5ZThinUnique

/-! 生成单根在任一 2 处切开，或在末尾切出单点。无 ε 假设。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Roots
open OmegaY.Normalization Scale Table R5Series Ordinal
open OmegaY.Expansion Dynamics
open OmegaY.PTO (rho)
open R5Global (Atom)
open scoped Ordinal
variable {x : GeneratedExpr} {j : ℕ}

/-- 在生成单根上，2 只能由 0 处的最低行给出。 -/
theorem peak (h : Atom (raw x)) (b : 0 < j) (w : j < len x.val) (m : x.val.val[j] = 2) :
    (code x.val).Peak j G 0 := by
  let t := Dynamics.take x.val (j+1)
  let u := Dynamics.take x.val j
  have l : len u = j := List.length_take.trans (min_eq_left w.le)
  have f : 0 < len u := b.trans_eq l.symm
  have g : t.val = u.val ++ [2] := by
    change x.val.val.take (j+1) = x.val.val.take j ++ _
    rw [List.take_succ_eq_append_getElem w,m]
  have p₀ := lower_code (t:=snoc u f 0) (last:=2) g (by decide) rfl
  change u.val.length = j at l
  rw [l] at p₀
  obtain ⟨_,a,p,z⟩ := p₀
  have c : p.down.Blank j := by rw [z,←l];exact snoc_blank f
  have k : Same (code t) (code x.val) (j+1) := by
    unfold t;rw [code_take];exact take_same _ _
  rcases Nat.eq_zero_or_pos a with rfl|v
  · obtain rfl := zero_blank p c
    exact p.transport fun {_ _} => k (Nat.lt_succ_self _)
  have r : (code x.val) G 0 a := R5Global.atom_link (s:=x) h v
    (by change a < (code x.val).n;rw [code_n];exact p.left.trans w)
  exact (c ((p.left_iff v).mpr ((k (Nat.lt_succ_of_lt p.left)).mpr r))).elim

theorem attached (h : Atom (raw x)) (b : 0 < j)
    (m : ∀ w : j < len x.val, x.val.val[j] = 2) : Attached (code x.val) 0 j := by
  intro g i y l t d z
  have w : j < len x.val := by rw [← code_n];exact d.trans_lt z
  have p := peak h b w (m w)
  refine ⟨fun u => ?_,?_⟩
  · obtain ⟨r,k⟩ := Letter.after_low (code_order _) p d l t u
    exact ⟨r,Nat.eq_zero_of_le_zero k⟩
  rintro ⟨rfl,rfl⟩
  exact R5Global.atom_link (s:=x) h (b.trans_le d) z

/-- 删除位置 1 至 j−1。余词取原生相对许可，局部权与原表从 j 开始的权相同。 -/
theorem excise (h : Atom (raw x)) (b : 0 < j) (w : j ≤ len x.val)
    (m : ∀ v : j < len x.val, x.val.val[j] = 2) : ∃ u : Expr,
    u.val = 1 :: (raw x).drop j ∧ Thin.Shape u ∧ Letter.Relative u ∧
    Thin.expo u = wt j (code x.val) := by
  have a := attached h b m
  have f : Table.Free (code x.val) 1 (j-1) := by
    rw [Table.Free,Nat.add_sub_of_le b]
    intro g i y l t d z
    have := ((a (Nat.zero_le _) t d (bound z)).mp z).2;omega
  obtain ⟨B,p⟩ := f.omit (by rw [code_n];omega)
  obtain ⟨u,rfl⟩ := (p.ordered (code_order x.val)).represent
  have z : u.val = 1 :: (raw x).drop j := by
    have y := Letter.ins_digits p
    rw [Nat.add_sub_of_le b] at y
    have q : u.val.take 1 = [1] := single_word (s:=Dynamics.take u 1)
      (List.length_take.trans (min_eq_left (by change 1 ≤ len u;rw [← code_n];exact p.size)))
    exact (List.take_append_drop 1 u.val).symm.trans (by rw [q,←y];rfl)
  have k : Thin.Shape u := by
    rcases w.eq_or_lt with e|v
    · exact .inl (by rw [z,List.drop_eq_nil_of_le e.ge])
    refine .inr ⟨⟨x.val.val.drop (j+1),by rw [z,raw,List.drop_eq_getElem_cons v,m v]⟩,?_⟩
    rw [z,List.tail_cons,← Nat.sub_add_cancel b,← List.drop_tail]
    exact fun t => h.2 (List.mem_of_mem_drop t)
  have loc := Letter.ins_local p (code_order x.val) (fun ⦃_ _ _⦄ _ t => (return_iff _).mpr x.property t)
  have cj : Cross (code x.val) j 1 := fun ⦃_ _ _⦄ l d z =>
    ⟨((a (Nat.zero_le _) l d (bound z)).mp z).1,Nat.one_pos⟩
  have c : Cross (code u) 1 j := fun ⦃_ _ _⦄ l d z =>
    ⟨((k.low (Nat.zero_le _) l d (bound z)).mp z).1,b⟩
  have r := p.width
  refine ⟨u,z,k,loc,le_antisymm (Maps.le c cj (by omega) ?_) ?_⟩
  · intro g i y l d t
    rw [mv_shift b l,mv_shift b (l.trans (lt t).le),mv_slide c t l b]
    exact p.slide.carry d t
  have g := Letter.slide_weight b (fun ⦃_ _ _⦄ l d z => ⟨(c l d z).1,Nat.one_pos⟩) cj r le_rfl p.slide
  rwa [take_long le_rfl] at g

theorem cut (h : Atom (raw x)) (b : 0 < j) (w : j ≤ len x.val)
    (m : ∀ v : j < len x.val, x.val.val[j] = 2) : ∃ (a : GeneratedExpr) (u : Expr),
    raw a = (raw x).take j ∧ u.val = 1 :: (raw x).drop j ∧ Thin.Shape u ∧ Letter.Relative u ∧
    rho x = rho a * rank u := by
  obtain ⟨u,z,k,r,e⟩ := excise h b w m
  let a : GeneratedExpr := ⟨_,x.property.take j⟩
  refine ⟨a,u,rfl,z,k,r,?_⟩
  rw [← generated_rank,← generated_rank,k.power,e,← code_rank,← code_rank,← wt_all,
    wt_power (cross_zero _ _) b (attached h b m),wt_all]
  exact congrArg (fun A : Table => A.rho * ω ^ wt j (code x.val)) (code_take x.val j).symm
end R5Z.Roots
