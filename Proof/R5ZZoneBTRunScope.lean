import R5ZZoneBTRunBack

/-! 实际接入的作用域排除跳过的父。 -/
set_option maxHeartbeats 1800000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort)

variable {b p n k : ℕ} {x y : Cut} {d : Forest} {s : Forward} {v : Stack}
  {c : Column} {cs : List Column} {A : ℕ → Prop}

theorem plain_fix (h : Admission x y d) (z : Context d v (bare p::cs)) :
    putLayer (v.length+1) p (plain (value (v.length+1) p cs)) = bare p::segment p cs := by
  have e : Tree.map (push (v.length+1)) ((unport p cs).map (·-(v.length+1))) = unport p cs := by
    by_cases t : cs = []
    · subst cs;rfl
    have l := z 1 _ (visit_iff.mpr ⟨[],bare p,cs,rfl,.inr ⟨t,rfl⟩⟩)
    simp only [Mark.extend,List.map_nil,List.append_nil] at l
    rw [treeMap_map,local_fix h l (by intro i g;simp [push,shiftVal,Nat.sub_add_cancel g])]
  have w := congrArg Tree.cols e
  rw [ker_map_cols] at w
  rw [plain,put_nil,value_eq,rooted,Tree.cols,paintAll,List.map_cons,paint_nil]
  congr 1
  change List.map (R5Series.Figure.Gate.fill p ∘ Tree.mapCol (push (v.length+1))) _ = _
  rw [← List.map_map,w];exact paint_back p _

def Visible (b : ℕ) (s : Forward) (A : ℕ → Prop) (cs : List Column) :=
  ∀ c ds, cs = c::ds → ∀ p, A (seen b p) → seen b p ≤ headP (col (movedCol b c)) → Live s p

theorem Visible.more (r : Visible b s A (c::cs)) (l : 0 < s.length) (n : ℕ) (ds : List Column) :
    Visible b (s ++ [some n]) (nextA A (s.length+b+1) (headP (col (movedCol b c)))) ds := by
  intro _ _ _ q a _
  rcases a with e|⟨t,g⟩
  · have z : q = s.length := by simp only [seen,raised,shiftVal] at e;split at e <;> omega
    rw [z];exact ⟨n,List.getElem?_concat_length⟩
  exact (r _ _ rfl q g t).append _

theorem zone_scope (u : Scope b A k (s.length+b) (bare p :: cs)) (r : Visible b s A (bare p::cs)) :
    let rest := cs.dropWhile (stays p)
    let t := skip s (bare p :: segment p cs).length
    ∃ B, Scope b B k (t.length+b) rest ∧ Visible b t B rest := by
  dsimp only
  have e : (bare p :: segment p cs) ++ cs.dropWhile (stays p) = bare p :: cs := by
    rw [List.cons_append,segment,List.takeWhile_append_dropWhile]
  obtain ⟨B,w,h⟩ := skip_scope (ds:=bare p :: segment p cs) (e.symm ▸ u : Scope b A k (s.length+b)
    ((bare p :: segment p cs) ++ cs.dropWhile (stays p)))
  refine ⟨B,by rw [skip,List.length_append,List.length_replicate,show s.length + (bare p :: segment p cs).length + b =
      s.length+b+(bare p :: segment p cs).length by omega];exact w,?_⟩
  intro c ds t q a l
  have lt := l.trans_lt (low_seen (head_lower t) b)
  have v : seen b p < s.length+b+1 := (member (split_scope u).1 (e:=(p,.empty)) (.head _)).2.2.1
  have g : headP (col (movedCol b (bare p))) = seen b p := by
    rw [bare,movedCol,treeMapCol_eq_map,List.map_cons,headP,R4Validity.entries,List.map_cons];rfl
  exact (r _ _ rfl _ (h _ a (by omega)) (lt.le.trans_eq g.symm)).append _

theorem run_safe (h : Admission x y d) (u : Scope b A k (s.length+b) cs)
    (r : Visible b s A cs) (z : Context d v cs) (j : s.length = v.length+1) (n : ℕ) : Safe false s n cs := by
  induction cs using (measure mass).wf.induction generalizing s v k A n with
  | h cs ih =>
    cases cs with
    | nil => exact .nil _ _
    | cons c cs =>
      obtain ⟨a,t⟩ := split_scope u
      have l (e) (g : e ∈ c) : Live s e.1 := r _ _ rfl _ (member a g).1 (member a g).2.1
      cases e : port c with
      | some p =>
        obtain rfl := port_iff.mp e
        refine .gap ((trigger_false _).trans e) (l (p,.empty) (.head _)) ?_ ?_
        · rw [j];exact plain_fix h z
        obtain ⟨B,f,g⟩ := zone_scope u r
        have eq : (bare p :: segment p cs) ++ cs.dropWhile (stays p) = bare p :: cs := by
          rw [List.cons_append,segment,List.takeWhile_append_dropWhile]
        rw [← eq] at z
        refine ih _ ?_ f g z.tail ?_ _
        · have := rest_lt (bare p) cs;have := segment_mass p cs;change mass _ < mass _;omega
        simp only [skip,List.length_append,List.length_replicate,List.length_map];omega
      | none =>
        have len : (s ++ [some n]).length+b = s.length+b+1 := by simp;omega
        refine .keep ((trigger_false _).trans e) l ?_ ?_
        · rintro ⟨p,F⟩ g
          obtain ⟨es,ts,w⟩ := List.append_of_mem g
          have q := (member a g).2.2.2
          have eq : shift 1 b F = .node (moved b F.cols) := by cases F;rw [ker_shift_node];rfl
          rw [eq] at q
          refine ih F.cols (inner_lt g cs) (by rw [len];exact q) (r.more (by omega) n _) (z.inner w) ?_ _
          simp [j]
        refine ih cs (rest_lt c cs) (by rw [len];exact t) (r.more (by omega) n _)
          (Context.tail (ds:=[c]) z) ?_ _
        simp [j]
end R5ZZoneBTRun
