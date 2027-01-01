import R5ZFeeMirror
/-! 同胞比较只核后树的两个判别位置及其私段，许可到私段以后的任何失败。 -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Outer
noncomputable section
variable {A : Table} {f d j x i m L : ℕ} {H h : Addr} {S T : List Word} {U V X : Word}

theorem before_bad (o : A.Ordered) (r : A.Return f (f+d)) (p : 0 < d)
    (n : ∀ j, j ≤ f+L → ¬ A.Over f d j) : (after A (f+d)).take L ≤ forecast A f d := by
  by_contra! h
  have a := after_len (A:=A) (p:=f+d)
  have g := forecast_len (A:=A) (p:=f) (d:=d)
  rw [List.lt_iff_exists] at h
  rcases h with ⟨_,y⟩|⟨i,k,u,b,y⟩
  · rw [List.length_take] at y;omega
  have l := u
  rw [List.length_take] at l
  have v : i < (after A (f+d)).length := by omega
  rw [List.getElem_take,Outer.actual v,expected] at y
  apply n (f+1+i) (by omega)
  refine (over_iff o r p).mpr ⟨by omega,by omega,?_,y⟩
  intro x a w
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le a
  have q := b t (by omega)
  rw [List.getElem_take,expected,Outer.actual] at q
  exact q.symm

theorem whole_lt (a : U.take V.length < V) : U < V := by
  rw [List.lt_iff_exists] at a ⊢
  rcases a with ⟨e,k⟩|⟨i,k,u,b,y⟩
  · rw [List.length_take] at k
    rw [List.take_of_length_le (by omega : U.length ≤ V.length)] at e
    exact .inl ⟨e,by omega⟩
  have v := k
  rw [List.length_take] at v
  refine .inr ⟨i,by omega,u,fun j t => ?_,?_⟩
  · have h := b j t
    rw [List.getElem_take] at h;exact h
  rw [List.getElem_take] at y;exact y

/-- 无需核这两棵的完整返回，判别副列是否饱和只看最初两位。 -/
def spanLength (A : Table) (f m : ℕ) (h : Addr) :=
  max 2 (unroll (mirror f m h) (mirrors A f m h)).length

def BeforeExit (A : Table) (f m d : ℕ) (h : Addr) :=
  ∀ j, j ≤ f + spanLength A (f+d) m h → ¬ A.Over f d j

theorem before_first {q D j : ℕ} (v : First A q D j)
    (l : f+d + spanLength A (f+d) m h < j+D ∨
      f+d + spanLength A (f+d) m h ≤ j+D ∧ d < D) : BeforeExit A f m d h := by
  intro i y w
  rcases l with a|⟨a,z⟩
  · have := v.time w;omega
  exact v.no_short w z (by omega)

theorem before_exit (o : A.Ordered) (w : A h m f) (e : col A f = col A (f+d)) (t : 0 < d)
    (n : BeforeExit A f m d h) (a : after A f < limit f m h) :
    after A (f+d) < limit (f+d) m h ∧
    mirrors A (f+d) m h ≤ (mirrors A f m h).map (moveWord f d) := by
  have r : A.Return f (f+d) := by intro h i _;rw [e]
  have small := before_bad (L:=2) o r t (fun j b => n j (b.trans (Nat.add_le_add_left
    (le_max_left _ _) _)))
  have l : StrictMono (moveWord f d) := map_strict (map_strict (moved_strict f d))
  have y : after A (f+d) < limit (f+d) m h := whole_lt ((small.trans_lt (l a)).trans_eq (limit_move w d))
  obtain ⟨X,j,u⟩ := mirrors_spec a
  obtain ⟨Y,v,q⟩ := mirrors_spec y
  have s := u.move f d
  rw [mirror_move w] at s
  have g : forecast A f d = splice (mirror (f+d) m h) ((mirrors A f m h).map (moveWord f d)) (moveWord f d X) := by
    rw [forecast,j]
    change (unroll _ _ ++ X).map _ = _
    rw [List.map_append]
    change moveWord f d (unroll (mirror f m h) _) ++ _ = _
    rw [unroll_map,mirror_move w];rfl
  let T := mirrors A (f+d) m h
  let U := unroll (mirror (f+d) m h) T
  have b := before_bad (L:=U.length) o r t (fun j b => n j (b.trans (Nat.add_le_add_left
    (le_max_right _ _) _)))
  rw [g,v] at b
  change (U ++ Y).take U.length ≤ _ at b
  rw [List.take_left] at b
  have cap : Spread (mirror (f+d) m h) T [] := ⟨q.body,by simp⟩
  refine ⟨y,le_of_not_gt fun z => b.not_gt ?_⟩
  have bad := (s.unpack cap).mpr (.inl z)
  simp only [splice,List.append_nil] at bad;exact bad
end
end R5Z.Fee
