import R5ZRaiseDescBTWord
set_option maxHeartbeats 1900000
namespace R5ZRaiseDescBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaisedBT
open R5ZTreeBT (head low layer tree packet book raiseHead Blocks)
open R5Z.Cantor (Named)
open R5ZBTMaterial (paintAll)
variable {d e y h : Forest} {cs ds bs : List Column} {c : Column} {p q r i n : ℕ}
  {s t : Forward} {f : ℕ → ℕ} {w : Layer} {b : Book}

/- letters.cpp 的 ok 在各高度跳过完整普通弱区，一见可见的 [p,0] 就失败。 -/
inductive ClearPairs : List Column → Prop where
  | nil : ClearPairs []
  | skip {p : ℕ} {cs : List Column} : ClearPairs (cs.dropWhile (stays p)) → ClearPairs (bare p :: cs)
  | keep {c : Column} {cs : List Column} : trigger true c = none →
      (∀ e ∈ c, ClearPairs e.2.cols) → ClearPairs cs → ClearPairs (c::cs)

def Stable (d : Forest) := d.cols.tail ≠ [] ∧ twice 1 ∉ d.cols.tail ∧ ¬ Fix d.cols.tail ∧ ClearPairs d.cols.tail

theorem rowMember {a : ℕ × Forest} (j : a ∈ c)
    (m : w ∈ (read true (s ++ [some n]) (n+1) a.2.cols).2) :
    w ∈ (R5ZZoneBTRun.row true s n c).2 := by
  induction c with
  | nil => contradiction
  | cons e c ih =>
    rw [R5ZZoneBTRun.row,gather_cons]
    rcases List.mem_cons.mp j with rfl|j
    · exact List.mem_append_left _ m
    exact List.mem_append_right _ (ih j)

theorem clearOfNone (a : ∀ e, ¬ Kid s n cs e) : ClearPairs cs := by
  induction cs using (measure mass).wf.induction generalizing s n with
  | h cs ih =>
    cases cs with
    | nil => exact .nil
    | cons c cs =>
      unfold Kid at a;rw [read_cons] at a
      cases g : trigger true c with
      | none =>
        rw [g] at a
        refine .keep g (fun e j => ih _ (inner_lt j cs) (s:=s ++ [some n]) (n:=n+1) ?_)
          (ih _ (rest_lt _ _) (s:=s ++ [some n]) (n:=n+1) ?_)
        · rintro h ⟨v,m,k⟩;exact a h ⟨v,List.mem_append_left _ (rowMember j m),k⟩
        rintro h ⟨v,m,k⟩;exact a h ⟨v,List.mem_append_right _ m,k⟩
      | some p =>
        rw [g] at a
        rcases trigger_iff.mp g with rfl|⟨_,rfl⟩
        · have l : mass (cs.dropWhile (stays p)) < mass (bare p::cs) := by
            have := segment_mass p cs;have := rest_lt (bare p) cs;omega
          refine .skip (ih _ l (s:=skip s (bare p :: segment p cs).length) (n:=n) ?_)
          rintro h ⟨v,m,k⟩;exact a h ⟨v,.tail _ m,k⟩
        exfalso
        apply a (unkid s.length (segment (p+1) (segment p cs)))
        refine ⟨_,.head _,?_⟩
        rw [readLayer,if_pos rfl,peel_cons,if_pos rfl];exact .head _

theorem noneOfClear (a : ClearPairs cs) (e : Forest) : ¬ Kid s n cs e := by
  induction a generalizing s n with
  | nil => rintro ⟨v,m,_⟩;rw [read_nil] at m;contradiction
  | @skip p cs _ ih =>
    rintro ⟨v,m,k⟩
    rw [read_cons,show trigger true (bare p) = some p from rfl] at m
    rcases List.mem_cons.mp m with rfl|m
    · rw [readLayer,if_pos rfl,peel_cons,if_neg (show bare p ≠ pair p by simp [bare,pair,lowRoot])] at k
      contradiction
    exact ih ⟨v,m,k⟩
  | @keep c cs g _ _ ir it =>
    rintro ⟨v,m,k⟩;rw [read_cons,g] at m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨a,j,t⟩ := row_in (s:=s) (n:=n) (c:=c) m
      exact ir a j ⟨v,t,k⟩
    exact it ⟨v,m,k⟩

theorem clear_iff : ClearPairs cs ↔ ∀ e, ¬ Kid s n cs e := ⟨noneOfClear,clearOfNone⟩

end R5ZRaiseDescBT
