import R5ZTreeBT
import R5ZBTFirst

/-! 推广 R5ZRenameBTAlign 的两栈对齐到双裸与单裸共用切口的升层。 -/
set_option maxHeartbeats 1800000
namespace R5ZRaisedBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun

abbrev Slots := List (ℕ × Forest × Forest)
def src (es : Slots) : Column := es.map fun e => (e.1,e.2.1)
def dst (f : ℕ → ℕ) (es : Slots) : Column := es.map fun e => (f e.1,e.2.2)

inductive Align (R : Layer → Forest → Prop) : Forward → Forward → (ℕ → ℕ) → ℕ →
    List Column → List Column → Prop where
  | nil {s t f n} : Align R s t f n [] []
  | keep {s t f n cs ds} (es : Slots) : trigger true (src es) = none → port (dst f es) = none →
      (∀ e ∈ es, Live s e.1) →
      (∀ e ∈ es, Align R (s ++ [some n]) (t ++ [some n]) (extend s t f) (n+1) e.2.1.cols e.2.2.cols) →
      Align R (s ++ [some n]) (t ++ [some n]) (extend s t f) (n+1) cs ds →
      Align R s t f n (src es :: cs) (dst f es :: ds)
  | gap {s t f n cs ds p c as bs w} : Live s p → trigger true c = some p →
      putLayer s.length p w = c::as → R w (.node ([]::bs)) →
      Exit p cs → Exit (f p) ds →
      Align R (skip s (as.length+1)) (skip t (bs.length+1)) f n cs ds →
      Align R s t f n (c :: (as ++ cs)) (bare (f p) :: (paintAll t.length (f p) bs ++ ds))

variable {R : Layer → Forest → Prop} {s t : Forward} {f : ℕ → ℕ} {n : ℕ}
  {cs ds : List Column} {vs : List Forest} {c : Column} {z : Back}

theorem Align.same (a : Align R s t f n cs ds) : Same f cs ds := by
  cases a with
  | nil => exact ⟨Iff.rfl,rfl⟩
  | gap _ g => rcases trigger_iff.mp g with rfl|⟨_,rfl⟩ <;> exact ⟨by simp,rfl⟩
  | keep es => cases es <;> exact ⟨by simp,rfl⟩

def Paired (R : Layer → Forest → Prop) := List.Forall₂ (fun (a : Layer) b => R a b ∧ Positive b)

theorem split {w u : List Layer} (h : Paired R (w ++ u) vs) :
    ∃ a b, vs = a ++ b ∧ Paired R w a ∧ Paired R u b := by
  induction w generalizing vs with
  | nil => exact ⟨[],_,rfl,.nil,h⟩
  | cons x w ih =>
    cases h with
    | cons k g =>
      obtain ⟨a,b,rfl,l,r⟩ := ih g
      exact ⟨_::a,b,rfl,.cons k l,r⟩

def Written (R : Layer → Forest → Prop) (s : Forward) (n : ℕ) (cs : List Column) :=
  ∀ {t f}, Link s t f → ∀ {z : Back}, n = z.length → Inverse t z →
    ∀ {vs}, Paired R (read true s n cs).2 vs → ∃ ds, Align R s t f n cs ds ∧
      ∀ us, write z t.length (read true s n cs).1 (vs.map plain ++ us) = some (ds,us)

theorem wrote_row (a : Link s t f) (eq : n = z.length) (i : Inverse t z)
    (l : ∀ e ∈ c, Live s e.1) (ih : ∀ e ∈ c, Written R (s ++ [some n]) (n+1) e.2.cols)
    (w : Paired R (R5ZZoneBTRun.row true s n c).2 vs) :
    ∃ es : Slots, c = src es ∧ MatchRow f c (dst f es) ∧ (∀ e ∈ es, Live s e.1) ∧
      (∀ e ∈ es, Align R (s ++ [some n]) (t ++ [some n]) (extend s t f) (n+1) e.2.1.cols e.2.2.cols) ∧
      ∀ us, writeRow z t.length (R5ZZoneBTRun.row true s n c).1 (vs.map plain ++ us) = some (dst f es,us) := by
  subst n
  induction c generalizing vs with
  | nil => cases w;exact ⟨[],rfl,⟨Iff.rfl,rfl,rfl⟩,by simp,by simp,fun _ => rfl⟩
  | cons e c rec =>
    obtain ⟨p,⟨cs⟩⟩ := e
    unfold R5ZZoneBTRun.row at w
    rw [gather_cons] at w
    obtain ⟨xs,ys,rfl,g,h⟩ := split w
    obtain ⟨ds,m,b⟩ := ih _ (.head _) (a.push _) (by simp) i.push g
    obtain ⟨es,rfl,r,u,j,k⟩ := rec (fun _ v => l _ (.tail _ v)) (fun _ v => ih _ (.tail _ v)) h
    have lp : Live s p := l _ (.head _)
    refine ⟨(p,.node cs,.node ds)::es,rfl,match_cons m.same r,List.forall_mem_cons.mpr ⟨lp,u⟩,
      List.forall_mem_cons.mpr ⟨m,j⟩,?_⟩
    have keyeq := i.get (a.live lp)
    rw [a.key lp] at keyeq
    rw [List.length_append,List.length_singleton] at b
    intro us
    unfold R5ZZoneBTRun.row at k ⊢
    simp only [gather_cons,List.map_append,List.append_assoc,write_entry,keyeq,b,Option.bind_eq_bind,
      Option.bind_some,k]
    rfl

end R5ZRaisedBT
