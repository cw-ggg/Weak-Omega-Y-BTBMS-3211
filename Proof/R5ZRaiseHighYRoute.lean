import R5ZRaiseHighYBound
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZRaiseHighY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5ZRaisedY R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameYFull R5ZTreeY R5ZRaiseGridY R5ZRaisedInsideY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a l : ℕ} {f g : ℕ → ℕ}
variable {w z pre post tail : Word} {ds : Blocks} {book : Books}

/-- 列在保留位置，或处于已经排除最短失败的片中。 -/
def Located (s : Expr) (i n : ℕ) (f : ℕ → ℕ) :=
  ∀ x, i ≤ x → x < len s → (∃ k, k < n ∧ f k = x) ∨ Hidden s x

theorem keep_located (a : Located s (i+1) n f) : Located s i (n+1) (extend i f) := by
  intro x l k
  rcases l.eq_or_lt with rfl|l
  · exact .inl ⟨0,by omega,rfl⟩
  rcases a _ l k with ⟨z,h,rfl⟩|y
  · exact .inl ⟨z+1,by omega,rfl⟩
  exact .inr y

theorem located_route (o₀ : Tables book) (k₀ : Below book (s.val.drop 2))
    (sh : HeadShape (s.val.drop 2)) (h : Input s) (h' : Input t) (v : Trace book (fullHead pre) w z)
    (u₀ : 4 ∈ pre) (cl : Clean s (fullHead pre).length) (hi : Above 4 w)
    (agree : Agree (fullHead pre) (fullHead post) w)
    (e : s.val = fullHead pre ++ w) (e' : t.val = fullHead post ++ z) :
    ∃ n f g, Route s t book (fullHead pre).length (fullHead post).length n f g ∧
      Located s (fullHead pre).length n f := by
  generalize cc : fullHead pre = c at v
  induction v generalizing pre post with
  | done =>
    rw [List.append_nil] at e e'
    rw [←cc,←e,←e'];exact ⟨_,_,_,.done,fun _ l k => (k.not_ge l).elim⟩
  | @keep c i m w z o l rest ih =>
    subst c
    have bit := cl.keep h u₀ (hi _ List.mem_cons_self) o l e
    have eq : (fullHead (pre ++ [i])).length = (fullHead pre).length+1 := by simp [fullHead]
    have clean : Clean s (fullHead (pre ++ [i])).length := by
      rw [eq];intro x y a b d k
      rcases (Nat.le_of_lt_succ b).eq_or_lt with rfl|b
      · exact bit
      exact cl a b (by omega) k
    obtain ⟨n,f,g,q,loc⟩ := ih (post:=post ++ [i]) (List.mem_append_left _ u₀) clean (fun _ m => hi _ (.tail _ m))
      (agree.keep _) (by rw [e];simp [fullHead]) (by rw [e'];simp [fullHead]) rfl
    rw [List.length_append,List.length_singleton,show (fullHead (post ++ [i])).length = (fullHead post).length+1 by simp [fullHead]] at q
    rw [List.length_append,List.length_singleton] at loc
    exact ⟨_,_,_,.keep ((at_append e).trans (at_append e').symm) (fun _ => bit) (fun _ => trace_after e e' rest) q,keep_located loc⟩
  | @hole c m ds w y u z p l v o stop stop' rest ih =>
    subst c
    rw [←List.append_assoc] at e e'
    obtain ⟨w₁,j⟩ := v.data.2.1
    have a := v.data.1
    rw [j,List.cons_append] at agree;rw [j] at a
    have b := (low_out p.point m).1
    have r := lead_range m ds
    have o' := (agree _ rfl _ r.1).symm.trans (owner_lower o (Nat.lt_succ_self _) r.1)
    obtain ⟨_,_,cell⟩ := make_parcel h h' cl p v l o o' u₀ e e' stop stop'
    have same : Agree (fullHead pre ++ emit (.hole m ds w)) (fullHead post ++ lowOut m y) u := by
      rw [j];exact (show Agree _ _ (leading m ds :: w₁) from agree).hole a b stop
    obtain ⟨n,f,g,q,loc⟩ := ih (pre:=pre ++ emit (.hole m ds w)) (post:=post ++ lowOut m y) (List.mem_append_left _ u₀)
      (cl.after e v.data.1 stop) (above_append.mp hi).2 same e e' rfl
    refine ⟨_,_,_,.hole cell q,?_⟩
    intro x k y
    rcases lt_or_ge x (fullHead pre ++ emit (.hole m ds w)).length with z|z
    · obtain ⟨a,f,t⟩ := paid_data o₀ p k₀ sh
      exact .inr (packet h l v.point stop u₀ o e (cl.clear h) a f t k z)
    exact loc x z y

end R5ZRaiseHighY
